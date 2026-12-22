/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.EulerLagrange
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Herglotz Variational Principle, Local Action Families, and Euler–Lagrange Theory

First-order variational calculus on `[a, b] ⊆ ℝ` (`a < b`) in a real normed or Hilbert space `E`
for the contact / Herglotz action functional governed by the nonautonomous ODE
`S'(t) = L (t, x t, derivWithin x (Icc a b) t, S t)` with initial condition `S a = S₀`.
Second-variation, Jacobi reduction, and 1D potential-damping specializations are developed in
`PaperLib.Analysis.Variational.HerglotzSecondVar`.

## Main declarations

* `Variational.IsHerglotzActionSolOn`, `Variational.isHerglotzActionSolOn_def`,
  `Variational.isHerglotzActionSolOn_iff`, `Variational.IsHerglotzActionSolOn.mono`,
  `Variational.IsHerglotzActionSolOn.mono_right`, `Variational.IsHerglotzActionSolOn.contDiffOn`,
  `Variational.IsHerglotzActionSolOn.eqOn_Icc`,
  `Variational.IsHerglotzActionSolOn.eqOn_Icc_of_contDiff`,
  `Variational.IsHerglotzActionSolOn.sub_init_eq_intervalAction`,
  `Variational.IsHerglotzActionSolOn.sub_init_eq_intervalAction_of_continuous`: Herglotz action
  ODE, interval restriction, `C¹` regularity, Grönwall and local-Lipschitz uniqueness, and
  conservative reduction to `TauCeti.intervalAction`.
* `Variational.eq_exp_integral_smul_add_integral_of_hasDerivWithinAt`,
  `Variational.eq_exp_integral_mul_add_integral_of_hasDerivWithinAt`: vector and scalar
  integrating factor formulas on `[a, b]`.
* `Variational.herglotzDerivS`, `Variational.herglotzGradQ`, `Variational.herglotzGradV`,
  `Variational.herglotzFirstVar`, `Variational.contDiff_herglotzDerivS`,
  `Variational.contDiff_herglotzGradQ`, `Variational.contDiff_herglotzGradV`,
  `Variational.herglotzAction_param_deriv_eq_integral`,
  `Variational.exists_contDiffAt_herglotzAction_family`,
  `Variational.hasDerivAt_herglotzAction_param`,
  `Variational.exists_hasDerivAt_herglotzAction_param`: local `C^(n+1)` Herglotz action families
  via smooth bump cutoffs (without global Lipschitz hypotheses) and first-variation parameter
  differentiation under standard Lean axioms.
* `Variational.herglotz_firstVariation_eq_zero_iff_eulerLagrange`,
  `Variational.herglotz_firstVar_eq_inner_momentum`: `C¹` Du Bois-Reymond Herglotz Euler–Lagrange
  characterization and free-right-endpoint momentum law.
* `Variational.exists_damped_free_particle_herglotz_firstVar_witness`: active witness on any
  `[Nontrivial E]` real Hilbert space separating damped Herglotz extremals from conservative free
  particles.

## References

* Joseph Ryan, *When action is not least for systems with action-dependent Lagrangians*,
  arXiv:2205.10318 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Gradient Interval InnerProductSpace Topology

namespace Variational

/-! ### Private Calculus & Integral Helpers -/

section Helpers

private lemma integral_congr_Icc' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {f g : ℝ → F} (hab : a ≤ b) (h : ∀ t ∈ Icc a b, f t = g t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr (uIcc_of_le hab ▸ h)

private lemma hasDerivWithinAt_primitive_Icc' {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {a b : ℝ} {f : ℝ → F} (hf : ContinuousOn f (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ s in a..x, f s) (f t) (Icc a b) t := by
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

private lemma contDiffOn_primitive_Icc' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a b : ℝ} (hab : a < b) {f : ℝ → F} (hf : ContinuousOn f (Icc a b)) :
    ContDiffOn ℝ 1 (fun x ↦ ∫ s in a..x, f s) (Icc a b) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).2
    ⟨fun _ ht ↦ (hasDerivWithinAt_primitive_Icc' hf ht).differentiableWithinAt,
      hf.congr fun _ ht ↦
        (hasDerivWithinAt_primitive_Icc' hf ht).derivWithin (uniqueDiffOn_Icc hab _ ht)⟩

private lemma hasDerivWithinAt_exp_mul_primitive {a b : ℝ} {B : ℝ → ℝ}
    (hB : ContinuousOn B (Icc a b)) (c : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun τ ↦ Real.exp (c * ∫ s in a..τ, B s))
      ((c * B t) * Real.exp (c * ∫ s in a..t, B s)) (Icc a b) t :=
  (((hasDerivWithinAt_primitive_Icc' hB ht).const_mul c).exp).congr_deriv (by ring)

private lemma derivWithin_Icc_eq_of_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b a' b' : ℝ} (ha'b' : a' < b') (ha : a ≤ a') (hb : b' ≤ b) {u : ℝ → F}
    (hu : DifferentiableOn ℝ u (Icc a b)) {t : ℝ} (ht : t ∈ Icc a' b') :
    derivWithin u (Icc a' b') t = derivWithin u (Icc a b) t :=
  ((hu t (Icc_subset_Icc ha hb ht)).hasDerivWithinAt.mono (Icc_subset_Icc ha hb)).derivWithin
    (uniqueDiffOn_Icc ha'b' t ht)

private lemma derivWithin_add_smul_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {x y : ℝ → E} (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hy : ContDiffOn ℝ 1 y (Icc a b)) (ε : ℝ) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    derivWithin (fun r ↦ x r + ε • y r) (Icc a b) τ =
      derivWithin x (Icc a b) τ + ε • derivWithin y (Icc a b) τ :=
  ((hx.differentiableOn one_ne_zero τ hτ).hasDerivWithinAt.fun_add
    ((hy.differentiableOn one_ne_zero τ hτ).hasDerivWithinAt.const_smul ε)).derivWithin
    (uniqueDiffOn_Icc hab τ hτ)

private lemma continuousOn_jet4_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {x : ℝ → E} {S₀ : ℝ → ℝ} (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hS₀ : ContinuousOn S₀ (Icc a b)) :
    ContinuousOn (fun t ↦ (t, x t, derivWithin x (Icc a b) t, S₀ t)) (Icc a b) :=
  continuousOn_id.prodMk (hx.continuousOn.prodMk
    ((hx.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).prodMk hS₀))

private lemma integral_inner_derivWithin_eq_sub' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℝ} (hab : a < b) {F η : ℝ → E}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    (∫ t in a..b, ⟪derivWithin F (Icc a b) t, η t⟫_ℝ) =
      ⟪F b, η b⟫_ℝ - ⟪F a, η a⟫_ℝ - ∫ t in a..b, ⟪F t, derivWithin η (Icc a b) t⟫_ℝ := by
  have hu := uniqueDiffOn_Icc hab
  have hFd := hF.differentiableOn one_ne_zero; have hηd := hη.differentiableOn one_ne_zero
  have hint₁ : IntervalIntegrable (fun t ↦ ⟪derivWithin F (Icc a b) t, η t⟫_ℝ) volume a b :=
    ((hF.continuousOn_derivWithin hu le_rfl).inner hη.continuousOn).intervalIntegrable_of_Icc hab.le
  have hint₂ : IntervalIntegrable (fun t ↦ ⟪F t, derivWithin η (Icc a b) t⟫_ℝ) volume a b :=
    (hF.continuousOn.inner (hη.continuousOn_derivWithin hu le_rfl)).intervalIntegrable_of_Icc hab.le
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hF.continuousOn.inner hη.continuousOn) (fun t ht ↦ by
      simpa only [add_comm] using ((hFd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.inner ℝ
        (hηd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hint₁.add hint₂)
  rw [intervalIntegral.integral_add hint₁ hint₂] at hsum; linarith

end Helpers

/-! ### 1. Herglotz Action ODE -/

section HerglotzODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate expressing that `S : ℝ → ℝ` solves the Herglotz action ODE
`S'(t) = L(t, x(t), D_{[a,b]} x(t), S(t))` on `[a, b]` with initial value `S a = S₀`. -/
def IsHerglotzActionSolOn (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (a b S₀ : ℝ)
    (S : ℝ → ℝ) : Prop :=
  S a = S₀ ∧ ContinuousOn S (Icc a b) ∧
    ∀ t ∈ Icc a b,
      HasDerivWithinAt S (L (t, x t, derivWithin x (Icc a b) t, S t)) (Icc a b) t

/-- Definitional unfolding of `Variational.IsHerglotzActionSolOn`. -/
theorem isHerglotzActionSolOn_def (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (a b S₀ : ℝ)
    (S : ℝ → ℝ) :
    IsHerglotzActionSolOn L x a b S₀ S =
      (S a = S₀ ∧ ContinuousOn S (Icc a b) ∧
        ∀ t ∈ Icc a b,
          HasDerivWithinAt S (L (t, x t, derivWithin x (Icc a b) t, S t)) (Icc a b) t) := by rfl

@[simp, grind =]
theorem isHerglotzActionSolOn_iff {L : ℝ × E × E × ℝ → ℝ} {x : ℝ → E} {a b S₀ : ℝ}
    {S : ℝ → ℝ} :
    IsHerglotzActionSolOn L x a b S₀ S ↔
      S a = S₀ ∧ ContinuousOn S (Icc a b) ∧
        ∀ t ∈ Icc a b,
          HasDerivWithinAt S (L (t, x t, derivWithin x (Icc a b) t, S t)) (Icc a b) t := Iff.rfl

/-- Interval restriction of `Variational.IsHerglotzActionSolOn` to `[a', b'] ⊆ [a, b]`. -/
theorem IsHerglotzActionSolOn.mono {L : ℝ × E × E × ℝ → ℝ} {x : ℝ → E} {a b S₀ : ℝ}
    {S : ℝ → ℝ} (hS : IsHerglotzActionSolOn L x a b S₀ S)
    (hx : DifferentiableOn ℝ x (Icc a b)) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    IsHerglotzActionSolOn L x a' b' (S a') S := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  refine ⟨rfl, hS.2.1.mono hsub, fun t ht ↦ ?_⟩
  rcases lt_trichotomy a' b' with ha'b' | rfl | ha'b'
  · rw [derivWithin_Icc_eq_of_subset ha'b' ha hb hx ht]; exact (hS.2.2 t (hsub ht)).mono hsub
  · obtain rfl : t = a' := by linarith [ht.1, ht.2]
    rw [Icc_self]; exact HasFDerivWithinAt.of_not_accPt
      (by rw [accPt_iff_clusterPt, inf_principal]; simp [ClusterPt])
  · exact absurd ht.1 (not_le.mpr (ht.2.trans_lt ha'b'))

/-- Right-endpoint restriction of `Variational.IsHerglotzActionSolOn` on `[a, b'] ⊆ [a, b]`. -/
theorem IsHerglotzActionSolOn.mono_right {L : ℝ × E × E × ℝ → ℝ} {x : ℝ → E} {a b S₀ : ℝ}
    {S : ℝ → ℝ} (hS : IsHerglotzActionSolOn L x a b S₀ S)
    (hx : DifferentiableOn ℝ x (Icc a b)) {b' : ℝ} (hb : b' ≤ b) :
    IsHerglotzActionSolOn L x a b' S₀ S := hS.1 ▸ hS.mono hx le_rfl hb

/-- A Herglotz action solution for a continuous Lagrangian along a `C¹` curve is `C¹` on
`[a, b]`. -/
theorem IsHerglotzActionSolOn.contDiffOn {L : ℝ × E × E × ℝ → ℝ} (hL : Continuous L)
    {x : ℝ → E} {a b S₀ : ℝ} {S : ℝ → ℝ} (hab : a < b) (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hS : IsHerglotzActionSolOn L x a b S₀ S) : ContDiffOn ℝ 1 S (Icc a b) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).2
    ⟨fun t ht ↦ (hS.2.2 t ht).differentiableWithinAt,
      (hL.comp_continuousOn (continuousOn_jet4_Icc hab hx hS.2.1)).congr fun t ht ↦
        (hS.2.2 t ht).derivWithin (uniqueDiffOn_Icc hab t ht)⟩

/-- **Grönwall uniqueness for the Herglotz action ODE.** -/
theorem IsHerglotzActionSolOn.eqOn_Icc {L : ℝ × E × E × ℝ → ℝ} {x : ℝ → E} {a b S₀ K : ℝ}
    {S₁ S₂ : ℝ → ℝ} (hS₁ : IsHerglotzActionSolOn L x a b S₀ S₁)
    (hS₂ : IsHerglotzActionSolOn L x a b S₀ S₂)
    (hLip : ∀ t ∈ Icc a b,
      |L (t, x t, derivWithin x (Icc a b) t, S₁ t) -
        L (t, x t, derivWithin x (Icc a b) t, S₂ t)| ≤ K * |S₁ t - S₂ t|) :
    EqOn S₁ S₂ (Icc a b) := fun t ht ↦ by
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun s ↦ S₁ s - S₂ s)
    (f' := fun s ↦ L (s, x s, derivWithin x (Icc a b) s, S₁ s) -
      L (s, x s, derivWithin x (Icc a b) s, S₂ s))
    (δ := 0) (K := K) (ε := 0) (left_mem_Icc.2 (ht.1.trans ht.2)) (hS₁.2.1.sub hS₂.2.1)
    (fun s hs ↦ ((hS₁.2.2 s (Ioo_subset_Icc_self hs)).sub
      (hS₂.2.2 s (Ioo_subset_Icc_self hs))).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (by simp [hS₁.1, hS₂.1])
    (fun s hs ↦ by simpa only [Real.norm_eq_abs, add_zero] using hLip s (Ioo_subset_Icc_self hs))
    t ht
  rw [gronwallBound_ε0_δ0] at hgr; exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- **Uniqueness for `C¹` Herglotz Lagrangians** without any global Lipschitz assumption on `L`. -/
theorem IsHerglotzActionSolOn.eqOn_Icc_of_contDiff {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ 1 L) {x : ℝ → E} {a b S₀ : ℝ} {S₁ S₂ : ℝ → ℝ}
    (hab : a < b) (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hS₁ : IsHerglotzActionSolOn L x a b S₀ S₁) (hS₂ : IsHerglotzActionSolOn L x a b S₀ S₂) :
    EqOn S₁ S₂ (Icc a b) := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hS₁.2.1.norm
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image hS₂.2.1.norm
  let M : ℝ := max M₁ M₂
  let Ds : ℝ × E × E × ℝ → ℝ :=
    fun z ↦ deriv (fun s ↦ L (z.1, z.2.1, z.2.2.1, s)) z.2.2.2
  have hDs : Continuous Ds :=
    (Continuous.fderiv_one (hL.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk
      (contDiff_fst.snd.snd.fst.prodMk contDiff_snd))) :
      ContDiff ℝ 1 (Function.uncurry fun (z : ℝ × E × E × ℝ) (s : ℝ) ↦
        L (z.1, z.2.1, z.2.2.1, s))) (continuous_snd.comp (continuous_snd.comp continuous_snd) :
        Continuous fun z : ℝ × E × E × ℝ ↦ z.2.2.2)).clm_apply continuous_const
  let K_img := (fun t ↦ (t, x t, derivWithin x (Icc a b) t)) '' Icc a b
  have hK_comp : IsCompact (K_img ×ˢ Icc (-M) M) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk (hx.continuousOn.prodMk
      (hx.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)))).prod isCompact_Icc
  obtain ⟨K, hK⟩ := hK_comp.bddAbove_image
    ((hDs.comp (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
      (continuous_fst.snd.snd.prodMk continuous_snd)))).norm.continuousOn)
  refine hS₁.eqOn_Icc hS₂ (K := K) fun t ht ↦ ?_
  have h1 : S₁ t ∈ Icc (-M) M := abs_le.1 ((hM₁ (mem_image_of_mem _ ht)).trans (le_max_left _ _))
  have h2 : S₂ t ∈ Icc (-M) M := abs_le.1 ((hM₂ (mem_image_of_mem _ ht)).trans (le_max_right _ _))
  have hdiff : ∀ s ∈ Icc (-M) M, DifferentiableAt ℝ
      (fun r ↦ L (t, x t, derivWithin x (Icc a b) t, r)) s := fun s _ ↦
    (hL.differentiable one_ne_zero (t, x t, derivWithin x (Icc a b) t, s)).comp s
      ((differentiableAt_const t).prodMk ((differentiableAt_const (x t)).prodMk
        ((differentiableAt_const (derivWithin x (Icc a b) t)).prodMk differentiableAt_id)))
  refine (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le hdiff (fun s hs ↦ ?_) h2 h1
  have hmem : ((t, x t, derivWithin x (Icc a b) t), s) ∈ K_img ×ˢ Icc (-M) M := ⟨⟨t, ht, rfl⟩, hs⟩
  simpa only [Ds, Real.norm_eq_abs] using hK (mem_image_of_mem
    (fun q : (ℝ × E × E) × ℝ ↦ ‖Ds (q.1.1, q.1.2.1, q.1.2.2, q.2)‖) hmem)

/-- **Conservative reduction of the Herglotz action ODE.** -/
theorem IsHerglotzActionSolOn.sub_init_eq_intervalAction {L : ℝ × E × E × ℝ → ℝ}
    {L₀ : ℝ × E × E → ℝ} {x : ℝ → E} {a b S₀ : ℝ} {S : ℝ → ℝ} (hab : a ≤ b)
    (hS : IsHerglotzActionSolOn L x a b S₀ S)
    (h_indep : ∀ t ∈ Icc a b,
      L (t, x t, derivWithin x (Icc a b) t, S t) = L₀ (t, x t, derivWithin x (Icc a b) t))
    (hint : IntervalIntegrable (fun t ↦ L₀ (t, x t, derivWithin x (Icc a b) t)) volume a b) :
    S b - S₀ = intervalAction L₀ x a b := by
  rw [intervalAction_def, ← hS.1]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hS.2.1 (fun t ht ↦ ?_)
    hint).symm
  rw [← h_indep t (Ioo_subset_Icc_self ht)]
  exact (hS.2.2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Specialization of `Variational.IsHerglotzActionSolOn.sub_init_eq_intervalAction` for continuous
`L₀` and `C¹` `x`. -/
theorem IsHerglotzActionSolOn.sub_init_eq_intervalAction_of_continuous
    {L : ℝ × E × E × ℝ → ℝ} {L₀ : ℝ × E × E → ℝ} {x : ℝ → E} {a b S₀ : ℝ} {S : ℝ → ℝ}
    (hab : a ≤ b) (hL₀ : Continuous L₀) (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hS : IsHerglotzActionSolOn L x a b S₀ S)
    (h_indep : ∀ t ∈ Icc a b,
      L (t, x t, derivWithin x (Icc a b) t, S t) = L₀ (t, x t, derivWithin x (Icc a b) t)) :
    S b - S₀ = intervalAction L₀ x a b := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp [hS.1]
  exact hS.sub_init_eq_intervalAction hab h_indep
    ((hL₀.comp_continuousOn (continuousOn_id.prodMk (hx.continuousOn.prodMk
      (hx.continuousOn_derivWithin (uniqueDiffOn_Icc hab') le_rfl)))).intervalIntegrable_of_Icc
      hab)

end HerglotzODE

/-! ### 2. Integrating Factor Lemma -/

section IntegratingFactor

/-- **Vector-valued integrating factor identity on `[a, b]`.** -/
theorem eq_exp_integral_smul_add_integral_of_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {A f : ℝ → F} {B : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Icc a b, HasDerivWithinAt f (A t + B t • f t) (Icc a b) t) :
    ∀ t ∈ Icc a b, f t = Real.exp (∫ s in a..t, B s) •
      (f a + ∫ τ in a..t, Real.exp (-(∫ s in a..τ, B s)) • A τ) := by
  let P : ℝ → ℝ := fun t ↦ ∫ s in a..t, B s
  let W : ℝ → ℝ := fun t ↦ Real.exp (-(P t))
  have hW_cont : ContinuousOn W (Icc a b) :=
    (Real.continuous_exp.comp continuous_neg).comp_continuousOn
      (contDiffOn_primitive_Icc' hab hB).continuousOn
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  have hint : IntervalIntegrable (fun τ ↦ W τ • A τ) volume a t :=
    ((hW_cont.smul hA).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc hat.le
  have hg_deriv : ∀ τ ∈ Ioo a t, HasDerivAt (fun s ↦ W s • f s) (W τ • A τ) τ := fun τ hτ ↦ by
    have hτ_ab : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
    have hW_d : HasDerivWithinAt W (-(B τ * W τ)) (Icc a b) τ := by
      simpa [W, P, neg_mul] using hasDerivWithinAt_exp_mul_primitive hB (-1) hτ_ab
    refine (((hW_d.smul (hf' τ hτ_ab)).hasDerivAt
      (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))).congr_deriv ?_)
    rw [smul_add, smul_smul, neg_smul, mul_comm (B τ) (W τ), add_neg_cancel_right]
  have hftc : (∫ τ in a..t, W τ • A τ) = W t • f t - W a • f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le
      ((hW_cont.smul hf).mono (Icc_subset_Icc_right ht.2)) hg_deriv hint
  rw [show W a = 1 by simp [W, P], one_smul] at hftc
  have hWf : W t • f t = f a + ∫ τ in a..t, W τ • A τ := eq_add_of_sub_eq' hftc.symm
  calc f t = Real.exp (P t) • (W t • f t) := by
        rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (P t) • (f a + ∫ τ in a..t, W τ • A τ) := by rw [hWf]

/-- **Scalar integrating factor identity on `[a, b]`.** -/
theorem eq_exp_integral_mul_add_integral_of_hasDerivWithinAt {A B f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Icc a b, HasDerivWithinAt f (A t + B t * f t) (Icc a b) t) :
    ∀ t ∈ Icc a b, f t = Real.exp (∫ s in a..t, B s) *
      (f a + ∫ τ in a..t, A τ * Real.exp (-(∫ s in a..τ, B s))) := fun t ht ↦ by
  simpa only [smul_eq_mul, mul_comm (Real.exp _)] using
    eq_exp_integral_smul_add_integral_of_hasDerivWithinAt hab hA hB hf hf' t ht

end IntegratingFactor

/-! ### 3. Gradients, First Variation, and Local `C^(n+1)` Action Family -/

section FirstVarDefs

/-- Partial `S`-derivative `∂_S L (t, q, v, S)`. -/
def herglotzDerivS {E : Type*} (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) : ℝ :=
  deriv (fun s ↦ L (z.1, z.2.1, z.2.2.1, s)) z.2.2.2

/-- Definitional unfolding of `Variational.herglotzDerivS`. -/
theorem herglotzDerivS_def {E : Type*} (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) :
    herglotzDerivS L z = deriv (fun s ↦ L (z.1, z.2.1, z.2.2.1, s)) z.2.2.2 := by rfl

@[simp, grind =] theorem herglotzDerivS_zero {E : Type*} (z : ℝ × E × E × ℝ) :
    herglotzDerivS (0 : ℝ × E × E × ℝ → ℝ) z = 0 := by simp [herglotzDerivS]

/-- Vanishing of `Variational.herglotzDerivS` when `L` does not depend on `S`. -/
theorem herglotzDerivS_of_indep_S {E : Type*} (L₀ : ℝ × E × E → ℝ) (z : ℝ × E × E × ℝ) :
    herglotzDerivS (fun p ↦ L₀ (p.1, p.2.1, p.2.2.1)) z = 0 := by simp [herglotzDerivS]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Partial position gradient `∇_q L (t, q, v, S)` in a real Hilbert space `E`. -/
def herglotzGradQ (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) : E :=
  gradient (fun q ↦ L (z.1, q, z.2.2.1, z.2.2.2)) z.2.1

/-- Definitional unfolding of `Variational.herglotzGradQ`. -/
theorem herglotzGradQ_def (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) :
    herglotzGradQ L z = gradient (fun q ↦ L (z.1, q, z.2.2.1, z.2.2.2)) z.2.1 := by rfl

@[simp, grind =] theorem herglotzGradQ_zero (z : ℝ × E × E × ℝ) :
    herglotzGradQ (0 : ℝ × E × E × ℝ → ℝ) z = 0 := by simp [herglotzGradQ]

/-- Partial velocity gradient `∇_v L (t, q, v, S)` in a real Hilbert space `E`. -/
def herglotzGradV (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) : E :=
  gradient (fun v ↦ L (z.1, z.2.1, v, z.2.2.2)) z.2.2.1

/-- Definitional unfolding of `Variational.herglotzGradV`. -/
theorem herglotzGradV_def (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) :
    herglotzGradV L z = gradient (fun v ↦ L (z.1, z.2.1, v, z.2.2.2)) z.2.2.1 := by rfl

@[simp, grind =] theorem herglotzGradV_zero (z : ℝ × E × E × ℝ) :
    herglotzGradV (0 : ℝ × E × E × ℝ → ℝ) z = 0 := by simp [herglotzGradV]

/-- **First variation of the Herglotz action** along `(x, S₀)` in direction `y` on `[a, b]`. -/
def herglotzFirstVar (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E)
    (a b : ℝ) : ℝ :=
  Real.exp (∫ s in a..b, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s)) *
    ∫ τ in a..b,
      (⟪herglotzGradQ L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ), y τ⟫_ℝ +
        ⟪herglotzGradV L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ),
          derivWithin y (Icc a b) τ⟫_ℝ) *
      Real.exp (-(∫ s in a..τ, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s)))

/-- Definitional unfolding of `Variational.herglotzFirstVar`. -/
theorem herglotzFirstVar_def (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E)
    (a b : ℝ) :
    herglotzFirstVar L x S₀ y a b =
      Real.exp (∫ s in a..b, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s)) *
        ∫ τ in a..b,
          (⟪herglotzGradQ L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ), y τ⟫_ℝ +
            ⟪herglotzGradV L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ),
              derivWithin y (Icc a b) τ⟫_ℝ) *
          Real.exp (-(∫ s in a..τ, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s))) :=
  by rfl

@[simp, grind =] theorem herglotzFirstVar_same (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E)
    (S₀ : ℝ → ℝ) (y : ℝ → E) (a : ℝ) : herglotzFirstVar L x S₀ y a a = 0 := by
  simp [herglotzFirstVar]

@[simp, grind =] theorem herglotzFirstVar_zero_right (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E)
    (S₀ : ℝ → ℝ) (a b : ℝ) : herglotzFirstVar L x S₀ 0 a b = 0 := by simp [herglotzFirstVar]

@[simp, grind =] theorem herglotzFirstVar_smul_right (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E)
    (S₀ : ℝ → ℝ) (c : ℝ) (y : ℝ → E) (a b : ℝ) :
    herglotzFirstVar L x S₀ (c • y) a b = c * herglotzFirstVar L x S₀ y a b := by
  rw [herglotzFirstVar_def, herglotzFirstVar_def, mul_left_comm c]
  have hint : (∫ τ in a..b, (⟪herglotzGradQ L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ),
      (c • y) τ⟫_ℝ + ⟪herglotzGradV L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ),
      derivWithin (c • y) (Icc a b) τ⟫_ℝ) *
      Real.exp (-(∫ s in a..τ, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s)))) =
      c * ∫ τ in a..b, (⟪herglotzGradQ L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ), y τ⟫_ℝ +
      ⟪herglotzGradV L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ), derivWithin y (Icc a b) τ⟫_ℝ) *
      Real.exp (-(∫ s in a..τ, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [Pi.smul_apply, derivWithin_const_smul_field, real_inner_smul_right]; ring
  rw [hint]

/-- Conservative reduction of `Variational.herglotzFirstVar` to `TauCeti.firstVariation`. -/
theorem herglotzFirstVar_of_indep_S (L₀ : ℝ × E × E → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E)
    (a b : ℝ) :
    herglotzFirstVar (fun p ↦ L₀ (p.1, p.2.1, p.2.2.1)) x S₀ y a b =
      firstVariation (fun p ↦ gradient (fun q ↦ L₀ (p.1, q, p.2.2)) p.2.1)
        (fun p ↦ gradient (fun v ↦ L₀ (p.1, p.2.1, v)) p.2.2) x y a b := by
  simp [herglotzFirstVar_def, firstVariation_def, herglotzGradQ_def, herglotzGradV_def,
    herglotzDerivS_of_indep_S]

end FirstVarDefs

section SmoothFirstVarHelpers

/-- `C^m` regularity of `Variational.herglotzDerivS L` for `C^(m + 1)` `L`. -/
theorem contDiff_herglotzDerivS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞} {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ (m + 1) L) :
    ContDiff ℝ m (herglotzDerivS L) :=
  ((hL.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk
    (contDiff_fst.snd.snd.fst.prodMk contDiff_snd))) :
    ContDiff ℝ (m + 1) (Function.uncurry fun (z : ℝ × E × E × ℝ) (s : ℝ) ↦
      L (z.1, z.2.1, z.2.2.1, s))).fderiv
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)) le_rfl).clm_apply contDiff_const

/-- `C^m` regularity of `Variational.herglotzGradQ L` for `C^(m + 1)` `L`. -/
theorem contDiff_herglotzGradQ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ∞} {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ (m + 1) L) :
    ContDiff ℝ m (herglotzGradQ L) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    ((hL.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk
      (contDiff_fst.snd.snd.fst.prodMk contDiff_fst.snd.snd.snd))) :
      ContDiff ℝ (m + 1) (Function.uncurry fun (z : ℝ × E × E × ℝ) (q : E) ↦
        L (z.1, q, z.2.2.1, z.2.2.2))).fderiv (contDiff_fst.comp contDiff_snd) le_rfl)

/-- `C^m` regularity of `Variational.herglotzGradV L` for `C^(m + 1)` `L`. -/
theorem contDiff_herglotzGradV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ∞} {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ (m + 1) L) :
    ContDiff ℝ m (herglotzGradV L) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    ((hL.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk
      (contDiff_snd.prodMk contDiff_fst.snd.snd.snd))) :
      ContDiff ℝ (m + 1) (Function.uncurry fun (z : ℝ × E × E × ℝ) (v : E) ↦
        L (z.1, z.2.1, v, z.2.2.2))).fderiv
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)) le_rfl)

private lemma fderiv_L_triple_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 1 L) (t : ℝ) (q v : E) (s : ℝ)
    (δq δv : E) (δs : ℝ) :
    fderiv ℝ (fun p : E × E × ℝ ↦ L (t, p.1, p.2.1, p.2.2)) (q, v, s) (δq, δv, δs) =
      fderiv ℝ (fun q' ↦ L (t, q', v, s)) q δq +
        fderiv ℝ (fun v' ↦ L (t, q, v', s)) v δv +
        herglotzDerivS L (t, q, v, s) * δs := by
  have hd : DifferentiableAt ℝ (fun p : E × E × ℝ ↦ L (t, p.1, p.2.1, p.2.2)) (q, v, s) :=
    (hL.differentiable one_ne_zero (t, q, v, s)).comp (q, v, s)
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hd₂ : DifferentiableAt ℝ (fun y : E × ℝ ↦ L (t, q, y.1, y.2)) (v, s) :=
    hd.comp (v, s) (hasFDerivAt_prodMk_right q (v, s)).differentiableAt
  rw [TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hd (δq, δv, δs),
    TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hd₂ (δv, δs)]
  have hds : fderiv ℝ (fun s' ↦ L (t, q, v, s')) s δs = herglotzDerivS L (t, q, v, s) * δs := by
    rw [herglotzDerivS_def, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  rw [hds, add_assoc]

private lemma fderiv_L_triple_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 1 L) (t : ℝ) (q v : E) (s : ℝ)
    (δq δv : E) (δs : ℝ) :
    fderiv ℝ (fun p : E × E × ℝ ↦ L (t, p.1, p.2.1, p.2.2)) (q, v, s) (δq, δv, δs) =
      ⟪herglotzGradQ L (t, q, v, s), δq⟫_ℝ + ⟪herglotzGradV L (t, q, v, s), δv⟫_ℝ +
        herglotzDerivS L (t, q, v, s) * δs := by
  rw [fderiv_L_triple_normed hL]
  simp only [herglotzGradQ_def, herglotzGradV_def, inner_gradient_left]

private lemma herglotz_param_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ × E × E × ℝ → ℝ} (hL_cont : Continuous L) {x y : ℝ → E} {a b s₀ ε : ℝ}
    (hab : a < b) (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    {S : ℝ → ℝ} (hS : IsHerglotzActionSolOn L (fun t ↦ x t + ε • y t) a b s₀ S)
    {t : ℝ} (ht : t ∈ Icc a b) :
    S t = s₀ + ∫ τ in a..t, L (τ, x τ + ε • y τ,
      derivWithin x (Icc a b) τ + ε • derivWithin y (Icc a b) τ, S τ) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp [hS.1]
  have hu := uniqueDiffOn_Icc hab
  have hint : IntervalIntegrable (fun τ ↦ L (τ, x τ + ε • y τ,
      derivWithin x (Icc a b) τ + ε • derivWithin y (Icc a b) τ, S τ)) volume a t :=
    ((hL_cont.comp_continuousOn ((continuousOn_id.prodMk ((hx.add (hy.const_smul ε)).continuousOn
      |>.prodMk (((hx.continuousOn_derivWithin hu le_rfl).add
        (continuousOn_const.smul (hy.continuousOn_derivWithin hu le_rfl))).prodMk
        hS.2.1))).mono (Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc hat.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le
    (hS.2.1.mono (Icc_subset_Icc_right ht.2)) (fun τ hτ ↦ by
      have hτ_ab : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
      rw [← derivWithin_add_smul_Icc hab hx hy ε hτ_ab]
      exact (hS.2.2 τ hτ_ab).hasDerivAt (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))) hint
  rw [hS.1] at hftc; linarith

private lemma continuousOn_of_hasDerivAt_param {a b δ c₀ c₁ : ℝ} {S : ℝ → ℝ → ℝ}
    (hc : Icc c₀ c₁ ⊆ Ioo (-δ) δ) (h0 : c₀ ≤ 0 ∧ 0 ≤ c₁) (hS0 : ContinuousOn (S 0) (Icc a b))
    (hS_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun r ↦ S r t) ε)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ S p.1 p.2) (Icc c₀ c₁ ×ˢ Icc a b) := by
  have hc0c1 : c₀ ≤ c₁ := h0.1.trans h0.2
  let g : ↥(Icc c₀ c₁ ×ˢ Icc a b) → ℝ → ℝ := fun q r ↦
    deriv (fun u ↦ S u q.val.2) (projIcc c₀ c₁ hc0c1 r)
  have hg_cont : Continuous g.uncurry := hS'_cont.comp_continuous
    ((continuous_subtypeVal.comp ((continuous_projIcc (h := hc0c1)).comp continuous_snd)).prodMk
      (continuous_snd.comp (continuous_subtypeVal.comp continuous_fst)))
    fun p ↦ ⟨hc (projIcc c₀ c₁ hc0c1 p.2).property, p.1.property.2⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((hS0.comp_continuous (continuous_snd.comp continuous_subtypeVal) fun q ↦ q.property.2).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (a₀ := (0 : ℝ)) hg_cont (continuous_fst.comp continuous_subtypeVal))).congr fun q ↦ ?_
  simp only [domRestrict_apply]
  have hcongr : (∫ r in (0 : ℝ)..q.val.1, g q r) =
      ∫ r in (0 : ℝ)..q.val.1, deriv (fun u ↦ S u q.val.2) r :=
    intervalIntegral.integral_congr fun r hr ↦ by
      simp only [g, projIcc_of_mem hc0c1 (uIcc_subset_Icc h0 q.property.1 hr)]
  have hftc : (∫ r in (0 : ℝ)..q.val.1, deriv (fun u ↦ S u q.val.2) r) =
      S q.val.1 q.val.2 - S 0 q.val.2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ (hS_diff r (hc
          (uIcc_subset_Icc h0 q.property.1 hr)) q.val.2 q.property.2).hasDerivAt)
      ((hS'_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr ↦ ⟨hc (uIcc_subset_Icc h0 q.property.1 hr), q.property.2⟩).intervalIntegrable)
  change S 0 q.val.2 + ∫ r in (0 : ℝ)..q.val.1, g q r = S q.val.1 q.val.2
  rw [hcongr, hftc]; ring

private lemma continuousOn_jet4_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c₀ c₁ : ℝ} (hab : a < b) {x y : ℝ → E} {S : ℝ → ℝ → ℝ}
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    (hS_p : ContinuousOn (fun p : ℝ × ℝ ↦ S p.1 p.2) (Icc c₀ c₁ ×ˢ Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, x p.2 + p.1 • y p.2,
      derivWithin x (Icc a b) p.2 + p.1 • derivWithin y (Icc a b) p.2, S p.1 p.2))
      (Icc c₀ c₁ ×ˢ Icc a b) := by
  have hu := uniqueDiffOn_Icc hab
  have hsnd : MapsTo Prod.snd (Icc c₀ c₁ ×ˢ Icc a b) (Icc a b) := fun _ h ↦ h.2
  exact continuousOn_snd.prodMk (((hx.continuousOn.comp continuousOn_snd hsnd).add
    (continuousOn_fst.smul (hy.continuousOn.comp continuousOn_snd hsnd))).prodMk
    (((hx.continuousOn_derivWithin hu le_rfl).comp continuousOn_snd hsnd).add
      (continuousOn_fst.smul ((hy.continuousOn_derivWithin hu le_rfl).comp
        continuousOn_snd hsnd)) |>.prodMk hS_p))

private lemma hasDerivAt_integral_Icc_param {a b c₀ c₁ ε₀ t : ℝ} (ht : t ∈ Icc a b)
    (hc_nhds : Icc c₀ c₁ ∈ 𝓝 ε₀) {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn F.uncurry (Icc c₀ c₁ ×ˢ Icc a b))
    (hF'_cont : ContinuousOn F'.uncurry (Icc c₀ c₁ ×ˢ Icc a b))
    (hderiv : ∀ τ ∈ Ioc a t, ∀ ε ∈ Icc c₀ c₁, HasDerivAt (fun r ↦ F r τ) (F' ε τ) ε) :
    HasDerivAt (fun ε ↦ ∫ τ in a..t, F ε τ) (∫ τ in a..t, F' ε₀ τ) ε₀ := by
  have hε₀ : ε₀ ∈ Icc c₀ c₁ := mem_of_mem_nhds hc_nhds
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cont.norm
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := ε₀)
    (s := Icc c₀ c₁) (bound := fun _ ↦ M) hc_nhds
    (Filter.eventually_of_mem hc_nhds fun ε hε ↦ by
      have hFc : ContinuousOn (F ε) (Icc a t) := hF_cont.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hε, hsub hτ⟩
      simpa only [uIoc_of_le ht.1] using
        (hFc.intervalIntegrable_of_Icc ht.1).1.aestronglyMeasurable)
    ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hτ ↦ ⟨hε₀, hsub hτ⟩).intervalIntegrable_of_Icc ht.1)
    (by
      have hF'c : ContinuousOn (F' ε₀) (Icc a t) := hF'_cont.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hε₀, hsub hτ⟩
      simpa only [uIoc_of_le ht.1] using
        (hF'c.intervalIntegrable_of_Icc ht.1).1.aestronglyMeasurable)
    (Eventually.of_forall fun τ hτ ε hε ↦ by
      rw [uIoc_of_le ht.1] at hτ
      exact hM (mem_image_of_mem (fun w : ℝ × ℝ ↦ ‖F'.uncurry w‖)
        (mk_mem_prod hε (hsub (Ioc_subset_Icc_self hτ)))))
    intervalIntegrable_const
    (Eventually.of_forall fun τ hτ ε hε ↦
      hderiv τ (uIoc_of_le ht.1 ▸ hτ) ε hε)).2

/-- Integral formula for the first parameter derivative `∂_ε S(ε₀, t)` of any `C¹` Herglotz action
family at an arbitrary parameter `ε₀ ∈ (-δ, δ)`. -/
theorem herglotzAction_param_deriv_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 1 L) {x y : ℝ → E}
    {a b s₀ δ : ℝ} {S₀ : ℝ → ℝ} {S : ℝ → ℝ → ℝ} (hab : a < b) (hδ : 0 < δ)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b)) (hS0 : S 0 = S₀)
    (hS_sol : ∀ ε ∈ Ioo (-δ) δ, IsHerglotzActionSolOn L (fun t ↦ x t + ε • y t) a b s₀ (S ε))
    (hS_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun r ↦ S r t) ε)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc a b))
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo (-δ) δ) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun ε ↦ S ε t)
      (∫ τ in a..t, fderiv ℝ (fun p : E × E × ℝ ↦ L (τ, p.1, p.2.1, p.2.2))
        (x τ + ε₀ • y τ, derivWithin x (Icc a b) τ + ε₀ • derivWithin y (Icc a b) τ, S ε₀ τ)
        (y τ, derivWithin y (Icc a b) τ, deriv (fun r ↦ S r τ) ε₀)) ε₀ := by
  let x' := derivWithin x (Icc a b); let y' := derivWithin y (Icc a b)
  let c₀ : ℝ := min 0 ((-δ + ε₀) / 2); let c₁ : ℝ := max 0 ((ε₀ + δ) / 2)
  have hc_sub : Icc c₀ c₁ ⊆ Ioo (-δ) δ := fun r hr ↦
    ⟨lt_of_lt_of_le (lt_min (neg_lt_zero.2 hδ) (by linarith [hε₀.1])) hr.1,
      lt_of_le_of_lt hr.2 (max_lt hδ (by linarith [hε₀.2]))⟩
  have hc_nhds : Icc c₀ c₁ ∈ 𝓝 ε₀ := Icc_mem_nhds
    (lt_of_le_of_lt (min_le_right _ _) (by linarith [hε₀.1]))
    (lt_of_lt_of_le (by linarith [hε₀.2]) (le_max_right _ _))
  have hjet := continuousOn_jet4_param hab hx hy (continuousOn_of_hasDerivAt_param hc_sub
    ⟨min_le_left _ _, le_max_left _ _⟩ (hS0 ▸ (hS_sol 0 ⟨neg_lt_zero.2 hδ, hδ⟩).2.1)
    hS_diff hS'_cont)
  let F : ℝ → ℝ → ℝ := fun ε τ ↦ L (τ, x τ + ε • y τ, x' τ + ε • y' τ, S ε τ)
  let F' : ℝ → ℝ → ℝ := fun ε τ ↦ fderiv ℝ (fun p : E × E × ℝ ↦ L (τ, p.1, p.2.1, p.2.2))
    (x τ + ε • y τ, x' τ + ε • y' τ, S ε τ) (y τ, y' τ, deriv (fun r ↦ S r τ) ε)
  have hD_cont : Continuous (fun q : ℝ × (E × E × ℝ) ↦
      fderiv ℝ (fun p : E × E × ℝ ↦ L (q.1, p.1, p.2.1, p.2.2)) q.2) :=
    Continuous.fderiv_one (hL.comp (contDiff_fst.fst.prodMk
      (contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd))) :
      ContDiff ℝ 1 (Function.uncurry fun (q : ℝ × (E × E × ℝ)) (p : E × E × ℝ) ↦
        L (q.1, p.1, p.2.1, p.2.2))) continuous_snd
  have hsnd : MapsTo Prod.snd (Icc c₀ c₁ ×ˢ Icc a b) (Icc a b) := fun _ h ↦ h.2
  have hF'_cont : ContinuousOn F'.uncurry (Icc c₀ c₁ ×ˢ Icc a b) :=
    (hD_cont.comp_continuousOn hjet).clm_apply
      ((hy.continuousOn.comp continuousOn_snd hsnd).prodMk
        (((hy.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).comp continuousOn_snd
          hsnd).prodMk (hS'_cont.mono (prod_mono_left hc_sub))))
  have hpt : ∀ τ ∈ Ioc a t, ∀ ε ∈ Icc c₀ c₁, HasDerivAt (fun r ↦ F r τ) (F' ε τ) ε := by
    intro τ hτ ε hε
    have h1 : HasFDerivAt (fun p : E × E × ℝ ↦ L (τ, p.1, p.2.1, p.2.2))
        (fderiv ℝ (fun p : E × E × ℝ ↦ L (τ, p.1, p.2.1, p.2.2))
          (x τ + ε • y τ, x' τ + ε • y' τ, S ε τ))
        (x τ + ε • y τ, x' τ + ε • y' τ, S ε τ) :=
      ((hL.differentiable one_ne_zero _).comp _
        ((differentiableAt_const τ).prodMk differentiableAt_id)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt ε (HasDerivAt.prodMk
      (((hasDerivAt_id' ε).smul_const (y τ)).const_add (x τ))
      (HasDerivAt.prodMk (((hasDerivAt_id' ε).smul_const (y' τ)).const_add (x' τ))
        (hS_diff ε (hc_sub hε) τ (Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hτ))).hasDerivAt))
    exact h2.congr_deriv (by simp [F'])
  have hF_cont : ContinuousOn F.uncurry (Icc c₀ c₁ ×ˢ Icc a b) :=
    hL.continuous.comp_continuousOn hjet
  have hmain := hasDerivAt_integral_Icc_param ht hc_nhds hF_cont hF'_cont hpt
  refine (hmain.const_add s₀).congr_of_eventuallyEq ?_
  filter_upwards [hc_nhds] with ε hε
  exact herglotz_param_integral_eq hL.continuous hab hx hy (hS_sol ε (hc_sub hε)) ht

private def herglotzBumpField {E : Type*} [SMul ℝ E] [Add E] (L : ℝ × E × E × ℝ → ℝ)
    (β : ContDiffBump (0 : ℝ)) (q : ((ℝ × ℝ) × (E × E) × (E × E)) × (ℝ × ℝ)) : ℝ × ℝ :=
  (0, β q.2.1 * β (q.2.2 - q.1.1.2) *
    L (q.1.1.1, q.1.2.1.1 + q.2.1 • q.1.2.2.1, q.1.2.1.2 + q.2.1 • q.1.2.2.2, q.2.2))

private lemma contDiff_herglotzBumpField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ (n + 1) L)
    (β : ContDiffBump (0 : ℝ)) : ContDiff ℝ (n + 1) (herglotzBumpField L β) := by
  have hβ : ContDiff ℝ (n + 1) β := (β.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)
  exact contDiff_const.prodMk (((hβ.comp contDiff_snd.fst).mul
    (hβ.comp (contDiff_snd.snd.sub contDiff_fst.fst.snd))).mul
    (hL.comp (contDiff_fst.fst.fst.prodMk
      ((contDiff_fst.snd.fst.fst.add (contDiff_snd.fst.smul contDiff_fst.snd.snd.fst)).prodMk
        ((contDiff_fst.snd.fst.snd.add
          (contDiff_snd.fst.smul contDiff_fst.snd.snd.snd)).prodMk contDiff_snd.snd)))))

private lemma herglotz_bump_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {L : ℝ × E × E × ℝ → ℝ} {a b : ℝ} {S₀ : ℝ → ℝ}
    (hS₀ : ContinuousOn S₀ (Icc a b)) {β : ContDiffBump (0 : ℝ)} (hβ2 : β.rOut = 2)
    (hG : ContDiff ℝ (n + 1) (herglotzBumpField L β))
    {c : ℝ → (ℝ × ℝ) × (E × E) × (E × E)} (hc_cont : ContinuousOn c (Icc a b))
    (hc_eq : ∀ τ, (c τ).1.2 = S₀ τ) :
    ∃ K ≥ 0, ∀ τ ∈ Icc a b, ∀ w₁ w₂ : ℝ × ℝ,
      ‖herglotzBumpField L β (c τ, w₁) - herglotzBumpField L β (c τ, w₂)‖ ≤ K * ‖w₁ - w₂‖ := by
  obtain ⟨M_S, hM_S⟩ := isCompact_Icc.bddAbove_image hS₀.norm
  let K_box : Set (ℝ × ℝ) := closedBall (0 : ℝ) 2 ×ˢ closedBall (0 : ℝ) (M_S + 2)
  have hG1 : ContDiff ℝ 1 (Function.uncurry fun
      (z : ((ℝ × ℝ) × (E × E) × (E × E)) × (ℝ × ℝ)) (w : ℝ × ℝ) ↦
      herglotzBumpField L β (z.1, w)) :=
    (hG.of_le (by exact_mod_cast le_add_self)).comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hD₁ : Continuous (fun z : ((ℝ × ℝ) × (E × E) × (E × E)) × (ℝ × ℝ) ↦
      fderiv ℝ (fun w ↦ herglotzBumpField L β (z.1, w)) z.2) :=
    Continuous.fderiv_one hG1 continuous_snd
  obtain ⟨K₀, hK₀⟩ := ((isCompact_Icc.image_of_continuousOn hc_cont).prod
    ((isCompact_closedBall (0 : ℝ) 2).prod (isCompact_closedBall (0 : ℝ) (M_S + 2)))).bddAbove_image
    hD₁.norm.continuousOn
  refine ⟨max K₀ 0, le_max_right _ _, fun τ hτ w₁ w₂ ↦ ?_⟩
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ ((hG.differentiable (by simp) (c τ, w)).comp w
      ((differentiableAt_const (c τ)).prodMk differentiableAt_id)))
    (fun w _ ↦ ?_) (mem_univ w₂) (mem_univ w₁)
  by_cases hw : w ∈ K_box
  · have hmem : (c τ, w) ∈ (c '' Icc a b) ×ˢ K_box := ⟨⟨τ, hτ, rfl⟩, hw⟩
    exact (hK₀ (mem_image_of_mem (fun z : ((ℝ × ℝ) × (E × E) × (E × E)) × (ℝ × ℝ) ↦
      ‖fderiv ℝ (fun w' ↦ herglotzBumpField L β (z.1, w')) z.2‖) hmem)).trans (le_max_left _ _)
  · have hev : (fun w' ↦ herglotzBumpField L β (c τ, w')) =ᶠ[𝓝 w] 0 := by
      filter_upwards [((isClosed_closedBall.prod isClosed_closedBall :
        IsClosed K_box).isOpen_compl).mem_nhds hw] with w' hw'
      simp only [mem_compl_iff, mem_prod, mem_closedBall, dist_zero_right,
        Real.norm_eq_abs, not_and_or, not_le] at hw'
      have hzero : β w'.1 * β (w'.2 - S₀ τ) = 0 := by
        rcases hw' with hε' | hz'
        · rw [β.zero_of_le_dist (by simpa [Real.dist_eq, hβ2] using hε'.le), zero_mul]
        · have h2 : (2 : ℝ) ≤ |w'.2 - S₀ τ| := by
            have hle : |w'.2| - |S₀ τ| ≤ |w'.2 - S₀ τ| := abs_sub_abs_le_abs_sub w'.2 (S₀ τ)
            linarith [hM_S (mem_image_of_mem (fun t ↦ ‖S₀ t‖) hτ), Real.norm_eq_abs (S₀ τ)]
          rw [β.zero_of_le_dist (x := w'.2 - S₀ τ) (by simpa [Real.dist_eq, hβ2] using h2),
            mul_zero]
      change herglotzBumpField L β (c τ, w') = (0, 0)
      rw [herglotzBumpField, hc_eq τ, hzero, zero_mul]
    change (herglotzBumpField L β ∘ Prod.mk (c τ)) =ᶠ[𝓝 w] 0 at hev
    rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]; exact le_max_right _ _

private lemma continuousOn_iteratedDeriv_eval {n : ℕ∞} {a b δ : ℝ}
    {Φ_path : ℝ → C(Icc a b, ℝ × ℝ)} {S : ℝ → ℝ → ℝ} (hΦ_path : ContDiff ℝ (n + 1) Φ_path)
    (hS_eq : ∀ (ε : ℝ) (t : Icc a b), S ε t = (Φ_path ε t).2)
    {k : ℕ} (hk : (k : ℕ∞) ≤ n + 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun ε ↦ S ε p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc a b) := by
  have heval : Continuous (fun p : ℝ × Icc a b ↦ ((iteratedDeriv k Φ_path p.1) p.2).2) :=
    continuous_snd.comp (continuous_eval.comp
      (((hΦ_path.continuous_iteratedDeriv k (by exact_mod_cast hk)).comp
        continuous_fst).prodMk continuous_snd))
  rw [continuousOn_iff_continuous_domRestrict]
  refine (heval.comp ((continuous_fst.comp continuous_subtypeVal).prodMk
    ((continuous_snd.comp continuous_subtypeVal).subtype_mk fun p ↦
        (mem_prod.1 p.property).2))).congr
    fun p ↦ ?_
  simp only [domRestrict_apply, Function.comp_apply]
  let ev : C(Icc a b, ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousMap.evalCLM (R := ℝ) ⟨p.val.2, p.property.2⟩)
  have hfun : (fun ε ↦ S ε p.val.2) = ev ∘ Φ_path := by
    ext ε; exact hS_eq ε ⟨p.val.2, p.property.2⟩
  rw [hfun, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  exact (congrArg (fun M ↦ M (fun _ ↦ 1)) (ev.iteratedFDeriv_comp_left
    (hΦ_path.contDiffAt (x := p.val.1)) (by exact_mod_cast hk))).symm

private lemma herglotz_local_flow_of_field {n : ℕ∞} {F : ℝ → ℝ × ℝ → ℝ × ℝ}
    {a b s₀ K : ℝ} {S₀ : ℝ → ℝ} (hab : a < b) (hK_nn : 0 ≤ K)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ (n + 1) (F τ))
    (hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ n + 1 →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ k (F q.1) q.2) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ w₁ w₂ : ℝ × ℝ, ‖F τ w₁ - F τ w₂‖ ≤ K * ‖w₁ - w₂‖)
    (hF_fst : ∀ τ w, (F τ w).1 = 0) (hS₀_cont : ContinuousOn S₀ (Icc a b)) (hS₀_a : S₀ a = s₀)
    (hS₀_ode : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ ((0 : ℝ), S₀ τ)) (F t (0, S₀ t)) (Icc a b) t) :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ S : ℝ → ℝ → ℝ, S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, S ε a = s₀ ∧ ContinuousOn (S ε) (Icc a b) ∧
        ∀ t ∈ Icc a b, |S ε t - S₀ t| ≤ 1 ∧
          HasDerivWithinAt (S ε) (F t (ε, S ε t)).2 (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ContDiff ℝ (n + 1) (fun ε ↦ S ε t)) ∧
      (∀ k : ℕ, (k : ℕ∞) ≤ n + 1 → ContinuousOn (fun p : ℝ × ℝ ↦
        iteratedDeriv k (fun ε ↦ S ε p.2) p.1) (Ioo (-δ) δ ×ˢ Icc a b)) := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.2 hab.le
  let Φ : (ℝ × ℝ) → ℝ → (ℝ × ℝ) := fun p ↦ ODE.nonautFlow F a b a p
  have hΦ0 : EqOn (fun t ↦ (0, S₀ t)) (Φ (0, s₀)) (Icc a b) :=
    ODE.eq_nonautFlow_of_hasDerivWithinAt ha_mem hF_cont hF_lip
      (continuousOn_const.prodMk hS₀_cont) (by simp [hS₀_a]) hS₀_ode
  have hΦ_fst : ∀ ε : ℝ, ∀ t ∈ Icc a b, (Φ (ε, s₀) t).1 = ε := fun ε t ht ↦ by
    have hint := ODE.nonautFlow_eq_integral ha_mem hF_cont hF_lip (ε, s₀) ht
    have hFc : ContinuousOn (fun s ↦ F s (Φ (ε, s₀) s)) (Icc a t) :=
      (hF_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ha_mem hF_cont hF_lip
        (ε, s₀))) fun _ h ↦ ⟨h, mem_univ _⟩).mono (Icc_subset_Icc_right ht.2)
    have hlin := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm
      (hFc.intervalIntegrable_of_Icc (μ := volume) ht.1)
    have h0 : (∫ s in a..t, ContinuousLinearMap.fst ℝ ℝ ℝ (F s (Φ (ε, s₀) s))) = 0 := by
      simp [hF_fst]
    have h1 := congrArg Prod.fst hint; simp only [Prod.fst_add] at h1
    change (Φ (ε, s₀) t).1 = ε + (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (∫ s in a..t, F s (Φ (ε, s₀) s)) at h1
    rw [← hlin, h0, add_zero] at h1
    exact h1
  let δ : ℝ := Real.exp (-(K * (b - a)))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le_one : δ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hab.le, hK_nn])
  let S : ℝ → ℝ → ℝ := fun ε t ↦ if t ∈ Icc a b then (Φ (ε, s₀) t).2 else S₀ t
  have hS_at : ∀ ε t, t ∈ Icc a b → S ε t = (Φ (ε, s₀) t).2 := fun ε t ht ↦ by
    dsimp only [S]; rw [ite_eq_left_iff]; exact fun h ↦ absurd ht h
  let Φ_path : ℝ → C(Icc a b, ℝ × ℝ) := fun ε ↦ ⟨fun t : Icc a b ↦ Φ (ε, s₀) t,
    (ODE.continuousOn_nonautFlow ha_mem hF_cont hF_lip (ε, s₀)).comp_continuous
      continuous_subtypeVal fun t ↦ t.property⟩
  have hΦ_path : ContDiff ℝ (n + 1) Φ_path :=
    (ODE.contDiff_nonautFlow_path ha_mem hF_cont hF_smooth hF_iter hF_lip).comp
      (contDiff_id.prodMk contDiff_const)
  have hS0 : S 0 = S₀ := by
    ext t; by_cases ht : t ∈ Icc a b
    · rw [hS_at 0 t ht, ← hΦ0 ht]
    · dsimp only [S]; rw [ite_eq_right_iff]; exact fun h ↦ absurd h ht
  have hS_sol : ∀ ε ∈ Ioo (-δ) δ, S ε a = s₀ ∧ ContinuousOn (S ε) (Icc a b) ∧
      ∀ t ∈ Icc a b, |S ε t - S₀ t| ≤ 1 ∧
        HasDerivWithinAt (S ε) (F t (ε, S ε t)).2 (Icc a b) t := by
    intro ε hε
    refine ⟨?_, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
    · rw [hS_at ε a ha_mem]; simp [Φ, ODE.nonautFlow_init F ha_mem]
    · exact (continuous_snd.comp_continuousOn
        (ODE.continuousOn_nonautFlow ha_mem hF_cont hF_lip (ε, s₀))).congr
        fun t ht ↦ hS_at ε t ht
    · have hΦ0_snd : (Φ (0, s₀) t).2 = S₀ t := (congrArg Prod.snd (hΦ0 ht)).symm
      rw [hS_at ε t ht, ← hΦ0_snd]
      calc |(Φ (ε, s₀) t).2 - (Φ (0, s₀) t).2|
        _ ≤ ‖Φ (ε, s₀) t - Φ (0, s₀) t‖ := by
            simpa [Real.norm_eq_abs] using norm_snd_le (Φ (ε, s₀) t - Φ (0, s₀) t)
        _ ≤ dist (ε, s₀) (0, s₀) * Real.exp (K * |t - a|) := by
            simpa [dist_eq_norm, Φ] using
              ODE.dist_nonautFlow_self_le ha_mem ht hF_cont hF_lip (ε, s₀) (0, s₀)
        _ ≤ |ε| * Real.exp (K * (b - a)) := by
            gcongr; · simp [Prod.dist_eq]
            · rw [abs_of_nonneg (sub_nonneg.2 ht.1)]; exact sub_le_sub_right ht.2 a
        _ ≤ δ * Real.exp (K * (b - a)) := by gcongr; exact (abs_lt.2 hε).le
        _ = 1 := by simp [δ, ← Real.exp_add]
    · have hd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (ODE.hasDerivWithinAt_nonautFlow ha_mem hF_cont hF_lip (ε, s₀) ht)).congr
        (fun r hr ↦ hS_at ε r hr) (hS_at ε t ht)
      refine hd.congr_deriv ?_
      change (F t (Φ (ε, s₀) t)).2 = (F t (ε, S ε t)).2
      rw [← Prod.mk.eta (p := Φ (ε, s₀) t), hΦ_fst ε t ht, hS_at ε t ht]
  have hS_cd : ∀ t ∈ Icc a b, ContDiff ℝ (n + 1) (fun ε ↦ S ε t) := fun t ht ↦ by
    have hev : (fun ε : ℝ ↦ S ε t) =
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousMap.evalCLM (R := ℝ) ⟨t, ht⟩)) ∘
          Φ_path := by ext ε; exact hS_at ε t ht
    rw [hev]; exact ContinuousLinearMap.contDiff _ |>.comp hΦ_path
  have hS_cont : ∀ k : ℕ, (k : ℕ∞) ≤ n + 1 → ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDeriv k (fun ε ↦ S ε p.2) p.1) (Ioo (-δ) δ ×ˢ Icc a b) := fun k hk ↦
    continuousOn_iteratedDeriv_eval hΦ_path (fun ε t ↦ hS_at ε t.val t.property) hk
  exact ⟨δ, hδ_pos, hδ_le_one, S, hS0, hS_sol, hS_cd, hS_cont⟩

private lemma herglotz_local_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ (n + 1) L) {x y : ℝ → E} {a b s₀ : ℝ}
    {S₀ : ℝ → ℝ} (hab : a < b) (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hy : ContDiffOn ℝ 1 y (Icc a b)) (hS₀ : IsHerglotzActionSolOn L x a b s₀ S₀) :
    ∃ δ > 0, ∃ S : ℝ → ℝ → ℝ, S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, IsHerglotzActionSolOn L (fun t ↦ x t + ε • y t) a b s₀ (S ε)) ∧
      (∀ t ∈ Icc a b, ContDiff ℝ (n + 1) (fun ε ↦ S ε t)) ∧
      (∀ k : ℕ, (k : ℕ∞) ≤ n + 1 → ContinuousOn (fun p : ℝ × ℝ ↦
        iteratedDeriv k (fun ε ↦ S ε p.2) p.1) (Ioo (-δ) δ ×ˢ Icc a b)) := by
  let x' := derivWithin x (Icc a b); let y' := derivWithin y (Icc a b)
  obtain ⟨β, hβ1_r, hβ2_r⟩ : ∃ β : ContDiffBump (0 : ℝ), β.rIn = 1 ∧ β.rOut = 2 :=
    ⟨⟨1, 2, zero_lt_one, one_lt_two⟩, rfl, rfl⟩
  have hG : ContDiff ℝ (n + 1) (herglotzBumpField L β) := contDiff_herglotzBumpField hL β
  let c : ℝ → (ℝ × ℝ) × (E × E) × (E × E) := fun τ ↦ ((τ, S₀ τ), (x τ, x' τ), (y τ, y' τ))
  have hu := uniqueDiffOn_Icc hab
  have hc_cont : ContinuousOn c (Icc a b) := (continuousOn_id.prodMk hS₀.2.1).prodMk
    ((hx.continuousOn.prodMk (hx.continuousOn_derivWithin hu le_rfl)).prodMk
      (hy.continuousOn.prodMk (hy.continuousOn_derivWithin hu le_rfl)))
  have hcomp : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ (c q.1, q.2)) (Icc a b ×ˢ univ) :=
    (hc_cont.comp (continuousOn_fst (s := Icc a b ×ˢ univ)) fun _ h ↦ h.1).prodMk
      continuousOn_snd
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ w ↦ herglotzBumpField L β (c τ, w)
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ n + 1 →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ k (F q.1) q.2) (Icc a b ×ˢ univ) := by
    intro k hk
    have hG_iter : Continuous (fun z : ((ℝ × ℝ) × (E × E) × (E × E)) × (ℝ × ℝ) ↦
        iteratedFDeriv ℝ k (fun w ↦ herglotzBumpField L β (z.1, w)) z.2) :=
      _root_.ContDiff.continuous_iteratedFDeriv_prod_right
        (f := herglotzBumpField L β) hG k (by exact_mod_cast hk)
    exact (hG_iter.comp_continuousOn hcomp).congr fun _ _ ↦ rfl
  obtain ⟨K, hK_nn, hF_lip⟩ := herglotz_bump_lip hS₀.2.1 hβ2_r hG hc_cont (fun _ ↦ rfl)
  have hβ0 : β 0 = 1 := β.one_of_mem_closedBall (mem_closedBall_self (by norm_num [hβ1_r]))
  have hS₀_ode : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ ((0 : ℝ), S₀ τ)) (F t (0, S₀ t)) (Icc a b) t := fun t ht ↦ by
    refine ((hasDerivWithinAt_const t (Icc a b) (0 : ℝ)).prodMk (hS₀.2.2 t ht)).congr_deriv ?_
    have hR : F t (0, S₀ t) = (0, β 0 * β (S₀ t - S₀ t) *
        L (t, x t + (0 : ℝ) • y t, x' t + (0 : ℝ) • y' t, S₀ t)) := rfl
    rw [hR, sub_self, hβ0, one_mul, one_mul, zero_smul, add_zero, zero_smul, add_zero]
  obtain ⟨δ, hδ_pos, hδ_le_one, S, hS0, hS_sol, hS_cd, hS_cont⟩ := herglotz_local_flow_of_field
    (F := F) hab hK_nn ((hG.continuous.comp_continuousOn hcomp).congr fun _ _ ↦ rfl)
    (fun _ _ ↦ hG.comp (contDiff_const.prodMk contDiff_id)) hF_iter hF_lip (fun _ _ ↦ rfl)
    hS₀.2.1 hS₀.1 hS₀_ode
  have hS_sol' : ∀ ε ∈ Ioo (-δ) δ,
      IsHerglotzActionSolOn L (fun t ↦ x t + ε • y t) a b s₀ (S ε) := by
    intro ε hε
    obtain ⟨hSa, hSc, hSd⟩ := hS_sol ε hε
    refine ⟨hSa, hSc, fun t ht ↦ ?_⟩
    have hβ1 : β ε = 1 := β.one_of_mem_closedBall
      (by simpa [mem_closedBall, Real.dist_eq, hβ1_r] using (abs_lt.2 hε).le.trans hδ_le_one)
    have hβ2 : β (S ε t - S₀ t) = 1 := β.one_of_mem_closedBall
      (by simpa [mem_closedBall, Real.dist_eq, hβ1_r] using (hSd t ht).1)
    refine (hSd t ht).2.congr_deriv ?_
    have hLHS : (F t (ε, S ε t)).2 = β ε * β (S ε t - S₀ t) *
        L (t, x t + ε • y t, x' t + ε • y' t, S ε t) := rfl
    rw [hLHS, hβ1, hβ2, one_mul, one_mul]
    exact congrArg (fun v ↦ L (t, x t + ε • y t, v, S ε t))
      (derivWithin_add_smul_Icc hab hx hy ε ht).symm
  exact ⟨δ, hδ_pos, S, hS0, hS_sol', hS_cd, hS_cont⟩

/-- **Existence and `C^(n+1)` regularity of local Herglotz action families.** -/
theorem exists_contDiffAt_herglotzAction_family {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ∞} {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ (n + 1) L)
    {x y : ℝ → E} {a b s₀ : ℝ} {S₀ : ℝ → ℝ} (hab : a < b) (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hy : ContDiffOn ℝ 1 y (Icc a b)) (hS₀ : IsHerglotzActionSolOn L x a b s₀ S₀) :
    ∃ δ > 0, ∃ S : ℝ → ℝ → ℝ,
      S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, IsHerglotzActionSolOn L (fun t ↦ x t + ε • y t) a b s₀ (S ε)) ∧
      (∀ t ∈ Icc a b, ContDiff ℝ (n + 1) (fun ε ↦ S ε t)) ∧
      (∀ k : ℕ, (k : ℕ∞) ≤ n + 1 →
        ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun ε ↦ S ε p.2) p.1)
          (Ioo (-δ) δ ×ˢ Icc a b)) ∧
      ContDiffOn ℝ 1 (fun t ↦ deriv (fun ε ↦ S ε t) 0) (Icc a b) ∧
      deriv (fun ε ↦ S ε a) 0 = 0 ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ deriv (fun ε ↦ S ε τ) 0)
        (fderiv ℝ (fun p : E × E ↦ L (t, p.1, p.2, S₀ t))
          (x t, derivWithin x (Icc a b) t) (y t, derivWithin y (Icc a b) t) +
          herglotzDerivS L (t, x t, derivWithin x (Icc a b) t, S₀ t) *
            deriv (fun ε ↦ S ε t) 0) (Icc a b) t := by
  obtain ⟨δ, hδ_pos, S, hS0, hS_sol, hS_cd, hS_cont⟩ := herglotz_local_flow hL hab hx hy hS₀
  let x' := derivWithin x (Icc a b); let y' := derivWithin y (Icc a b)
  have hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc a b) := by simpa [iteratedDeriv_one] using hS_cont 1 (by simp)
  have hparam : ∀ t ∈ Icc a b, deriv (fun ε ↦ S ε t) 0 =
      ∫ τ in a..t, (fderiv ℝ (fun p : E × E ↦ L (τ, p.1, p.2, S₀ τ)) (x τ, x' τ) (y τ, y' τ) +
        herglotzDerivS L (τ, x τ, x' τ, S₀ τ) * deriv (fun ε ↦ S ε τ) 0) := fun t ht ↦ by
    refine (herglotzAction_param_deriv_eq_integral (hL.of_le (by simp)) hab hδ_pos hx hy
      hS0 hS_sol (fun ε _ t ht ↦ (hS_cd t ht).differentiable (by simp) ε)
      hS'_cont ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩ ht).deriv.trans
      (intervalIntegral.integral_congr fun τ _ ↦ ?_)
    simp only [zero_smul, add_zero, hS0, fderiv_L_triple_normed (hL.of_le (by simp))]
    have hd2 : DifferentiableAt ℝ (fun p : E × E ↦ L (τ, p.1, p.2, S₀ τ)) (x τ, x' τ) :=
      ((hL.of_le (by simp)).differentiable one_ne_zero (τ, x τ, x' τ, S₀ τ)).comp (x τ, x' τ)
        ((differentiableAt_const τ).prodMk
          (differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const _))))
    rw [TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hd2 (y τ, y' τ)]
  have hu := uniqueDiffOn_Icc hab
  have hA_cont : ContinuousOn (fun t ↦
      fderiv ℝ (fun p : E × E ↦ L (t, p.1, p.2, S₀ t)) (x t, x' t) (y t, y' t) +
        herglotzDerivS L (t, x t, x' t, S₀ t) * deriv (fun ε ↦ S ε t) 0) (Icc a b) := by
    have hD_cont : Continuous (fun q : (ℝ × ℝ) × (E × E) ↦
        fderiv ℝ (fun p : E × E ↦ L (q.1.1, p.1, p.2, q.1.2)) q.2) :=
      Continuous.fderiv_one ((hL.of_le (by simp)).comp (contDiff_fst.fst.fst.prodMk
        (contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk contDiff_fst.fst.snd))) :
        ContDiff ℝ 1 (Function.uncurry fun (q : (ℝ × ℝ) × (E × E)) (p : E × E) ↦
          L (q.1.1, p.1, p.2, q.1.2))) continuous_snd
    exact ((hD_cont.comp_continuousOn ((continuousOn_id.prodMk hS₀.2.1).prodMk
      (hx.continuousOn.prodMk (hx.continuousOn_derivWithin hu le_rfl)))).clm_apply
      (hy.continuousOn.prodMk (hy.continuousOn_derivWithin hu le_rfl))).add
      (((contDiff_herglotzDerivS (m := 0) (hL.of_le (by simp))).continuous.comp_continuousOn
        (continuousOn_jet4_Icc hab hx hS₀.2.1)).mul
        (hS'_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ ht ↦ ⟨⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩, ht⟩))
  refine ⟨δ, hδ_pos, S, hS0, hS_sol, hS_cd, hS_cont,
    (contDiffOn_primitive_Icc' hab hA_cont).congr (fun t ht ↦ hparam t ht),
    by simp [hparam a (left_mem_Icc.2 hab.le)], fun t ht ↦ ?_⟩
  exact (hasDerivWithinAt_primitive_Icc' hA_cont ht).congr
    (fun r hr ↦ hparam r hr) (hparam t ht)

end SmoothFirstVarHelpers

section ParamFirstVar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **First-order parameter derivative of the Herglotz action.** -/
theorem hasDerivAt_herglotzAction_param {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 1 L)
    {x y : ℝ → E} {a b s₀ δ : ℝ} {S₀ : ℝ → ℝ} {S : ℝ → ℝ → ℝ} (hab : a < b) (hδ : 0 < δ)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b)) (hS0 : S 0 = S₀)
    (hS_sol : ∀ ε ∈ Ioo (-δ) δ, IsHerglotzActionSolOn L (fun t ↦ x t + ε • y t) a b s₀ (S ε))
    (hS_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun r ↦ S r t) ε)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun ε ↦ S ε t) (herglotzFirstVar L x S₀ y a t) 0 := by
  let x' := derivWithin x (Icc a b); let y' := derivWithin y (Icc a b)
  let f : ℝ → ℝ := fun τ ↦ deriv (fun ε ↦ S ε τ) 0
  have hf_cont : ContinuousOn f (Icc a b) := hS'_cont.comp
    (continuousOn_const.prodMk continuousOn_id) fun _ h ↦ ⟨⟨neg_lt_zero.2 hδ, hδ⟩, h⟩
  have hjet := continuousOn_jet4_Icc hab hx (hS0 ▸ (hS_sol 0 ⟨neg_lt_zero.2 hδ, hδ⟩).2.1)
  let A_t : ℝ → ℝ := fun τ ↦
    ⟪herglotzGradQ L (τ, x τ, x' τ, S₀ τ), y τ⟫_ℝ + ⟪herglotzGradV L (τ, x τ, x' τ, S₀ τ), y' τ⟫_ℝ
  let B_t : ℝ → ℝ := fun τ ↦ herglotzDerivS L (τ, x τ, x' τ, S₀ τ)
  have hA_cont : ContinuousOn A_t (Icc a b) :=
    (((contDiff_herglotzGradQ (m := 0) hL).continuous.comp_continuousOn hjet).inner
      hy.continuousOn).add
      (((contDiff_herglotzGradV (m := 0) hL).continuous.comp_continuousOn hjet).inner
        (hy.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl))
  have hB_cont : ContinuousOn B_t (Icc a b) :=
    (contDiff_herglotzDerivS (m := 0) hL).continuous.comp_continuousOn hjet
  have hf_int : ∀ τ ∈ Icc a b, f τ = ∫ s in a..τ, (A_t s + B_t s * f s) := fun τ hτ ↦
    (herglotzAction_param_deriv_eq_integral hL hab hδ hx hy hS0 hS_sol hS_diff
      hS'_cont ⟨neg_lt_zero.2 hδ, hδ⟩ hτ).deriv.trans (intervalIntegral.integral_congr fun s _ ↦ by
      simp only [zero_smul, add_zero, hS0]
      exact fderiv_L_triple_hilbert hL s (x s) (x' s) (S₀ s) (y s) (y' s) (f s))
  have hf_deriv : ∀ τ ∈ Icc a b, HasDerivWithinAt f (A_t τ + B_t τ * f τ) (Icc a b) τ := by
    intro τ hτ
    have hAB : ContinuousOn (fun s ↦ A_t s + B_t s * f s) (Icc a b) :=
      hA_cont.add (hB_cont.mul hf_cont)
    exact (hasDerivWithinAt_primitive_Icc' hAB hτ).congr (fun r hr ↦ hf_int r hr) (hf_int τ hτ)
  have hsol := eq_exp_integral_mul_add_integral_of_hasDerivWithinAt hab hA_cont hB_cont hf_cont
    hf_deriv t ht
  rw [hf_int a (left_mem_Icc.2 hab.le), intervalIntegral.integral_same, zero_add] at hsol
  have hd0 := herglotzAction_param_deriv_eq_integral hL hab hδ hx hy hS0 hS_sol hS_diff
    hS'_cont ⟨neg_lt_zero.2 hδ, hδ⟩ ht
  refine hd0.congr_deriv ?_
  rw [← hd0.deriv, show deriv (fun ε ↦ S ε t) 0 = f t from rfl, hsol]
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  have hBx : ∀ s ∈ Icc a t, B_t s =
      herglotzDerivS L (s, x s, derivWithin x (Icc a t) s, S₀ s) := fun s hs ↦ by
    rw [derivWithin_Icc_eq_of_subset hat le_rfl ht.2 (hx.differentiableOn one_ne_zero) hs]
  rw [herglotzFirstVar_def, integral_congr_Icc' hat.le hBx]
  congr 1; refine integral_congr_Icc' hat.le fun τ hτ ↦ ?_
  rw [derivWithin_Icc_eq_of_subset hat le_rfl ht.2 (hx.differentiableOn one_ne_zero) hτ,
    derivWithin_Icc_eq_of_subset hat le_rfl ht.2 (hy.differentiableOn one_ne_zero) hτ,
    integral_congr_Icc' hτ.1 fun s hs ↦ hBx s (Icc_subset_Icc_right hτ.2 hs)]

/-- Existence and first-variation formula for the canonical `C^(n+1)` Herglotz action family. -/
theorem exists_hasDerivAt_herglotzAction_param {n : ℕ∞} {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ (n + 1) L) {x y : ℝ → E} {a b s₀ : ℝ} {S₀ : ℝ → ℝ} (hab : a < b)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    (hS₀ : IsHerglotzActionSolOn L x a b s₀ S₀) :
    ∃ δ > 0, ∃ S : ℝ → ℝ → ℝ,
      S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, IsHerglotzActionSolOn L (fun t ↦ x t + ε • y t) a b s₀ (S ε)) ∧
      (∀ t ∈ Icc a b, ContDiff ℝ (n + 1) (fun ε ↦ S ε t)) ∧
      ∀ t ∈ Icc a b, HasDerivAt (fun ε ↦ S ε t) (herglotzFirstVar L x S₀ y a t) 0 := by
  obtain ⟨δ, hδ, S, hS0, hS_sol, hS_cd, hS_cont, _, _, _⟩ :=
    exists_contDiffAt_herglotzAction_family hL hab hx hy hS₀
  exact ⟨δ, hδ, S, hS0, hS_sol, hS_cd, fun t ht ↦
    hasDerivAt_herglotzAction_param (hL.of_le (by simp)) hab hδ hx hy hS0 hS_sol
      (fun ε _ t ht ↦ (hS_cd t ht).differentiable (by simp) ε)
      (by simpa [iteratedDeriv_one] using hS_cont 1 (by simp)) ht⟩

end ParamFirstVar

/-! ### 4. Herglotz Generalized Euler–Lagrange Equation -/

section HerglotzEulerLagrange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma herglotzFirstVar_eq_boundary_of_eulerLagrange {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ 1 L) {x : ℝ → E} {S₀ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hS₀ : ContinuousOn S₀ (Icc a b))
    (hgv : ContDiffOn ℝ 1
      (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc a b) t, S₀ t)) (Icc a b))
    (hEL : ∀ t ∈ Icc a b,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ))
        (Icc a b) t =
      herglotzGradQ L (t, x t, derivWithin x (Icc a b) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc a b) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc a b) t, S₀ t))
    {y : ℝ → E} (hy : ContDiffOn ℝ 1 y (Icc a b)) :
    herglotzFirstVar L x S₀ y a b =
      ⟪herglotzGradV L (b, x b, derivWithin x (Icc a b) b, S₀ b), y b⟫_ℝ -
        Real.exp (∫ s in a..b, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s)) *
          ⟪herglotzGradV L (a, x a, derivWithin x (Icc a b) a, S₀ a), y a⟫_ℝ := by
  let z := fun t ↦ (t, x t, derivWithin x (Icc a b) t, S₀ t)
  let B := fun t ↦ herglotzDerivS L (z t)
  have hB : ContinuousOn B (Icc a b) :=
    (contDiff_herglotzDerivS (m := 0) hL).continuous.comp_continuousOn
      (continuousOn_jet4_Icc hab hx hS₀)
  let P : ℝ → ℝ := fun t ↦ ∫ s in a..t, B s
  let W : ℝ → ℝ := fun t ↦ Real.exp (-(P t))
  have hW : ContDiffOn ℝ 1 W (Icc a b) := (contDiffOn_primitive_Icc' hab hB).neg.exp
  let F : ℝ → E := fun t ↦ W t • herglotzGradV L (z t)
  have hF : ContDiffOn ℝ 1 F (Icc a b) := hW.smul hgv
  have hF_deriv : ∀ t ∈ Icc a b,
      derivWithin F (Icc a b) t = W t • herglotzGradQ L (z t) := fun t ht ↦ by
    have hWd : HasDerivWithinAt W (-(B t * W t)) (Icc a b) t := by
      simpa [W, P, neg_mul] using hasDerivWithinAt_exp_mul_primitive hB (-1) ht
    have hprod := hWd.smul (hgv.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    change HasDerivWithinAt F _ (Icc a b) t at hprod
    rw [hprod.derivWithin (uniqueDiffOn_Icc hab t ht), hEL t ht, smul_add, smul_smul, neg_smul]
    module
  have hibp := integral_inner_derivWithin_eq_sub' hab hF hy
  have hcongr_F : (∫ t in a..b, ⟪derivWithin F (Icc a b) t, y t⟫_ℝ) =
      ∫ t in a..b, ⟪W t • herglotzGradQ L (z t), y t⟫_ℝ :=
    integral_congr_Icc' hab.le fun t ht ↦ by rw [hF_deriv t ht]
  rw [hcongr_F] at hibp
  have hsum : (∫ τ in a..b, (⟪herglotzGradQ L (z τ), y τ⟫_ℝ +
      ⟪herglotzGradV L (z τ), derivWithin y (Icc a b) τ⟫_ℝ) * W τ) =
      ⟪F b, y b⟫_ℝ - ⟪F a, y a⟫_ℝ := by
    have heq : (fun τ ↦ (⟪herglotzGradQ L (z τ), y τ⟫_ℝ +
        ⟪herglotzGradV L (z τ), derivWithin y (Icc a b) τ⟫_ℝ) * W τ) =
        fun τ ↦ ⟪W τ • herglotzGradQ L (z τ), y τ⟫_ℝ +
          ⟪F τ, derivWithin y (Icc a b) τ⟫_ℝ := by
      ext τ; simp only [F, real_inner_smul_left]; ring
    have hq_cont : ContinuousOn (fun τ ↦ ⟪W τ • herglotzGradQ L (z τ), y τ⟫_ℝ) (Icc a b) :=
      (hW.continuousOn.smul ((contDiff_herglotzGradQ (m := 0) hL).continuous.comp_continuousOn
        (continuousOn_jet4_Icc hab hx hS₀))).inner hy.continuousOn
    have hv_cont : ContinuousOn (fun τ ↦ ⟪F τ, derivWithin y (Icc a b) τ⟫_ℝ) (Icc a b) :=
      hF.continuousOn.inner (hy.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
    rw [heq, intervalIntegral.integral_add (hq_cont.intervalIntegrable_of_Icc hab.le)
      (hv_cont.intervalIntegrable_of_Icc hab.le), hibp]; ring
  rw [herglotzFirstVar_def]
  change Real.exp (P b) * (∫ τ in a..b, (⟪herglotzGradQ L (z τ), y τ⟫_ℝ +
    ⟪herglotzGradV L (z τ), derivWithin y (Icc a b) τ⟫_ℝ) * W τ) = _
  rw [hsum, show F b = W b • herglotzGradV L (z b) from rfl,
    show F a = W a • herglotzGradV L (z a) from rfl, real_inner_smul_left,
    real_inner_smul_left, show W a = 1 by simp [W, P], one_mul, mul_sub, ← mul_assoc,
    show Real.exp (P b) * W b = 1 by simp [W, ← Real.exp_add], one_mul]

/-- **Herglotz generalized Euler–Lagrange theorem (`C¹` Du Bois-Reymond form).** -/
theorem herglotz_firstVariation_eq_zero_iff_eulerLagrange {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ 1 L) {x : ℝ → E} {S₀ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hS₀ : ContinuousOn S₀ (Icc a b)) :
    (∀ y : ℝ → E, ContDiffOn ℝ 1 y (Icc a b) → y a = 0 → y b = 0 →
        herglotzFirstVar L x S₀ y a b = 0) ↔
      ContDiffOn ℝ 1
          (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc a b) t, S₀ t)) (Icc a b) ∧
        ∀ t ∈ Icc a b,
          derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ))
            (Icc a b) t =
          herglotzGradQ L (t, x t, derivWithin x (Icc a b) t, S₀ t) +
            herglotzDerivS L (t, x t, derivWithin x (Icc a b) t, S₀ t) •
              herglotzGradV L (t, x t, derivWithin x (Icc a b) t, S₀ t) := by
  constructor
  · intro hstat
    let z := fun t ↦ (t, x t, derivWithin x (Icc a b) t, S₀ t)
    let B := fun t ↦ herglotzDerivS L (z t)
    have hjet := continuousOn_jet4_Icc hab hx hS₀
    have hB : ContinuousOn B (Icc a b) :=
      (contDiff_herglotzDerivS (m := 0) hL).continuous.comp_continuousOn hjet
    let P : ℝ → ℝ := fun t ↦ ∫ s in a..t, B s
    let W : ℝ → ℝ := fun t ↦ Real.exp (-(P t))
    let W_inv : ℝ → ℝ := fun t ↦ Real.exp (P t)
    have hP : ContDiffOn ℝ 1 P (Icc a b) := contDiffOn_primitive_Icc' hab hB
    have hW : ContDiffOn ℝ 1 W (Icc a b) := hP.neg.exp
    have hW_inv : ContDiffOn ℝ 1 W_inv (Icc a b) := hP.exp
    let gq_c : ℝ → E := fun t ↦ W t • herglotzGradQ L (z t)
    let gv_c : ℝ → E := fun t ↦ W t • herglotzGradV L (z t)
    let Gq_w : ℝ × E × E → E := fun p ↦ gq_c (projIcc a b hab.le p.1)
    let Gv_w : ℝ × E × E → E := fun p ↦ gv_c (projIcc a b hab.le p.1)
    have hGq_w : Continuous Gq_w := (hW.continuousOn.smul ((contDiff_herglotzGradQ (m := 0)
      hL).continuous.comp_continuousOn hjet)).comp_continuous (continuous_subtypeVal.comp
      ((continuous_projIcc (h :=
          hab.le)).comp continuous_fst)) fun p ↦ (projIcc a b hab.le p.1).property
    have hGv_w : Continuous Gv_w := (hW.continuousOn.smul ((contDiff_herglotzGradV (m := 0)
      hL).continuous.comp_continuousOn hjet)).comp_continuous (continuous_subtypeVal.comp
      ((continuous_projIcc (h :=
          hab.le)).comp continuous_fst)) fun p ↦ (projIcc a b hab.le p.1).property
    have hstat_w : ∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
        firstVariation Gq_w Gv_w x η a b = 0 := fun η hη hηa hηb ↦ by
      have hcongr : firstVariation Gq_w Gv_w x η a b =
          Real.exp (-(P b)) * herglotzFirstVar L x S₀ η a b := by
        rw [firstVariation_def, herglotzFirstVar_def, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, one_mul]
        refine integral_congr_Icc' hab.le fun τ hτ ↦ ?_
        simp only [Gq_w, Gv_w, projIcc_of_mem hab.le hτ, gq_c, gv_c, real_inner_smul_left]; ring
      rw [hcongr, hstat η hη hηa hηb, mul_zero]
    obtain ⟨hmom, hEL_w⟩ := contDiffOn_momentum_and_eulerLagrange hab hGq_w hGv_w hx hstat_w
    have hgv_c1 : ContDiffOn ℝ 1 gv_c (Icc a b) :=
      hmom.congr fun t ht ↦ by simp [Gv_w, projIcc_of_mem hab.le ht]
    have heq_gv : EqOn (fun t ↦ herglotzGradV L (z t)) (fun t ↦ W_inv t • gv_c t) (Icc a b) :=
      fun t _ ↦ by simp [gv_c, W_inv, W, smul_smul, ← Real.exp_add]
    refine ⟨(hW_inv.smul hgv_c1).congr heq_gv, fun t ht ↦ ?_⟩
    have hW_inv_d : HasDerivWithinAt W_inv (B t * W_inv t) (Icc a b) t := by
      simpa [W_inv, P] using hasDerivWithinAt_exp_mul_primitive hB 1 ht
    have hgv'_eq : derivWithin gv_c (Icc a b) t = gq_c t := by
      have hev2 : EqOn (fun τ ↦ Gv_w (τ, x τ, derivWithin x (Icc a b) τ)) gv_c (Icc a b) :=
        fun τ hτ ↦ by simp [Gv_w, projIcc_of_mem hab.le hτ]
      rw [← Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall hev2) (hev2 ht)]
      simpa [Gq_w, projIcc_of_mem hab.le ht] using hEL_w t ht
    rw [Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall heq_gv) (heq_gv ht)]
    have hprod := hW_inv_d.smul (hgv_c1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    change HasDerivWithinAt (fun τ ↦ W_inv τ • gv_c τ) _ (Icc a b) t at hprod
    rw [hprod.derivWithin (uniqueDiffOn_Icc hab t ht), hgv'_eq]
    simp only [gv_c, gq_c, W_inv, W, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul, mul_assoc, mul_one, B, z]
  · rintro ⟨hgv, hEL⟩ y hy hya hyb
    rw [herglotzFirstVar_eq_boundary_of_eulerLagrange hL hab hx hS₀ hgv hEL hy, hya, hyb]; simp

/-- **Free-right-endpoint momentum identity along a Herglotz Euler–Lagrange curve.** -/
theorem herglotz_firstVar_eq_inner_momentum {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 1 L)
    {x : ℝ → E} {S₀ : ℝ → ℝ} {a b : ℝ} (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hS₀ : ContinuousOn S₀ (Icc a b))
    (hgv : ContDiffOn ℝ 1
      (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc a b) t, S₀ t)) (Icc a b))
    (hEL : ∀ t ∈ Icc a b,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ))
        (Icc a b) t =
      herglotzGradQ L (t, x t, derivWithin x (Icc a b) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc a b) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc a b) t, S₀ t))
    {y : ℝ → E} (hy : ContDiffOn ℝ 1 y (Icc a b)) (hya : y a = 0) {t : ℝ} (ht : t ∈ Icc a b) :
    herglotzFirstVar L x S₀ y a t =
      ⟪herglotzGradV L (t, x t, derivWithin x (Icc a b) t, S₀ t), y t⟫_ℝ := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp [hya]
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hxd := hx.differentiableOn one_ne_zero
  have hgv_sub : ContDiffOn ℝ 1
      (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc a t) τ, S₀ τ)) (Icc a t) :=
    (hgv.mono hsub).congr fun τ hτ ↦ by rw [derivWithin_Icc_eq_of_subset hat le_rfl ht.2 hxd hτ]
  have hEL_sub : ∀ τ ∈ Icc a t,
      derivWithin (fun s ↦ herglotzGradV L (s, x s, derivWithin x (Icc a t) s, S₀ s))
        (Icc a t) τ =
      herglotzGradQ L (τ, x τ, derivWithin x (Icc a t) τ, S₀ τ) +
        herglotzDerivS L (τ, x τ, derivWithin x (Icc a t) τ, S₀ τ) •
          herglotzGradV L (τ, x τ, derivWithin x (Icc a t) τ, S₀ τ) := fun τ hτ ↦ by
    have hev : EqOn (fun s ↦ herglotzGradV L (s, x s, derivWithin x (Icc a t) s, S₀ s))
        (fun s ↦ herglotzGradV L (s, x s, derivWithin x (Icc a b) s, S₀ s)) (Icc a t) :=
      fun s hs ↦ congrArg (fun v ↦ herglotzGradV L (s, x s, v, S₀ s))
        (derivWithin_Icc_eq_of_subset hat le_rfl ht.2 hxd hs)
    rw [Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall hev) (hev hτ),
      ((hgv.differentiableOn one_ne_zero τ (hsub hτ)).hasDerivWithinAt.mono hsub).derivWithin
        (uniqueDiffOn_Icc hat τ hτ), hEL τ (hsub hτ),
      derivWithin_Icc_eq_of_subset hat le_rfl ht.2 hxd hτ]
  have hbd := herglotzFirstVar_eq_boundary_of_eulerLagrange hL hat (hx.mono hsub) (hS₀.mono hsub)
    hgv_sub hEL_sub (hy.mono hsub)
  rw [hbd, hya, inner_zero_right, mul_zero, sub_zero,
    derivWithin_Icc_eq_of_subset hat le_rfl ht.2 hxd (right_mem_Icc.2 hat.le)]

end HerglotzEulerLagrange

/-! ### 5. Active Hilbert-Space Damped vs Conservative Free-Particle Witness -/

section FirstVarWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Nontrivial E]

/-- **Active Hilbert-space Herglotz Euler–Lagrange witness.** On any nontrivial real Hilbert space
`E`, for the smooth contact Lagrangian `L(t, q, v, S) = (1 / 2) * ‖v‖ ^ 2 - S` on `[0, 1]`, there
exist `v₀ ≠ 0`, the damped trajectory `x(t) = (1 - exp (-t)) • v₀`, its Herglotz action
`S₀(t) = (1 / 2) * ‖v₀‖ ^ 2 * (exp (-t) - exp (-2 * t))`, and the conservative free-particle
extremal `w(t) = t • v₀` such that `(x, S₀)` solves `IsHerglotzActionSolOn` with `S₀ 1 > 0` and
satisfies fixed-endpoint Herglotz stationarity and the Herglotz Euler–Lagrange equation, whereas `w`
solves the undamped Euler–Lagrange equation yet has strictly nonzero Herglotz first variation. -/
theorem exists_damped_free_particle_herglotz_firstVar_witness :
    ∃ (L : ℝ × E × E × ℝ → ℝ) (v₀ : E) (x w : ℝ → E) (S₀ : ℝ → ℝ),
      v₀ ≠ 0 ∧ ContDiff ℝ ∞ L ∧
      ContDiffOn ℝ 1 x (Icc 0 1) ∧ ContDiffOn ℝ 1 w (Icc 0 1) ∧
      x 0 = 0 ∧ w 0 = 0 ∧ 0 < S₀ 1 ∧
      IsHerglotzActionSolOn L x 0 1 0 S₀ ∧
      (∀ y : ℝ → E, ContDiffOn ℝ 1 y (Icc 0 1) → y 0 = 0 → y 1 = 0 →
        herglotzFirstVar L x S₀ y 0 1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 1) τ, S₀ τ))
          (Icc 0 1) t =
        herglotzGradQ L (t, x t, derivWithin x (Icc 0 1) t, S₀ t) +
          herglotzDerivS L (t, x t, derivWithin x (Icc 0 1) t, S₀ t) •
            herglotzGradV L (t, x t, derivWithin x (Icc 0 1) t, S₀ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        derivWithin (fun τ ↦ herglotzGradV L (τ, w τ, derivWithin w (Icc 0 1) τ, 0))
          (Icc 0 1) t = 0) ∧
      ¬ (∀ y : ℝ → E, ContDiffOn ℝ 1 y (Icc 0 1) → y 0 = 0 → y 1 = 0 →
        herglotzFirstVar L w 0 y 0 1 = 0) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let L : ℝ × E × E × ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2.2.1‖ ^ 2 - z.2.2.2
  let x : ℝ → E := fun t ↦ (1 - Real.exp (-t)) • v₀
  let w : ℝ → E := fun t ↦ t • v₀
  let S₀ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖v₀‖ ^ 2 * (Real.exp (-t) - Real.exp (-(2 * t)))
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd.snd.fst)).sub contDiff_snd.snd.snd
  have hx : ContDiffOn ℝ 1 x (Icc 0 1) :=
    (contDiffOn_const.sub contDiffOn_id.neg.exp).smul contDiffOn_const
  have hw : ContDiffOn ℝ 1 w (Icc 0 1) := contDiffOn_id.smul contDiffOn_const
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hx' : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin x (Icc 0 1) t = Real.exp (-t) • v₀ := fun t ht ↦
    ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t).fun_neg.exp).congr_deriv
      (by ring)).hasDerivWithinAt.smul_const v₀).derivWithin (hu t ht)
  have hw' : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin w (Icc 0 1) t = v₀ := fun t ht ↦ by
    simpa using ((hasDerivWithinAt_id t (Icc 0 1)).smul_const v₀).derivWithin (hu t ht)
  have hGq : ∀ z : ℝ × E × E × ℝ, herglotzGradQ L z = 0 := fun z ↦ by
    simp [herglotzGradQ_def, L]
  have hGv : ∀ z : ℝ × E × E × ℝ, herglotzGradV L z = z.2.2.1 := fun z ↦ by
    have hd : HasGradientAt (fun v : E ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 - z.2.2.2) z.2.2.1 z.2.2.1 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((((hasStrictFDerivAt_norm_sq z.2.2.1).hasFDerivAt.const_mul (1 / 2 : ℝ)).sub
        (hasFDerivAt_const z.2.2.2 z.2.2.1)).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ by
          simp only [sub_apply, smul_apply, zero_apply, InnerProductSpace.toDual_apply_apply,
            innerSL_apply_apply, smul_eq_mul]; ring))
    exact hd.gradient
  have hB : ∀ z : ℝ × E × E × ℝ, herglotzDerivS L z = -1 := fun z ↦
    (((hasDerivAt_const z.2.2.2 ((1 / 2 : ℝ) * ‖z.2.2.1‖ ^ 2)).sub
      (hasDerivAt_id' z.2.2.2)).congr_deriv (by ring)).deriv
  have hv_pos : 0 < ‖v₀‖ ^ 2 := pow_pos (norm_pos_iff.2 hv₀) 2
  have hS1_pos : 0 < S₀ 1 := by
    have hexp : Real.exp (-(2 * (1 : ℝ))) < Real.exp (-(1 : ℝ)) :=
      Real.exp_lt_exp.2 (by norm_num)
    exact mul_pos (by positivity) (sub_pos.2 hexp)
  have hS₀_sol : IsHerglotzActionSolOn L x 0 1 0 S₀ := by
    refine ⟨by simp [S₀], ((contDiff_const.mul (contDiff_id.neg.exp.sub
      (contDiff_const.mul contDiff_id).neg.exp) : ContDiff ℝ 1 S₀)).continuous.continuousOn,
      fun t ht ↦ ?_⟩
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).fun_neg.exp
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * s))) (-2 * Real.exp (-(2 * t))) t :=
      ((((hasDerivAt_id' t).const_mul (2 : ℝ)).fun_neg).exp).congr_deriv (by ring)
    refine (((hd1.sub hd2).const_mul ((1 / 2 : ℝ) * ‖v₀‖ ^ 2)).hasDerivWithinAt).congr_deriv ?_
    rw [hx' t ht]
    simp only [L, S₀, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsq : Real.exp (-t) ^ 2 = Real.exp (-(2 * t)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, hsq]; ring
  have hgv_x : ContDiffOn ℝ 1
      (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc 0 1) t, S₀ t)) (Icc 0 1) :=
    ((contDiffOn_id.neg.exp).smul (contDiffOn_const (c := v₀))).congr
      fun t ht ↦ by simp [hGv, hx' t ht]
  have hEL_x : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 1) τ, S₀ τ))
        (Icc 0 1) t =
      herglotzGradQ L (t, x t, derivWithin x (Icc 0 1) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc 0 1) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc 0 1) t, S₀ t) := fun t ht ↦ by
    have hev : EqOn (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 1) τ, S₀ τ))
        (fun τ ↦ Real.exp (-τ) • v₀) (Icc 0 1) := fun τ hτ ↦ by simp [hGv, hx' τ hτ]
    rw [Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall hev) (hev ht),
      ((((by simpa using (hasDerivAt_id' t).fun_neg.exp :
        HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t).hasDerivWithinAt).smul_const
        v₀).derivWithin (hu t ht))]
    simp [hGq, hB, hGv, hx' t ht, neg_smul]
  have hstat_x := (herglotz_firstVariation_eq_zero_iff_eulerLagrange
    (hL.of_le (by simp)) zero_lt_one hx hS₀_sol.2.1).2 ⟨hgv_x, hEL_x⟩
  have hEL_w_undamped : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun τ ↦ herglotzGradV L (τ, w τ, derivWithin w (Icc 0 1) τ, 0))
        (Icc 0 1) t = 0 := fun t ht ↦ by
    have hev : EqOn (fun τ ↦ herglotzGradV L (τ, w τ, derivWithin w (Icc 0 1) τ, 0))
        (fun _ ↦ v₀) (Icc 0 1) := fun τ hτ ↦ by simp [hGv, hw' τ hτ]
    rw [Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall hev) (hev ht)]
    simp
  refine ⟨L, v₀, x, w, S₀, hv₀, hL, hx, hw, by simp [x], by simp [w], hS1_pos, hS₀_sol,
    hstat_x, hEL_x, hEL_w_undamped, fun hstat_w ↦ ?_⟩
  have hEL_w := ((herglotz_firstVariation_eq_zero_iff_eulerLagrange (S₀ := 0)
    (hL.of_le (by simp)) zero_lt_one hw continuousOn_const).1 hstat_w).2 0
    (left_mem_Icc.2 zero_le_one)
  simp only [Pi.zero_apply] at hEL_w
  rw [hEL_w_undamped 0 (left_mem_Icc.2 zero_le_one)] at hEL_w
  simp only [hGq, hB, hGv, hw' 0 (left_mem_Icc.2 zero_le_one), zero_add, neg_smul, one_smul,
    zero_eq_neg] at hEL_w
  exact hv₀ hEL_w

end FirstVarWitness

end Variational
