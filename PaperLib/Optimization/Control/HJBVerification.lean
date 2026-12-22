/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Continuous-Time Hamilton–Jacobi–Bellman Verification, Envelope Duality, and Penalizers

Reusable continuous-time finite-horizon Hamilton–Jacobi–Bellman (HJB) verification theory,
Hamiltonian–Lagrangian envelope duality, HJB PDE residual penalizers, and distributional
initial-state optimal control over a real Hilbert space `H` and control type `U` with `Ω : Set U`.

## Main declarations

- **Sec. 1**: `hjbHamiltonian`, `IsHJBMaximizer`, `hjbHamiltonian_eq_of_isHJBMaximizer`,
  `neg_inner_sub_le_hjbHamiltonian`, `hjbHamiltonian_eq_neg_pontryaginHamiltonian`,
  `hasGradientAt_hjbHamiltonian_costate`, `lagrangian_eq_inner_gradCostate_sub_hjbHamiltonian`,
  `lagrangian_eq_inner_gradCostate_sub_hjbHamiltonian_of_danskin`.
- **Sec. 2**: `hjbResidual`, `IsClassicalHJBSolution`, `IsClassicalHJBSolution.of_contDiffOn`,
  `hasDerivAt_comp_spaceTime`, `hjb_verification_le_bolzaCost`, `hjb_verification_eq_bolzaCost`,
  `hjb_verification_isOptimal`, `hjb_valueFunction_eq`, `hjb_subtrajectory_cost_eq`,
  `hjb_shock_reinit_optimal`.
- **Sec. 3**: `hjbTimePenalty`, `hjbFinalPenalty`, `hjbGradPenalty`, `hjbPenalizedCost`,
  `hjbTimePenalty_nonneg`, `hjbFinalPenalty_nonneg`, `hjbGradPenalty_nonneg`,
  `bolzaCost_le_hjbPenalizedCost`, `hjbTimePenalty_eq_zero_of_isClassicalHJBSolution`,
  `hjbFinalPenalty_eq_zero_of_isClassicalHJBSolution`,
  `hjbGradPenalty_eq_zero_of_isClassicalHJBSolution`,
  `hjbPenalizedCost_eq_bolzaCost_of_isClassicalHJBSolution`,
  `hjb_penalized_verification_isOptimal`, `hjbPenalizedCost_eq_ode_form`.
- **Sec. 4**: `expectedBolzaCost`, `expectedBolzaCost_le_of_ae_le`,
  `expectedBolzaCost_eq_iff_ae_eq_of_ae_le`.
- **Sec. 5**: `quadHJBValue`, `quadHJBState`, `quadHJBControl`,
  `quadHJB_hamiltonian_and_lagrangian_witness`, `isClassicalHJBSolution_quadHJBValue`,
  `quadHJB_optimal_and_strict_witness`, `quadHJB_zero_penalties_witness`,
  `quadHJB_zero_value_penalty_sharpness_witness`.

## References

* Derek Onken, Levon Nurbekyan, Xingjian Li, Samy Wu Fung, Stanley Osher, et al., *A Neural
  Network Approach Applied to Multi-Agent Optimal Control*, arXiv:2011.04757 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Dynamics

/-! ### 1. HJB Hamiltonian and Legendre–Danskin Envelope Duality -/

section HJBHamiltonian
variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **Hamilton–Jacobi–Bellman (HJB) Hamiltonian** in the Fleming–Soner sign convention:
`hjbHamiltonian f L Ω t x p = sSup ((fun u ↦ -inner ℝ p (f t x u) - L t x u) '' Ω)`. -/
noncomputable def hjbHamiltonian (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Ω : Set U)
    (t : ℝ) (x p : H) : ℝ := sSup ((fun u ↦ -inner ℝ p (f t x u) - L t x u) '' Ω)

lemma hjbHamiltonian_def (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Ω : Set U) :
    hjbHamiltonian f L Ω = fun t x p ↦ sSup ((fun u ↦ -inner ℝ p (f t x u) - L t x u) '' Ω) := rfl

@[simp, grind =] lemma hjbHamiltonian_apply (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Ω : Set U)
    (t : ℝ) (x p : H) :
    hjbHamiltonian f L Ω t x p = sSup ((fun u ↦ -inner ℝ p (f t x u) - L t x u) '' Ω) := rfl

/-- `u : U` is an **HJB Hamiltonian maximizer** at `(t, x, p)` over `Ω` if `u ∈ Ω` and `u`
maximizes `v ↦ -inner ℝ p (f t x v) - L t x v` on `Ω`. -/
def IsHJBMaximizer (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Ω : Set U)
    (t : ℝ) (x p : H) (u : U) : Prop :=
  u ∈ Ω ∧ IsMaxOn (fun v ↦ -inner ℝ p (f t x v) - L t x v) Ω u

lemma isHJBMaximizer_def (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Ω : Set U)
    (t : ℝ) (x p : H) (u : U) :
    IsHJBMaximizer f L Ω t x p u =
      (u ∈ Ω ∧ IsMaxOn (fun v ↦ -inner ℝ p (f t x v) - L t x v) Ω u) := rfl

@[simp, grind =] lemma isHJBMaximizer_iff {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {t : ℝ} {x p : H} {u : U} :
    IsHJBMaximizer f L Ω t x p u ↔
      u ∈ Ω ∧ IsMaxOn (fun v ↦ -inner ℝ p (f t x v) - L t x v) Ω u := Iff.rfl

/-- At an HJB maximizer `u`, the HJB Hamiltonian equals `-inner ℝ p (f t x u) - L t x u`. -/
theorem hjbHamiltonian_eq_of_isHJBMaximizer {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {t : ℝ} {x p : H} {u : U} (hmax : IsHJBMaximizer f L Ω t x p u) :
    hjbHamiltonian f L Ω t x p = -inner ℝ p (f t x u) - L t x u :=
  Optimization.sSup_image_eq_of_isMaxOn hmax.1 hmax.2

/-- Every admissible control `u ∈ Ω` satisfies `-inner ℝ p (f t x u) - L t x u ≤ hjbHamiltonian`
whenever an HJB maximizer `uStar` exists at `(t, x, p)`. -/
theorem neg_inner_sub_le_hjbHamiltonian {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {t : ℝ} {x p : H} {uStar u : U} (hmax : IsHJBMaximizer f L Ω t x p uStar) (hu : u ∈ Ω) :
    -inner ℝ p (f t x u) - L t x u ≤ hjbHamiltonian f L Ω t x p := by
  rw [hjbHamiltonian_eq_of_isHJBMaximizer hmax]; exact hmax.2 hu

/-- At an HJB maximizer `u`, `hjbHamiltonian` equals the negated `pontryaginHamiltonian`. -/
theorem hjbHamiltonian_eq_neg_pontryaginHamiltonian {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ}
    {Ω : Set U} {t : ℝ} {x p : H} {u : U} (hmax : IsHJBMaximizer f L Ω t x p u) :
    hjbHamiltonian f L Ω t x p = -pontryaginHamiltonian f L t x p u := by
  rw [hjbHamiltonian_eq_of_isHJBMaximizer hmax, pontryaginHamiltonian_apply]; ring

/-- **Danskin envelope gradient theorem in the costate `p`**: if `uStar : H → U` is continuous at
`p₀`, selects HJB maximizers on a neighborhood of `p₀`, and `u ↦ f t x u` is continuous at
`uStar p₀`, then `p ↦ hjbHamiltonian f L Ω t x p` has gradient `-f t x (uStar p₀)` at `p₀`. -/
theorem hasGradientAt_hjbHamiltonian_costate [CompleteSpace H] [TopologicalSpace U]
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U} {t : ℝ} {x p₀ : H} {uStar : H → U}
    (hu_cont : ContinuousAt uStar p₀)
    (hu_max : ∀ᶠ p in 𝓝 p₀, IsHJBMaximizer f L Ω t x p (uStar p))
    (hf_cont : ContinuousAt (fun u ↦ f t x u) (uStar p₀)) :
    HasGradientAt (fun p ↦ hjbHamiltonian f L Ω t x p) (-f t x (uStar p₀)) p₀ := by
  have hφ : ∀ q : H × U,
      HasGradientAt (fun p ↦ -inner ℝ p (f t x q.2) - L t x q.2) (-f t x q.2) q.1 := fun q ↦ by
    refine Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2 ?_
    have hfun : (fun p : H ↦ -inner ℝ p (f t x q.2)) = fun p ↦ innerSL ℝ (-f t x q.2) p := by
      funext p; simp [innerSL_apply_apply, real_inner_comm]
    have hlin : HasFDerivAt (fun p : H ↦ -inner ℝ p (f t x q.2)) (innerSL ℝ (-f t x q.2)) q.1 := by
      rw [hfun]; exact (innerSL ℝ (-f t x q.2)).hasFDerivAt
    simpa only [sub_zero] using hlin.sub_const (L t x q.2)
  have hgx_cont : ContinuousAt (fun q : H × U ↦ -f t x q.2) (p₀, uStar p₀) :=
    (ContinuousAt.comp (g := fun u ↦ f t x u) (f := Prod.snd) hf_cont
      continuous_snd.continuousAt).neg
  exact Optimization.hasGradientAt_sSup_of_isMaxOn
    (C := Ω) (φ := fun p u ↦ -inner ℝ p (f t x u) - L t x u) (gx := fun _ u ↦ -f t x u)
    (hu_max.mono fun _ h ↦ h) hu_cont (Eventually.of_forall hφ) hgx_cont

/-- **Lagrangian recovery identity**: if `u` is an HJB maximizer at `(t, x, p)` and the costate
gradient of `hjbHamiltonian f L Ω t x` at `p` equals `-f t x u`, then
`L t x u = inner ℝ p (gradient (fun q ↦ hjbHamiltonian f L Ω t x q) p) -
  hjbHamiltonian f L Ω t x p`. -/
theorem lagrangian_eq_inner_gradCostate_sub_hjbHamiltonian [CompleteSpace H]
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U} {t : ℝ} {x p : H} {u : U}
    (hmax : IsHJBMaximizer f L Ω t x p u)
    (hgrad : HasGradientAt (fun q ↦ hjbHamiltonian f L Ω t x q) (-f t x u) p) :
    L t x u =
      inner ℝ p (gradient (fun q ↦ hjbHamiltonian f L Ω t x q) p) -
        hjbHamiltonian f L Ω t x p := by
  rw [hgrad.gradient, hjbHamiltonian_eq_of_isHJBMaximizer hmax, inner_neg_right]; ring

/-- **Danskin–Lagrangian recovery corollary**: under the Danskin envelope hypotheses at `p₀`,
the running cost at `uStar p₀` is recovered from the HJB Hamiltonian and its costate gradient. -/
theorem lagrangian_eq_inner_gradCostate_sub_hjbHamiltonian_of_danskin
    [CompleteSpace H] [TopologicalSpace U]
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U} {t : ℝ} {x p₀ : H} {uStar : H → U}
    (hu_cont : ContinuousAt uStar p₀)
    (hu_max : ∀ᶠ p in 𝓝 p₀, IsHJBMaximizer f L Ω t x p (uStar p))
    (hf_cont : ContinuousAt (fun u ↦ f t x u) (uStar p₀)) :
    L t x (uStar p₀) =
      inner ℝ p₀ (gradient (fun q ↦ hjbHamiltonian f L Ω t x q) p₀) -
        hjbHamiltonian f L Ω t x p₀ :=
  lagrangian_eq_inner_gradCostate_sub_hjbHamiltonian hu_max.self_of_nhds
    (hasGradientAt_hjbHamiltonian_costate hu_cont hu_max hf_cont)

end HJBHamiltonian

/-! ### 2. Classical `C¹` HJB Verification, Feedback Synthesis, and Dynamic Programming -/

section ClassicalHJB
variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The **pointwise Hamilton–Jacobi–Bellman PDE residual**
`hjbResidual Hfun Φ s x = -deriv (fun τ ↦ Φ τ x) s + Hfun s x (gradient (Φ s) x)`. -/
noncomputable def hjbResidual (Hfun : ℝ → H → H → ℝ) (Φ : ℝ → H → ℝ) (s : ℝ) (x : H) : ℝ :=
  -deriv (fun τ ↦ Φ τ x) s + Hfun s x (gradient (Φ s) x)

lemma hjbResidual_def (Hfun : ℝ → H → H → ℝ) (Φ : ℝ → H → ℝ) :
    hjbResidual Hfun Φ = fun s x ↦ -deriv (fun τ ↦ Φ τ x) s + Hfun s x (gradient (Φ s) x) := rfl

@[simp, grind =] lemma hjbResidual_apply (Hfun : ℝ → H → H → ℝ) (Φ : ℝ → H → ℝ) (s : ℝ) (x : H) :
    hjbResidual Hfun Φ s x = -deriv (fun τ ↦ Φ τ x) s + Hfun s x (gradient (Φ s) x) := rfl

/-- `Φ : ℝ → H → ℝ` is a **classical `C¹` HJB solution** on `[t₀, T]` with Hamiltonian `Hfun` and
terminal condition `G` if `Φ`, `∂ₜ Φ`, and `∇ₓ Φ` are continuous on `[t₀, T] × H`, `Φ` is jointly
Fréchet differentiable on `(t₀, T) × H`, `hjbResidual Hfun Φ s x = 0` on `(t₀, T) × H`, and
`Φ T x = G x` for all `x : H`. -/
def IsClassicalHJBSolution (Hfun : ℝ → H → H → ℝ) (G : H → ℝ) (t₀ T : ℝ)
    (Φ : ℝ → H → ℝ) : Prop :=
  ContinuousOn (Function.uncurry Φ) (Icc t₀ T ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × H ↦ deriv (fun τ ↦ Φ τ p.2) p.1) (Icc t₀ T ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × H ↦ gradient (Φ p.1) p.2) (Icc t₀ T ×ˢ Set.univ) ∧
    (∀ s ∈ Ioo t₀ T, ∀ x : H, DifferentiableAt ℝ (Function.uncurry Φ) (s, x)) ∧
    (∀ s ∈ Ioo t₀ T, ∀ x : H, hjbResidual Hfun Φ s x = 0) ∧
    (∀ x : H, Φ T x = G x)

lemma isClassicalHJBSolution_def (Hfun : ℝ → H → H → ℝ) (G : H → ℝ) (t₀ T : ℝ)
    (Φ : ℝ → H → ℝ) :
    IsClassicalHJBSolution Hfun G t₀ T Φ =
      (ContinuousOn (Function.uncurry Φ) (Icc t₀ T ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × H ↦ deriv (fun τ ↦ Φ τ p.2) p.1) (Icc t₀ T ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × H ↦ gradient (Φ p.1) p.2) (Icc t₀ T ×ˢ Set.univ) ∧
        (∀ s ∈ Ioo t₀ T, ∀ x : H, DifferentiableAt ℝ (Function.uncurry Φ) (s, x)) ∧
        (∀ s ∈ Ioo t₀ T, ∀ x : H, hjbResidual Hfun Φ s x = 0) ∧
        (∀ x : H, Φ T x = G x)) := rfl

@[simp, grind =] lemma isClassicalHJBSolution_iff {Hfun : ℝ → H → H → ℝ} {G : H → ℝ} {t₀ T : ℝ}
    {Φ : ℝ → H → ℝ} :
    IsClassicalHJBSolution Hfun G t₀ T Φ ↔
      ContinuousOn (Function.uncurry Φ) (Icc t₀ T ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × H ↦ deriv (fun τ ↦ Φ τ p.2) p.1) (Icc t₀ T ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × H ↦ gradient (Φ p.1) p.2) (Icc t₀ T ×ˢ Set.univ) ∧
        (∀ s ∈ Ioo t₀ T, ∀ x : H, DifferentiableAt ℝ (Function.uncurry Φ) (s, x)) ∧
        (∀ s ∈ Ioo t₀ T, ∀ x : H, hjbResidual Hfun Φ s x = 0) ∧
        (∀ x : H, Φ T x = G x) := Iff.rfl

/-- Construct `IsClassicalHJBSolution` from a `C¹` function on an open product `I ×ˢ Set.univ`
containing `Icc t₀ T ×ˢ Set.univ` that satisfies the HJB PDE on `(t₀, T) × H` and matches `G` at
time `T`. -/
theorem IsClassicalHJBSolution.of_contDiffOn {Hfun : ℝ → H → H → ℝ} {G : H → ℝ}
    {I : Set ℝ} {t₀ T : ℝ} {Φ : ℝ → H → ℝ}
    (hI_open : IsOpen I) (hI_sub : Icc t₀ T ⊆ I)
    (hΦ_c1 : ContDiffOn ℝ 1 (Function.uncurry Φ) (I ×ˢ Set.univ))
    (hpde : ∀ s ∈ Ioo t₀ T, ∀ x : H, hjbResidual Hfun Φ s x = 0)
    (hterm : ∀ x : H, Φ T x = G x) :
    IsClassicalHJBSolution Hfun G t₀ T Φ := by
  have hopen : IsOpen (I ×ˢ (Set.univ : Set H)) := hI_open.prod isOpen_univ
  have hsub : Icc t₀ T ×ˢ (Set.univ : Set H) ⊆ I ×ˢ Set.univ := Set.prod_mono hI_sub Subset.rfl
  have hdiff_on : ∀ p ∈ I ×ˢ (Set.univ : Set H), DifferentiableAt ℝ (Function.uncurry Φ) p :=
    fun p hp ↦ (hΦ_c1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
  have hfderiv_cont : ContinuousOn (fderiv ℝ (Function.uncurry Φ)) (I ×ˢ Set.univ) :=
    hΦ_c1.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hderiv_eq : EqOn (fun p : ℝ × H ↦ deriv (fun τ ↦ Φ τ p.2) p.1)
      (fun p : ℝ × H ↦ fderiv ℝ (Function.uncurry Φ) p ((1 : ℝ), (0 : H))) (I ×ˢ Set.univ) := by
    intro p hp
    have hline : HasDerivAt (fun τ : ℝ ↦ (τ, p.2)) ((1 : ℝ), (0 : H)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    simpa [Function.comp_def] using ((hdiff_on p hp).hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
  have hgrad_eq : EqOn (fun p : ℝ × H ↦ gradient (Φ p.1) p.2)
      (fun p : ℝ × H ↦ (InnerProductSpace.toDual ℝ H).symm
        ((fderiv ℝ (Function.uncurry Φ) p).comp (ContinuousLinearMap.inr ℝ ℝ H)))
      (I ×ˢ Set.univ) := by
    intro p hp
    have hline : HasFDerivAt (fun x : H ↦ (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ H) p.2 := by
      have h1 : HasFDerivAt (fun _ : H ↦ p.1) (0 : H →L[ℝ] ℝ) p.2 := hasFDerivAt_const p.1 p.2
      have h2 : HasFDerivAt (fun x : H ↦ x) (ContinuousLinearMap.id ℝ H) p.2 := hasFDerivAt_id p.2
      convert h1.prodMk h2 using 1
      ext x <;> simp
    have hf : fderiv ℝ (Φ p.1) p.2 =
        (fderiv ℝ (Function.uncurry Φ) p).comp (ContinuousLinearMap.inr ℝ ℝ H) := by
      simpa [Function.comp_def] using ((hdiff_on p hp).hasFDerivAt.comp p.2 hline).fderiv
    simp [gradient, hf]
  have hcont_deriv : ContinuousOn (fun p : ℝ × H ↦ deriv (fun τ ↦ Φ τ p.2) p.1)
      (I ×ˢ Set.univ) := by
    refine ContinuousOn.congr ?_ hderiv_eq
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : H))).continuous.comp_continuousOn
      hfderiv_cont
  have hcont_grad : ContinuousOn (fun p : ℝ × H ↦ gradient (Φ p.1) p.2) (I ×ˢ Set.univ) := by
    refine ContinuousOn.congr ?_ hgrad_eq
    exact ((InnerProductSpace.toDual ℝ H).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ H (ℝ × H) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ H)).continuous).comp_continuousOn hfderiv_cont
  exact ⟨hΦ_c1.continuousOn.mono hsub, hcont_deriv.mono hsub, hcont_grad.mono hsub,
    fun s hs x ↦ hdiff_on (s, x) ⟨hI_sub (Ioo_subset_Icc_self hs), mem_univ x⟩, hpde, hterm⟩

/-- Restriction of a classical HJB solution on `[t₀, T]` to `[t₁, T]` when `t₀ ≤ t₁`. -/
theorem IsClassicalHJBSolution.mono_left {Hfun : ℝ → H → H → ℝ} {G : H → ℝ} {t₀ t₁ T : ℝ}
    {Φ : ℝ → H → ℝ} (hΦ : IsClassicalHJBSolution Hfun G t₀ T Φ) (ht : t₀ ≤ t₁) :
    IsClassicalHJBSolution Hfun G t₁ T Φ := by
  obtain ⟨hcont, hderiv, hgrad, hdiff, hpde, hterm⟩ := hΦ
  have hsub : Icc t₁ T ×ˢ (Set.univ : Set H) ⊆ Icc t₀ T ×ˢ Set.univ :=
    Set.prod_mono (Icc_subset_Icc_left ht) Subset.rfl
  exact ⟨hcont.mono hsub, hderiv.mono hsub, hgrad.mono hsub,
    fun s hs x ↦ hdiff s ⟨ht.trans_lt hs.1, hs.2⟩ x,
    fun s hs x ↦ hpde s ⟨ht.trans_lt hs.1, hs.2⟩ x, hterm⟩

/-- **Space-time chain rule**: if `Function.uncurry Φ` is Fréchet differentiable at `(s, z s)` and
`HasDerivAt z v s`, then `τ ↦ Φ τ (z τ)` has derivative
`deriv (fun τ ↦ Φ τ (z s)) s + inner ℝ (gradient (Φ s) (z s)) v` at `s`. -/
theorem hasDerivAt_comp_spaceTime {Φ : ℝ → H → ℝ} {z : ℝ → H} {v : H} {s : ℝ}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (s, z s)) (hz : HasDerivAt z v s) :
    HasDerivAt (fun τ ↦ Φ τ (z τ))
      (deriv (fun τ ↦ Φ τ (z s)) s + inner ℝ (gradient (Φ s) (z s)) v) s := by
  have hpair : HasDerivAt (fun τ ↦ (τ, z τ)) ((1 : ℝ), v) s := (hasDerivAt_id s).prodMk hz
  have hcomp : HasDerivAt (fun τ ↦ Φ τ (z τ))
      (fderiv ℝ (Function.uncurry Φ) (s, z s) ((1 : ℝ), v)) s := by
    simpa [Function.comp_def] using hΦ.hasFDerivAt.comp_hasDerivAt s hpair
  have htime : fderiv ℝ (Function.uncurry Φ) (s, z s) ((1 : ℝ), (0 : H)) =
      deriv (fun τ ↦ Φ τ (z s)) s := by
    have hline : HasDerivAt (fun τ ↦ (τ, z s)) ((1 : ℝ), (0 : H)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (z s))
    simpa [Function.comp_def] using (hΦ.hasFDerivAt.comp_hasDerivAt s hline).deriv.symm
  have hspace : fderiv ℝ (Function.uncurry Φ) (s, z s) ((0 : ℝ), v) =
      inner ℝ (gradient (Φ s) (z s)) v := by
    have hline : HasFDerivAt (fun x : H ↦ (s, x)) (ContinuousLinearMap.inr ℝ ℝ H) (z s) := by
      have h1 : HasFDerivAt (fun _ : H ↦ s) (0 : H →L[ℝ] ℝ) (z s) := hasFDerivAt_const s (z s)
      have h2 : HasFDerivAt (fun x : H ↦ x) (ContinuousLinearMap.id ℝ H) (z s) :=
        hasFDerivAt_id (z s)
      convert h1.prodMk h2 using 1
      ext x <;> simp
    have hfx : fderiv ℝ (Φ s) (z s) =
        (fderiv ℝ (Function.uncurry Φ) (s, z s)).comp (ContinuousLinearMap.inr ℝ ℝ H) := by
      simpa [Function.comp_def] using (hΦ.hasFDerivAt.comp (z s) hline).fderiv
    rw [gradient, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := H),
      LinearIsometryEquiv.apply_symm_apply, hfx]
    rfl
  have hsplit : ((1 : ℝ), v) = ((1 : ℝ), (0 : H)) + ((0 : ℝ), v) := by ext <;> simp
  have heq : fderiv ℝ (Function.uncurry Φ) (s, z s) ((1 : ℝ), v) =
      deriv (fun τ ↦ Φ τ (z s)) s + inner ℝ (gradient (Φ s) (z s)) v := by
    rw [hsplit, map_add, htime, hspace]
  rwa [heq] at hcomp

private lemma intervalIntegrable_spaceTime_deriv
    {Hfun : ℝ → H → H → ℝ} {G : H → ℝ} {t₀ T : ℝ} {Φ : ℝ → H → ℝ}
    (ht : t₀ ≤ T) (hΦ : IsClassicalHJBSolution Hfun G t₀ T Φ)
    {z v : ℝ → H} (hz : ContinuousOn z (Icc t₀ T))
    (hv : IntervalIntegrable v volume t₀ T) :
    IntervalIntegrable
      (fun s ↦ deriv (fun τ ↦ Φ τ (z s)) s + inner ℝ (gradient (Φ s) (z s)) (v s))
      volume t₀ T := by
  obtain ⟨-, hderiv_cont, hgrad_cont, -, -, -⟩ := hΦ
  have hpair_cont : ContinuousOn (fun s ↦ (s, z s)) (Icc t₀ T) := continuousOn_id.prodMk hz
  have hmaps : MapsTo (fun s ↦ (s, z s)) (Icc t₀ T) (Icc t₀ T ×ˢ Set.univ) :=
    fun s hs ↦ ⟨hs, mem_univ _⟩
  have hdt_int : IntervalIntegrable (fun s ↦ deriv (fun τ ↦ Φ τ (z s)) s) volume t₀ T :=
    (hderiv_cont.comp hpair_cont hmaps).intervalIntegrable_of_Icc ht
  have h0 := intervalIntegral.intervalIntegrable_inner_add_of_continuousOn ht
    (x := fun _ ↦ (0 : H)) (p := fun s ↦ gradient (Φ s) (z s)) (v := v) (w := fun _ ↦ (0 : H))
    continuousOn_const (hgrad_cont.comp hpair_cont hmaps) hv intervalIntegrable_const
  exact hdt_int.add (by simpa only [inner_zero_right, add_zero] using h0)

private lemma integral_spaceTime_deriv_eq_sub
    {Hfun : ℝ → H → H → ℝ} {G : H → ℝ} {t₀ T : ℝ} {Φ : ℝ → H → ℝ}
    (ht : t₀ ≤ T) (hΦ : IsClassicalHJBSolution Hfun G t₀ T Φ)
    {z v : ℝ → H} {F : Finset ℝ}
    (hz : ContinuousOn z (Icc t₀ T))
    (hv : IntervalIntegrable v volume t₀ T)
    (hdz : ∀ s ∈ Ioo t₀ T \ (F : Set ℝ), HasDerivAt z (v s) s) :
    ∫ s in t₀..T, (deriv (fun τ ↦ Φ τ (z s)) s + inner ℝ (gradient (Φ s) (z s)) (v s)) =
      Φ T (z T) - Φ t₀ (z t₀) := by
  have hcomp_cont : ContinuousOn (fun s ↦ Φ s (z s)) (uIcc t₀ T) := by
    rw [uIcc_of_le ht]
    exact hΦ.1.comp (continuousOn_id.prodMk hz) fun s hs ↦ ⟨hs, mem_univ _⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F) hcomp_cont ?_
    (intervalIntegrable_spaceTime_deriv ht hΦ hz hv)
  rw [min_eq_left ht, max_eq_right ht]
  exact fun s hs ↦ hasDerivAt_comp_spaceTime (hΦ.2.2.2.1 s hs.1 (z s)) (hdz s hs)

/-- **Classical HJB Verification Lower Bound**: if `Φ` is a classical `C¹` HJB solution on
`[t₀, T]` (`t₀ ≤ T`) for `hjbHamiltonian f L Ω` and terminal cost `G`, and `(z, u)` is a piecewise
admissible process starting at `x₀` along which the Hamiltonian supremum is bounded above on
`(t₀, T)`, then `Φ t₀ x₀ ≤ bolzaCost L G t₀ T z u`. -/
theorem hjb_verification_le_bolzaCost {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {G : H → ℝ}
    {Ω : Set U} {t₀ T : ℝ} (ht : t₀ ≤ T) {x₀ : H} {Φ : ℝ → H → ℝ}
    (hΦ : IsClassicalHJBSolution (hjbHamiltonian f L Ω) G t₀ T Φ)
    {z : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω t₀ T x₀ z u)
    (hbdd : ∀ s ∈ Ioo t₀ T,
      BddAbove ((fun v ↦ -inner ℝ (gradient (Φ s) (z s)) (f s (z s) v) - L s (z s) v) '' Ω)) :
    Φ t₀ x₀ ≤ bolzaCost L G t₀ T z u := by
  obtain ⟨hz₀, hz_cont, hu_mem, hf_int, hL_int, F, hdz⟩ := hadm
  have hftc := integral_spaceTime_deriv_eq_sub ht hΦ hz_cont hf_int hdz
  have hdt_int := intervalIntegrable_spaceTime_deriv ht hΦ hz_cont hf_int
  have hmono :
      ∫ s in t₀..T, -(deriv (fun τ ↦ Φ τ (z s)) s +
          inner ℝ (gradient (Φ s) (z s)) (f s (z s) (u s))) ≤
        ∫ s in t₀..T, L s (z s) (u s) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo ht hdt_int.neg hL_int fun s hs ↦ ?_
    have hpde := hΦ.2.2.2.2.1 s hs (z s)
    simp only [hjbResidual_apply] at hpde
    have hle : -inner ℝ (gradient (Φ s) (z s)) (f s (z s) (u s)) - L s (z s) (u s) ≤
        hjbHamiltonian f L Ω s (z s) (gradient (Φ s) (z s)) :=
      le_csSup (hbdd s hs) ⟨u s, hu_mem s (Ioo_subset_Icc_self hs), rfl⟩
    linarith
  rw [intervalIntegral.integral_neg, hftc, hz₀, hΦ.2.2.2.2.2 (z T)] at hmono
  simp only [bolzaCost_apply]; linarith

/-- **Classical HJB Verification Exactness**: if `Φ` is a classical `C¹` HJB solution on `[t₀, T]`
(`t₀ ≤ T`) and `(zStar, uStar)` is a piecewise admissible process whose control maximizes the HJB
Hamiltonian along `(s, zStar s, ∇Φ(s, zStar s))` off a finite set `F_m` in `(t₀, T)`, then
`bolzaCost L G t₀ T zStar uStar = Φ t₀ x₀`. -/
theorem hjb_verification_eq_bolzaCost {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {G : H → ℝ}
    {Ω : Set U} {t₀ T : ℝ} (ht : t₀ ≤ T) {x₀ : H} {Φ : ℝ → H → ℝ}
    (hΦ : IsClassicalHJBSolution (hjbHamiltonian f L Ω) G t₀ T Φ)
    {zStar : ℝ → H} {uStar : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω t₀ T x₀ zStar uStar)
    {F_m : Finset ℝ}
    (hmax : ∀ s ∈ Ioo t₀ T \ (F_m : Set ℝ),
      IsHJBMaximizer f L Ω s (zStar s) (gradient (Φ s) (zStar s)) (uStar s)) :
    bolzaCost L G t₀ T zStar uStar = Φ t₀ x₀ := by
  classical
  obtain ⟨hz₀, hz_cont, -, hf_int, hL_int, F, hdz⟩ := hadm
  have hftc := integral_spaceTime_deriv_eq_sub ht hΦ hz_cont hf_int hdz
  have hcongr :
      ∫ s in t₀..T, L s (zStar s) (uStar s) =
        ∫ s in t₀..T, -(deriv (fun τ ↦ Φ τ (zStar s)) s +
          inner ℝ (gradient (Φ s) (zStar s)) (f s (zStar s) (uStar s))) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hnot : ∀ᵐ s ∂volume, s ∉ (insert T F_m : Finset ℝ) := by
      rw [ae_iff]
      simpa only [not_not, ← Finset.mem_coe, Set.ofPred_mem_eq] using
        (insert T F_m).finite_toSet.measure_zero volume
    filter_upwards [hnot] with s hs hs_uIoc
    rw [uIoc_of_le ht] at hs_uIoc
    have hs_Ioo : s ∈ Ioo t₀ T :=
      ⟨hs_uIoc.1, hs_uIoc.2.lt_of_ne fun heq ↦ hs (Finset.mem_insert.mpr (.inl heq))⟩
    have hs_notFm : s ∉ (F_m : Set ℝ) := fun hmem ↦ hs (Finset.mem_insert.mpr (.inr hmem))
    have hH := hjbHamiltonian_eq_of_isHJBMaximizer (hmax s ⟨hs_Ioo, hs_notFm⟩)
    have hpde := hΦ.2.2.2.2.1 s hs_Ioo (zStar s)
    simp only [hjbResidual_apply] at hpde; linarith
  rw [bolzaCost_apply, hcongr, intervalIntegral.integral_neg, hftc, hz₀, hΦ.2.2.2.2.2 (zStar T)]
  ring

/-- **Classical HJB Verification Global Optimality / Feedback Synthesis**: under the hypotheses of
`hjb_verification_eq_bolzaCost`, `(zStar, uStar)` achieves cost `Φ t₀ x₀` and globally minimizes
`bolzaCost L G t₀ T` over all piecewise admissible processes `(z, u)` from `x₀` along which the
Hamiltonian supremum is bounded above. -/
theorem hjb_verification_isOptimal {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {G : H → ℝ}
    {Ω : Set U} {t₀ T : ℝ} (ht : t₀ ≤ T) {x₀ : H} {Φ : ℝ → H → ℝ}
    (hΦ : IsClassicalHJBSolution (hjbHamiltonian f L Ω) G t₀ T Φ)
    {zStar : ℝ → H} {uStar : ℝ → U}
    (hadmStar : IsPiecewiseAdmissibleProcess f L Ω t₀ T x₀ zStar uStar)
    {F_m : Finset ℝ}
    (hmax : ∀ s ∈ Ioo t₀ T \ (F_m : Set ℝ),
      IsHJBMaximizer f L Ω s (zStar s) (gradient (Φ s) (zStar s)) (uStar s))
    {z : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω t₀ T x₀ z u)
    (hbdd : ∀ s ∈ Ioo t₀ T,
      BddAbove ((fun v ↦ -inner ℝ (gradient (Φ s) (z s)) (f s (z s) v) - L s (z s) v) '' Ω)) :
    bolzaCost L G t₀ T zStar uStar ≤ bolzaCost L G t₀ T z u := by
  rw [hjb_verification_eq_bolzaCost ht hΦ hadmStar hmax]
  exact hjb_verification_le_bolzaCost ht hΦ hadm hbdd

/-- **Exact value-function representation**: if a classical HJB solution `Φ` admits an optimal
maximizing feedback process `(zStar, uStar)` from `(t₀, x₀)` and the Hamiltonian supremum is
bounded above along every piecewise admissible process from `(t₀, x₀)`, then `Φ t₀ x₀` equals the
infimum of `bolzaCost L G t₀ T` over all piecewise admissible processes from `(t₀, x₀)`. -/
theorem hjb_valueFunction_eq {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {G : H → ℝ}
    {Ω : Set U} {t₀ T : ℝ} (ht : t₀ ≤ T) {x₀ : H} {Φ : ℝ → H → ℝ}
    (hΦ : IsClassicalHJBSolution (hjbHamiltonian f L Ω) G t₀ T Φ)
    {zStar : ℝ → H} {uStar : ℝ → U}
    (hadmStar : IsPiecewiseAdmissibleProcess f L Ω t₀ T x₀ zStar uStar)
    {F_m : Finset ℝ}
    (hmax : ∀ s ∈ Ioo t₀ T \ (F_m : Set ℝ),
      IsHJBMaximizer f L Ω s (zStar s) (gradient (Φ s) (zStar s)) (uStar s))
    (hbdd_all : ∀ z u, IsPiecewiseAdmissibleProcess f L Ω t₀ T x₀ z u →
      ∀ s ∈ Ioo t₀ T,
        BddAbove ((fun v ↦ -inner ℝ (gradient (Φ s) (z s)) (f s (z s) v) - L s (z s) v) '' Ω)) :
    Φ t₀ x₀ =
      sInf {c : ℝ | ∃ z u, IsPiecewiseAdmissibleProcess f L Ω t₀ T x₀ z u ∧
        c = bolzaCost L G t₀ T z u} := by
  have heq := hjb_verification_eq_bolzaCost ht hΦ hadmStar hmax
  refine (IsLeast.csInf_eq ?_).symm
  refine ⟨⟨zStar, uStar, hadmStar, heq.symm⟩, ?_⟩
  rintro c ⟨z, u, hadm, rfl⟩
  exact hjb_verification_le_bolzaCost ht hΦ hadm (hbdd_all z u hadm)

/-- **Dynamic programming sub-trajectory exactness**: for any intermediate time `t₁ ∈ [t₀, T]` and
state `zHat : H`, a maximizing feedback process `(zPost, uPost)` on `[t₁, T]` from `zHat` attains
exact cost `bolzaCost L G t₁ T zPost uPost = Φ t₁ zHat`. -/
theorem hjb_subtrajectory_cost_eq {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {G : H → ℝ}
    {Ω : Set U} {t₀ t₁ T : ℝ} (ht₁ : t₁ ∈ Icc t₀ T) {zHat : H} {Φ : ℝ → H → ℝ}
    (hΦ : IsClassicalHJBSolution (hjbHamiltonian f L Ω) G t₀ T Φ)
    {zPost : ℝ → H} {uPost : ℝ → U}
    (hadmPost : IsPiecewiseAdmissibleProcess f L Ω t₁ T zHat zPost uPost)
    {F_m : Finset ℝ}
    (hmaxPost : ∀ s ∈ Ioo t₁ T \ (F_m : Set ℝ),
      IsHJBMaximizer f L Ω s (zPost s) (gradient (Φ s) (zPost s)) (uPost s)) :
    bolzaCost L G t₁ T zPost uPost = Φ t₁ zHat :=
  hjb_verification_eq_bolzaCost ht₁.2 (hΦ.mono_left ht₁.1) hadmPost hmaxPost

/-- **Shock re-initialization global optimality**: for any intermediate time `t₁ ∈ [t₀, T]` and
arbitrary post-shock state `zHat : H` (for example `zStar t₁ + ξ`), a feedback process
`(zPost, uPost)` maximizing the HJB Hamiltonian on `(t₁, T)` off a finite set globally minimizes
`bolzaCost L G t₁ T` among all piecewise admissible processes starting at `(t₁, zHat)`. -/
theorem hjb_shock_reinit_optimal {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {G : H → ℝ}
    {Ω : Set U} {t₀ t₁ T : ℝ} (ht₁ : t₁ ∈ Icc t₀ T) {zHat : H} {Φ : ℝ → H → ℝ}
    (hΦ : IsClassicalHJBSolution (hjbHamiltonian f L Ω) G t₀ T Φ)
    {zPost : ℝ → H} {uPost : ℝ → U}
    (hadmPost : IsPiecewiseAdmissibleProcess f L Ω t₁ T zHat zPost uPost)
    {F_m : Finset ℝ}
    (hmaxPost : ∀ s ∈ Ioo t₁ T \ (F_m : Set ℝ),
      IsHJBMaximizer f L Ω s (zPost s) (gradient (Φ s) (zPost s)) (uPost s))
    {z : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω t₁ T zHat z u)
    (hbdd : ∀ s ∈ Ioo t₁ T,
      BddAbove ((fun v ↦ -inner ℝ (gradient (Φ s) (z s)) (f s (z s) v) - L s (z s) v) '' Ω)) :
    bolzaCost L G t₁ T zPost uPost ≤ bolzaCost L G t₁ T z u :=
  hjb_verification_isOptimal ht₁.2 (hΦ.mono_left ht₁.1) hadmPost hmaxPost hadm hbdd

end ClassicalHJB

/-! ### 3. HJB PDE Residual Penalizers and Penalized Verification -/

section HJBFinalPenalty
variable {X : Type*}

/-- The **terminal value-condition penalty** `|Φ T zT - G zT|`. -/
def hjbFinalPenalty (G : X → ℝ) (Φ : ℝ → X → ℝ) (T : ℝ) (zT : X) : ℝ := |Φ T zT - G zT|

lemma hjbFinalPenalty_def (G : X → ℝ) (Φ : ℝ → X → ℝ) :
    hjbFinalPenalty G Φ = fun T zT ↦ |Φ T zT - G zT| := rfl

@[simp, grind =] lemma hjbFinalPenalty_apply (G : X → ℝ) (Φ : ℝ → X → ℝ) (T : ℝ) (zT : X) :
    hjbFinalPenalty G Φ T zT = |Φ T zT - G zT| := rfl

/-- Nonnegativity of `hjbFinalPenalty`. -/
theorem hjbFinalPenalty_nonneg (G : X → ℝ) (Φ : ℝ → X → ℝ) (T : ℝ) (zT : X) :
    0 ≤ hjbFinalPenalty G Φ T zT := abs_nonneg _

end HJBFinalPenalty

section HJBPenalizers
variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The **accumulated HJB PDE residual penalty** along a trajectory `z` over `t₀..t`:
`∫ s in t₀..t, |deriv (fun τ ↦ Φ τ (z s)) s - Hfun s (z s) (gradient (Φ s) (z s))|`. -/
noncomputable def hjbTimePenalty (Hfun : ℝ → H → H → ℝ) (Φ : ℝ → H → ℝ)
    (z : ℝ → H) (t₀ t : ℝ) : ℝ :=
  ∫ s in t₀..t, |deriv (fun τ ↦ Φ τ (z s)) s - Hfun s (z s) (gradient (Φ s) (z s))|

lemma hjbTimePenalty_def (Hfun : ℝ → H → H → ℝ) (Φ : ℝ → H → ℝ) (z : ℝ → H) :
    hjbTimePenalty Hfun Φ z =
      fun t₀ t ↦ ∫ s in t₀..t,
        |deriv (fun τ ↦ Φ τ (z s)) s - Hfun s (z s) (gradient (Φ s) (z s))| := rfl

@[simp, grind =] lemma hjbTimePenalty_apply (Hfun : ℝ → H → H → ℝ) (Φ : ℝ → H → ℝ)
    (z : ℝ → H) (t₀ t : ℝ) :
    hjbTimePenalty Hfun Φ z t₀ t =
      ∫ s in t₀..t, |deriv (fun τ ↦ Φ τ (z s)) s - Hfun s (z s) (gradient (Φ s) (z s))| := rfl

/-- The **terminal gradient-matching penalty** `‖gradient (Φ T) zT - gradient G zT‖`. -/
noncomputable def hjbGradPenalty (G : H → ℝ) (Φ : ℝ → H → ℝ) (T : ℝ) (zT : H) : ℝ :=
  ‖gradient (Φ T) zT - gradient G zT‖

lemma hjbGradPenalty_def (G : H → ℝ) (Φ : ℝ → H → ℝ) :
    hjbGradPenalty G Φ = fun T zT ↦ ‖gradient (Φ T) zT - gradient G zT‖ := rfl

@[simp, grind =] lemma hjbGradPenalty_apply (G : H → ℝ) (Φ : ℝ → H → ℝ) (T : ℝ) (zT : H) :
    hjbGradPenalty G Φ T zT = ‖gradient (Φ T) zT - gradient G zT‖ := rfl

/-- The **HJB-penalized Bolza objective** combining `bolzaCost L G t₀ T z u` with weighted HJB
PDE, terminal-value, and terminal-gradient penalties. -/
noncomputable def hjbPenalizedCost (L : ℝ → H → U → ℝ) (G : H → ℝ) (Hfun : ℝ → H → H → ℝ)
    (Φ : ℝ → H → ℝ) (β₁ β₂ β₃ : ℝ) (t₀ T : ℝ) (z : ℝ → H) (u : ℝ → U) : ℝ :=
  bolzaCost L G t₀ T z u + β₁ * hjbTimePenalty Hfun Φ z t₀ T +
    β₂ * hjbFinalPenalty G Φ T (z T) + β₃ * hjbGradPenalty G Φ T (z T)

lemma hjbPenalizedCost_def (L : ℝ → H → U → ℝ) (G : H → ℝ) (Hfun : ℝ → H → H → ℝ)
    (Φ : ℝ → H → ℝ) (β₁ β₂ β₃ : ℝ) :
    hjbPenalizedCost L G Hfun Φ β₁ β₂ β₃ =
      fun t₀ T z u ↦ bolzaCost L G t₀ T z u + β₁ * hjbTimePenalty Hfun Φ z t₀ T +
        β₂ * hjbFinalPenalty G Φ T (z T) + β₃ * hjbGradPenalty G Φ T (z T) := rfl

@[simp, grind =] lemma hjbPenalizedCost_apply (L : ℝ → H → U → ℝ) (G : H → ℝ)
    (Hfun : ℝ → H → H → ℝ) (Φ : ℝ → H → ℝ) (β₁ β₂ β₃ : ℝ) (t₀ T : ℝ) (z : ℝ → H) (u : ℝ → U) :
    hjbPenalizedCost L G Hfun Φ β₁ β₂ β₃ t₀ T z u =
      bolzaCost L G t₀ T z u + β₁ * hjbTimePenalty Hfun Φ z t₀ T +
        β₂ * hjbFinalPenalty G Φ T (z T) + β₃ * hjbGradPenalty G Φ T (z T) := rfl

/-- Nonnegativity of `hjbTimePenalty` whenever `t₀ ≤ t`. -/
theorem hjbTimePenalty_nonneg {Hfun : ℝ → H → H → ℝ} {Φ : ℝ → H → ℝ} {z : ℝ → H}
    {t₀ t : ℝ} (ht : t₀ ≤ t) : 0 ≤ hjbTimePenalty Hfun Φ z t₀ t :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _

/-- Nonnegativity of `hjbGradPenalty`. -/
theorem hjbGradPenalty_nonneg (G : H → ℝ) (Φ : ℝ → H → ℝ) (T : ℝ) (zT : H) :
    0 ≤ hjbGradPenalty G Φ T zT := norm_nonneg _

/-- For nonnegative penalty weights `β₁, β₂, β₃` and `t₀ ≤ T`, the HJB-penalized cost dominates the
unpenalized Bolza cost. -/
theorem bolzaCost_le_hjbPenalizedCost {L : ℝ → H → U → ℝ} {G : H → ℝ} {Hfun : ℝ → H → H → ℝ}
    {Φ : ℝ → H → ℝ} {β₁ β₂ β₃ t₀ T : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (ht : t₀ ≤ T) (z : ℝ → H) (u : ℝ → U) :
    bolzaCost L G t₀ T z u ≤ hjbPenalizedCost L G Hfun Φ β₁ β₂ β₃ t₀ T z u := by
  have h1 := mul_nonneg hβ₁ (hjbTimePenalty_nonneg (Hfun := Hfun) (Φ := Φ) (z := z) ht)
  have h2 := mul_nonneg hβ₂ (hjbFinalPenalty_nonneg G Φ T (z T))
  have h3 := mul_nonneg hβ₃ (hjbGradPenalty_nonneg G Φ T (z T))
  rw [hjbPenalizedCost_apply]; linarith

/-- On any classical HJB solution `Φ` on `[t₀, T]` and any `t ∈ [t₀, T]`,
`hjbTimePenalty Hfun Φ z t₀ t = 0` along every trajectory `z`. -/
theorem hjbTimePenalty_eq_zero_of_mem_Icc {Hfun : ℝ → H → H → ℝ} {G : H → ℝ}
    {t₀ t T : ℝ} (ht : t ∈ Icc t₀ T) {Φ : ℝ → H → ℝ} (hΦ : IsClassicalHJBSolution Hfun G t₀ T Φ)
    (z : ℝ → H) : hjbTimePenalty Hfun Φ z t₀ t = 0 := by
  classical
  rw [hjbTimePenalty_apply]
  have hzero :
      ∫ s in t₀..t, |deriv (fun τ ↦ Φ τ (z s)) s - Hfun s (z s) (gradient (Φ s) (z s))| =
        ∫ _ in t₀..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hnot : ∀ᵐ s ∂volume, s ∉ ({t} : Finset ℝ) := by
      rw [ae_iff]
      simpa only [not_not, ← Finset.mem_coe, Set.ofPred_mem_eq] using
        ({t} : Finset ℝ).finite_toSet.measure_zero volume
    filter_upwards [hnot] with s hst hs_uIoc
    rw [uIoc_of_le ht.1] at hs_uIoc
    have hs_lt : s < t := hs_uIoc.2.lt_of_ne fun heq ↦ hst (Finset.mem_singleton.mpr heq)
    have hpde := hΦ.2.2.2.2.1 s ⟨hs_uIoc.1, hs_lt.trans_le ht.2⟩ (z s)
    simp only [hjbResidual_apply] at hpde
    have hsub : deriv (fun τ ↦ Φ τ (z s)) s - Hfun s (z s) (gradient (Φ s) (z s)) = 0 := by linarith
    simp [hsub]
  rw [hzero, intervalIntegral.integral_zero]

/-- On any classical HJB solution `Φ` on `[t₀, T]` (`t₀ ≤ T`), `hjbTimePenalty Hfun Φ z t₀ T = 0`
along every trajectory `z`. -/
theorem hjbTimePenalty_eq_zero_of_isClassicalHJBSolution {Hfun : ℝ → H → H → ℝ} {G : H → ℝ}
    {t₀ T : ℝ} (ht : t₀ ≤ T) {Φ : ℝ → H → ℝ} (hΦ : IsClassicalHJBSolution Hfun G t₀ T Φ)
    (z : ℝ → H) : hjbTimePenalty Hfun Φ z t₀ T = 0 :=
  hjbTimePenalty_eq_zero_of_mem_Icc ⟨ht, le_rfl⟩ hΦ z

/-- On any classical HJB solution `Φ`, `hjbFinalPenalty G Φ T zT = 0`. -/
theorem hjbFinalPenalty_eq_zero_of_isClassicalHJBSolution {Hfun : ℝ → H → H → ℝ} {G : H → ℝ}
    {t₀ T : ℝ} {Φ : ℝ → H → ℝ} (hΦ : IsClassicalHJBSolution Hfun G t₀ T Φ) (zT : H) :
    hjbFinalPenalty G Φ T zT = 0 := by
  rw [hjbFinalPenalty_apply, hΦ.2.2.2.2.2 zT, sub_self, abs_zero]

/-- On any classical HJB solution `Φ`, `hjbGradPenalty G Φ T zT = 0`. -/
theorem hjbGradPenalty_eq_zero_of_isClassicalHJBSolution {Hfun : ℝ → H → H → ℝ} {G : H → ℝ}
    {t₀ T : ℝ} {Φ : ℝ → H → ℝ} (hΦ : IsClassicalHJBSolution Hfun G t₀ T Φ) (zT : H) :
    hjbGradPenalty G Φ T zT = 0 := by
  rw [hjbGradPenalty_apply, funext hΦ.2.2.2.2.2, sub_self, norm_zero]

/-- On any classical HJB solution `Φ` on `[t₀, T]` (`t₀ ≤ T`), the HJB-penalized cost coincides
exactly with the unpenalized Bolza cost for every weight triple `(β₁, β₂, β₃)`. -/
theorem hjbPenalizedCost_eq_bolzaCost_of_isClassicalHJBSolution
    {L : ℝ → H → U → ℝ} {G : H → ℝ} {Hfun : ℝ → H → H → ℝ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    {Φ : ℝ → H → ℝ} (hΦ : IsClassicalHJBSolution Hfun G t₀ T Φ)
    (β₁ β₂ β₃ : ℝ) (z : ℝ → H) (u : ℝ → U) :
    hjbPenalizedCost L G Hfun Φ β₁ β₂ β₃ t₀ T z u = bolzaCost L G t₀ T z u := by
  rw [hjbPenalizedCost_apply, hjbTimePenalty_eq_zero_of_isClassicalHJBSolution ht hΦ z,
    hjbFinalPenalty_eq_zero_of_isClassicalHJBSolution hΦ (z T),
    hjbGradPenalty_eq_zero_of_isClassicalHJBSolution hΦ (z T)]
  ring

/-- **Penalized HJB Verification Global Optimality**: for nonnegative weights `β₁, β₂, β₃`, a
classical HJB solution `Φ` paired with its maximizing feedback process `(zStar, uStar)` globally
minimizes `hjbPenalizedCost` over all candidate value functions `Ψ` and piecewise admissible
processes `(z, u)` from `(t₀, x₀)` (along which the Hamiltonian supremum is bounded above). -/
theorem hjb_penalized_verification_isOptimal {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {G : H → ℝ}
    {Ω : Set U} {t₀ T β₁ β₂ β₃ : ℝ} (ht : t₀ ≤ T) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    {x₀ : H} {Φ Ψ : ℝ → H → ℝ}
    (hΦ : IsClassicalHJBSolution (hjbHamiltonian f L Ω) G t₀ T Φ)
    {zStar : ℝ → H} {uStar : ℝ → U}
    (hadmStar : IsPiecewiseAdmissibleProcess f L Ω t₀ T x₀ zStar uStar)
    {F_m : Finset ℝ}
    (hmax : ∀ s ∈ Ioo t₀ T \ (F_m : Set ℝ),
      IsHJBMaximizer f L Ω s (zStar s) (gradient (Φ s) (zStar s)) (uStar s))
    {z : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω t₀ T x₀ z u)
    (hbdd : ∀ s ∈ Ioo t₀ T,
      BddAbove ((fun v ↦ -inner ℝ (gradient (Φ s) (z s)) (f s (z s) v) - L s (z s) v) '' Ω)) :
    hjbPenalizedCost L G (hjbHamiltonian f L Ω) Φ β₁ β₂ β₃ t₀ T zStar uStar ≤
      hjbPenalizedCost L G (hjbHamiltonian f L Ω) Ψ β₁ β₂ β₃ t₀ T z u := by
  rw [hjbPenalizedCost_eq_bolzaCost_of_isClassicalHJBSolution ht hΦ β₁ β₂ β₃ zStar uStar]
  exact (hjb_verification_isOptimal ht hΦ hadmStar hmax hadm hbdd).trans
    (bolzaCost_le_hjbPenalizedCost hβ₁ hβ₂ hβ₃ ht z u)

/-- **Augmented ODE equivalence for the HJB-penalized objective**: if scalar accumulator curves
`cL` and `cC` start at `0` at `t₀` and integrate `s ↦ L s (z s) (u s)` and the pointwise HJB PDE
residual `s ↦ |∂ₜ Φ(s, z s) - H(s, z s, ∇Φ(s, z s))|` respectively off finite breakpoint sets,
then `hjbPenalizedCost` equals `cL T + G (z T) + β₁ * cC T + β₂ * |Φ T (z T) - G (z T)| +
β₃ * ‖∇Φ(T, z T) - ∇G(z T)‖`. -/
theorem hjbPenalizedCost_eq_ode_form {L : ℝ → H → U → ℝ} {G : H → ℝ} {Hfun : ℝ → H → H → ℝ}
    {Φ : ℝ → H → ℝ} {β₁ β₂ β₃ t₀ T : ℝ} (ht : t₀ ≤ T) {z : ℝ → H} {u : ℝ → U}
    {cL cC : ℝ → ℝ} {FL FC : Finset ℝ}
    (hcL₀ : cL t₀ = 0) (hcC₀ : cC t₀ = 0)
    (hcL_cont : ContinuousOn cL (Icc t₀ T)) (hcC_cont : ContinuousOn cC (Icc t₀ T))
    (hL_int : IntervalIntegrable (fun s ↦ L s (z s) (u s)) volume t₀ T)
    (hC_int : IntervalIntegrable
      (fun s ↦ |deriv (fun τ ↦ Φ τ (z s)) s - Hfun s (z s) (gradient (Φ s) (z s))|) volume t₀ T)
    (hcL_deriv : ∀ s ∈ Ioo t₀ T \ (FL : Set ℝ), HasDerivAt cL (L s (z s) (u s)) s)
    (hcC_deriv : ∀ s ∈ Ioo t₀ T \ (FC : Set ℝ),
      HasDerivAt cC |deriv (fun τ ↦ Φ τ (z s)) s - Hfun s (z s) (gradient (Φ s) (z s))| s) :
    hjbPenalizedCost L G Hfun Φ β₁ β₂ β₃ t₀ T z u =
      cL T + G (z T) + β₁ * cC T + β₂ * hjbFinalPenalty G Φ T (z T) +
        β₃ * hjbGradPenalty G Φ T (z T) := by
  have h1 : ∫ s in t₀..T, L s (z s) (u s) = cL T := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := FL)
      ((uIcc_of_le ht).symm ▸ hcL_cont) (by rwa [min_eq_left ht, max_eq_right ht]) hL_int
    linarith
  have h2 : hjbTimePenalty Hfun Φ z t₀ T = cC T := by
    rw [hjbTimePenalty_apply]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := FC)
      ((uIcc_of_le ht).symm ▸ hcC_cont) (by rwa [min_eq_left ht, max_eq_right ht]) hC_int
    linarith
  rw [hjbPenalizedCost_apply, bolzaCost_apply, h1, h2]

end HJBPenalizers

/-! ### 4. Distributional Initial-State Optimal Control -/

section DistributionalControl
variable {H : Type*} [MeasurableSpace H]

/-- The **expected Bolza cost** of an initial-state cost map `J : H → ℝ` under an initial-state
measure `ρ₀ : Measure H`: `expectedBolzaCost ρ₀ J = ∫ x, J x ∂ρ₀`. -/
noncomputable def expectedBolzaCost (ρ₀ : Measure H) (J : H → ℝ) : ℝ := ∫ x, J x ∂ρ₀

lemma expectedBolzaCost_def (ρ₀ : Measure H) : expectedBolzaCost ρ₀ = fun J ↦ ∫ x, J x ∂ρ₀ := rfl

@[simp, grind =] lemma expectedBolzaCost_apply (ρ₀ : Measure H) (J : H → ℝ) :
    expectedBolzaCost ρ₀ J = ∫ x, J x ∂ρ₀ := rfl

/-- Monotonicity of `expectedBolzaCost` under `ρ₀`-a.e. pointwise domination. -/
theorem expectedBolzaCost_le_of_ae_le {ρ₀ : Measure H} {V J : H → ℝ}
    (hV : Integrable V ρ₀) (hJ : Integrable J ρ₀) (hle : ∀ᵐ x ∂ρ₀, V x ≤ J x) :
    expectedBolzaCost ρ₀ V ≤ expectedBolzaCost ρ₀ J :=
  integral_mono_ae hV hJ hle

/-- **Almost-everywhere optimality characterization for distributional initial states**: if `V` and
`J` are `ρ₀`-integrable and `V ≤ J` `ρ₀`-a.e., then `expectedBolzaCost ρ₀ J =
expectedBolzaCost ρ₀ V` if and only if `J =ᵐ[ρ₀] V`. -/
theorem expectedBolzaCost_eq_iff_ae_eq_of_ae_le {ρ₀ : Measure H} {V J : H → ℝ}
    (hV : Integrable V ρ₀) (hJ : Integrable J ρ₀) (hle : ∀ᵐ x ∂ρ₀, V x ≤ J x) :
    expectedBolzaCost ρ₀ J = expectedBolzaCost ρ₀ V ↔ J =ᵐ[ρ₀] V := by
  refine ⟨fun heq ↦ ?_, fun hae ↦ integral_congr_ae hae⟩
  have hdiff_zero : ∫ x, (J x - V x) ∂ρ₀ = 0 := by
    rw [integral_sub hJ hV]; simp only [expectedBolzaCost_apply] at heq; linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (hle.mono fun _ h ↦ sub_nonneg.mpr h) (hJ.sub hV)).mp hdiff_zero
  filter_upwards [hae] with x hx using sub_eq_zero.mp hx

end DistributionalControl

/-! ### 5. Concrete Non-Degenerate Intended-Domain Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section QuadraticWitness

/-- Closed-form HJB value function `Φ(t, x) = (α / (2 * (1 + α * (T - t)))) * ‖x - y‖ ^ 2` for the
quadratic-cost single-integrator problem on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadHJBValue (α T : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (α / (2 * (1 + α * (T - t)))) * ‖x - y‖ ^ 2

lemma quadHJBValue_def (α T : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    quadHJBValue α T y = fun t x ↦ (α / (2 * (1 + α * (T - t)))) * ‖x - y‖ ^ 2 := rfl

@[simp, grind =] lemma quadHJBValue_apply (α T : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    quadHJBValue α T y t x = (α / (2 * (1 + α * (T - t)))) * ‖x - y‖ ^ 2 := rfl

/-- Closed-form optimal state trajectory for the quadratic-cost single-integrator problem on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadHJBState (α t₀ T : ℝ) (x₀ y : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) := y + ((1 + α * (T - s)) / (1 + α * (T - t₀))) • (x₀ - y)

lemma quadHJBState_def (α t₀ T : ℝ) (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    quadHJBState α t₀ T x₀ y =
      fun s ↦ y + ((1 + α * (T - s)) / (1 + α * (T - t₀))) • (x₀ - y) := rfl

@[simp, grind =] lemma quadHJBState_apply (α t₀ T : ℝ) (x₀ y : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    quadHJBState α t₀ T x₀ y s = y + ((1 + α * (T - s)) / (1 + α * (T - t₀))) • (x₀ - y) := rfl

/-- Closed-form constant optimal feedback control for the quadratic-cost single-integrator problem
on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadHJBControl (α t₀ T : ℝ) (x₀ y : EuclideanSpace ℝ (Fin 2)) (_s : ℝ) :
    EuclideanSpace ℝ (Fin 2) := -(α / (1 + α * (T - t₀))) • (x₀ - y)

lemma quadHJBControl_def (α t₀ T : ℝ) (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    quadHJBControl α t₀ T x₀ y = fun _ ↦ -(α / (1 + α * (T - t₀))) • (x₀ - y) := rfl

@[simp, grind =] lemma quadHJBControl_apply (α t₀ T : ℝ) (x₀ y : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    quadHJBControl α t₀ T x₀ y s = -(α / (1 + α * (T - t₀))) • (x₀ - y) := rfl

private lemma quadHJB_isHJBMaximizer (t : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    IsHJBMaximizer (fun _ _ u ↦ u) (fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Set.univ t x p (-p) := by
  refine ⟨mem_univ _, fun v _ ↦ ?_⟩
  change -inner ℝ p v - (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ -inner ℝ p (-p) - (1 / 2 : ℝ) * ‖-p‖ ^ 2
  have hsq : 0 ≤ ‖v + p‖ ^ 2 := sq_nonneg _
  have hexp : ‖v + p‖ ^ 2 = ‖v‖ ^ 2 + 2 * inner ℝ p v + ‖p‖ ^ 2 := by
    simpa only [real_inner_comm v p] using norm_add_sq_real v p
  rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]; linarith

private lemma quadHJB_hamiltonian_eq (t : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    hjbHamiltonian (fun _ _ u ↦ u) (fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Set.univ t x p =
      (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  rw [hjbHamiltonian_eq_of_isHJBMaximizer (quadHJB_isHJBMaximizer t x p),
    inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]; ring

/-- **Quadratic-cost HJB Hamiltonian and Lagrangian recovery witness** on
`EuclideanSpace ℝ (Fin 2)`: for single-integrator dynamics `f t x u = u` and running cost
`L t x u = (1 / 2) * ‖u‖ ^ 2` on `Set.univ`, the HJB Hamiltonian is `(1 / 2) * ‖p‖ ^ 2`, `-p` is
the unique HJB maximizer, and Lagrangian recovery holds exactly. -/
theorem quadHJB_hamiltonian_and_lagrangian_witness (t : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    hjbHamiltonian (fun _ _ u ↦ u) (fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Set.univ t x p =
        (1 / 2 : ℝ) * ‖p‖ ^ 2 ∧
      (∃! u, IsHJBMaximizer (fun _ _ v ↦ v) (fun _ _ v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2)
        Set.univ t x p u) ∧
      (1 / 2 : ℝ) * ‖-p‖ ^ 2 =
        inner ℝ p (gradient (fun q ↦ hjbHamiltonian (fun _ _ v ↦ v)
          (fun _ _ v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) Set.univ t x q) p) -
          hjbHamiltonian (fun _ _ v ↦ v) (fun _ _ v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) Set.univ t x p := by
  refine ⟨quadHJB_hamiltonian_eq t x p, ⟨-p, quadHJB_isHJBMaximizer t x p, fun u hu ↦ ?_⟩,
    lagrangian_eq_inner_gradCostate_sub_hjbHamiltonian_of_danskin
      (uStar := fun q ↦ -q) continuous_neg.continuousAt
      (Eventually.of_forall fun q ↦ quadHJB_isHJBMaximizer t x q) continuous_id.continuousAt⟩
  have hle : -inner ℝ p (-p) - (1 / 2 : ℝ) * ‖-p‖ ^ 2 ≤
      -inner ℝ p u - (1 / 2 : ℝ) * ‖u‖ ^ 2 := hu.2 (mem_univ (-p))
  have hexp : ‖u + p‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ p u + ‖p‖ ^ 2 := by
    simpa only [real_inner_comm u p] using norm_add_sq_real u p
  rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg] at hle
  have hzero : ‖u + p‖ = 0 := by nlinarith [norm_nonneg (u + p)]
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hzero)

private lemma pos_one_add_mul_sub {α T t : ℝ} (hα : 0 < α) (ht : t < T + 1 / α) :
    0 < 1 + α * (T - t) := by
  have hmul : α * (t - T) < α * (1 / α) := mul_lt_mul_of_pos_left (by linarith) hα
  rw [mul_one_div_cancel hα.ne'] at hmul; linarith

private lemma gradient_quadHJBValue {α T : ℝ} (hα : 0 < α) (y : EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht : t < T + 1 / α) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (quadHJBValue α T y t) x = (α / (1 + α * (T - t))) • (x - y) := by
  have hden_pos := pos_one_add_mul_sub hα ht
  have hfn : quadHJBValue α T y t = (α / (2 * (1 + α * (T - t)))) • (fun z ↦ ‖z - y‖ ^ 2) := by
    funext z; simp [quadHJBValue_apply]
  rw [hfn, TauCeti.gradient_const_smul, TauCeti.gradient_norm_sq_sub, RCLike.conj_to_real,
    smul_smul]
  congr 1; field_simp [hden_pos.ne']

private lemma deriv_quadHJBValue {α T : ℝ} (hα : 0 < α) (y : EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht : t < T + 1 / α) (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun τ ↦ quadHJBValue α T y τ x) t =
      (α ^ 2 / (2 * (1 + α * (T - t)) ^ 2)) * ‖x - y‖ ^ 2 := by
  have hden_pos := pos_one_add_mul_sub hα ht
  have hd_inner : HasDerivAt (fun τ ↦ 2 * (1 + α * (T - τ))) (-2 * α) t := by
    have h2 : HasDerivAt (fun τ ↦ 1 + α * (T - τ)) (α * (-1)) t :=
      (((hasDerivAt_id t).const_sub T).const_mul α).const_add (1 : ℝ)
    simpa [mul_comm, mul_assoc] using h2.const_mul (2 : ℝ)
  have hd_mul : HasDerivAt (fun τ ↦ (α * ‖x - y‖ ^ 2) * (2 * (1 + α * (T - τ)))⁻¹)
      ((α * ‖x - y‖ ^ 2) * (-(-2 * α) / (2 * (1 + α * (T - t))) ^ 2)) t :=
    (hd_inner.inv (by positivity)).const_mul (α * ‖x - y‖ ^ 2)
  have hfun : (fun τ ↦ quadHJBValue α T y τ x) =
      fun τ ↦ (α * ‖x - y‖ ^ 2) * (2 * (1 + α * (T - τ)))⁻¹ := by
    funext τ; rw [quadHJBValue_apply]; ring
  rw [hfun, hd_mul.deriv]; field_simp [hden_pos.ne']

/-- **Classical HJB solution witness on `EuclideanSpace ℝ (Fin 2)`**: for `α > 0` and any `t₀, T`,
`quadHJBValue α T y` is a classical `C¹` HJB solution on `[t₀, T]` for the quadratic-cost
single-integrator problem with terminal cost `G x = (α / 2) * ‖x - y‖ ^ 2`. -/
theorem isClassicalHJBSolution_quadHJBValue {α : ℝ} (hα : 0 < α) (t₀ T : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    IsClassicalHJBSolution
      (hjbHamiltonian (fun _ _ u ↦ u) (fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Set.univ)
      (fun x ↦ (α / 2) * ‖x - y‖ ^ 2) t₀ T (quadHJBValue α T y) := by
  let I : Set ℝ := Iio (T + 1 / α)
  have hI_sub : Icc t₀ T ⊆ I := fun s hs ↦ lt_of_le_of_lt hs.2 (by
    have hpos : 0 < 1 / α := one_div_pos.mpr hα; linarith)
  have hden_ne : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2), p ∈ I ×ˢ (Set.univ : Set _) →
      2 * (1 + α * (T - p.1)) ≠ 0 := fun p hp ↦ by
    have hpos := pos_one_add_mul_sub hα hp.1; positivity
  have hΦ_c1 : ContDiffOn ℝ 1 (Function.uncurry (quadHJBValue α T y)) (I ×ˢ Set.univ) := by
    have hden : ContDiffOn ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ 2 * (1 + α * (T - p.1)))
        (I ×ˢ Set.univ) :=
      (contDiff_const.mul (contDiff_const.add
        (contDiff_const.mul (contDiff_const.sub contDiff_fst)))).contDiffOn
    have hnorm : ContDiffOn ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖p.2 - y‖ ^ 2)
        (I ×ˢ Set.univ) :=
      ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)).contDiffOn
    exact (contDiffOn_const.div hden hden_ne).mul hnorm
  refine IsClassicalHJBSolution.of_contDiffOn isOpen_Iio hI_sub hΦ_c1 ?_ fun x ↦ by
    rw [quadHJBValue_apply]; ring
  intro s hs x
  have hsI : s < T + 1 / α := hI_sub (Ioo_subset_Icc_self hs)
  have hden_pos := pos_one_add_mul_sub hα hsI
  rw [hjbResidual_apply, deriv_quadHJBValue hα y hsI x, quadHJB_hamiltonian_eq,
    gradient_quadHJBValue hα y hsI x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hden_pos.ne']; ring

/-- **Global optimality and strict-improvement witness on `EuclideanSpace ℝ (Fin 2)`**: for `α > 0`,
`t₀ < T`, and `x₀ ≠ y`, `(quadHJBState α t₀ T x₀ y, quadHJBControl α t₀ T x₀ y)` is piecewise
admissible, attains exact Bolza cost `quadHJBValue α T y t₀ x₀`, globally minimizes the Bolza cost,
and strictly beats the zero-control constant trajectory. -/
theorem quadHJB_optimal_and_strict_witness {α t₀ T : ℝ} (hα : 0 < α) (ht : t₀ < T)
    {x₀ y : EuclideanSpace ℝ (Fin 2)} (hne : x₀ ≠ y) :
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ u ↦ u
    let L : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (α / 2) * ‖x - y‖ ^ 2
    let zStar := quadHJBState α t₀ T x₀ y
    let uStar := quadHJBControl α t₀ T x₀ y
    IsPiecewiseAdmissibleProcess f L Set.univ t₀ T x₀ zStar uStar ∧
      bolzaCost L G t₀ T zStar uStar = quadHJBValue α T y t₀ x₀ ∧
      bolzaCost L G t₀ T zStar uStar < bolzaCost L G t₀ T (fun _ ↦ x₀) (fun _ ↦ 0) := by
  intro f L G zStar uStar
  have hden_pos : 0 < 1 + α * (T - t₀) := by nlinarith
  have hz₀ : zStar t₀ = x₀ := by
    simp only [zStar, quadHJBState_apply, div_self hden_pos.ne', one_smul, add_sub_cancel]
  have hderiv : ∀ s : ℝ, HasDerivAt zStar (uStar s) s := fun s ↦ by
    have h1 : HasDerivAt (fun τ ↦ (1 + α * (T - τ)) / (1 + α * (T - t₀)))
        (-(α / (1 + α * (T - t₀)))) s := by
      have hd : HasDerivAt (fun τ ↦ 1 + α * (T - τ)) (-α) s := by
        simpa using (((hasDerivAt_id s).const_sub T).const_mul α).const_add (1 : ℝ)
      simpa [neg_div] using hd.div_const (1 + α * (T - t₀))
    have hfun : zStar = fun τ ↦ y + ((1 + α * (T - τ)) / (1 + α * (T - t₀))) • (x₀ - y) :=
      funext fun τ ↦ quadHJBState_apply α t₀ T x₀ y τ
    have hu_eq : uStar s = (-(α / (1 + α * (T - t₀)))) • (x₀ - y) := by
      simp [uStar, quadHJBControl_apply, neg_smul]
    rw [hfun, hu_eq]; exact (h1.smul_const (x₀ - y)).const_add y
  have hz_cont : Continuous zStar := continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt
  have hadmStar : IsPiecewiseAdmissibleProcess f L Set.univ t₀ T x₀ zStar uStar :=
    ⟨hz₀, hz_cont.continuousOn, fun _ _ ↦ mem_univ _,
      intervalIntegrable_const (c := -(α / (1 + α * (T - t₀))) • (x₀ - y)),
      intervalIntegrable_const (c := (1 / 2 : ℝ) * ‖-(α / (1 + α * (T - t₀))) • (x₀ - y)‖ ^ 2),
      ∅, fun s _ ↦ hderiv s⟩
  have hΦ := isClassicalHJBSolution_quadHJBValue hα t₀ T y
  have hmax : ∀ s ∈ Ioo t₀ T \ ((∅ : Finset ℝ) : Set ℝ),
      IsHJBMaximizer f L Set.univ s (zStar s) (gradient (quadHJBValue α T y s) (zStar s))
        (uStar s) := fun s hs ↦ by
    have hsI : s < T + 1 / α := lt_of_lt_of_le hs.1.2 (by
      have hpos : 0 < 1 / α := one_div_pos.mpr hα; linarith)
    have hgrad_eq : gradient (quadHJBValue α T y s) (zStar s) = -uStar s := by
      rw [gradient_quadHJBValue hα y hsI (zStar s)]
      simp only [zStar, quadHJBState_apply, uStar, quadHJBControl_apply, add_sub_cancel_left,
        smul_smul, neg_smul, neg_neg]
      have hden_s_pos : 0 < 1 + α * (T - s) := by
        have h1 : 0 < T - s := sub_pos.mpr hs.1.2; nlinarith
      congr 1; field_simp [hden_s_pos.ne', hden_pos.ne']
    rw [hgrad_eq]
    simpa only [neg_neg] using quadHJB_isHJBMaximizer s (zStar s) (-uStar s)
  have hcost_eq : bolzaCost L G t₀ T zStar uStar = quadHJBValue α T y t₀ x₀ :=
    hjb_verification_eq_bolzaCost ht.le hΦ hadmStar hmax
  have hzero_cost : bolzaCost L G t₀ T (fun _ ↦ x₀) (fun _ ↦ 0) = (α / 2) * ‖x₀ - y‖ ^ 2 := by
    simp [bolzaCost_apply, L, G]
  have hstrict : quadHJBValue α T y t₀ x₀ < (α / 2) * ‖x₀ - y‖ ^ 2 := by
    rw [quadHJBValue_apply]
    have hnorm_pos : 0 < ‖x₀ - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hlt_coeff : α / (2 * (1 + α * (T - t₀))) < α / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hprod_pos : 0 < α ^ 2 * (T - t₀) := mul_pos (sq_pos_of_pos hα) (sub_pos.mpr ht)
      linarith
    exact mul_lt_mul_of_pos_right hlt_coeff hnorm_pos
  exact ⟨hadmStar, hcost_eq, by linarith⟩

/-- **Zero-penalty witness on `EuclideanSpace ℝ (Fin 2)`**: for `α > 0` and `t₀ ≤ T`, all three
HJB penalties vanish on `quadHJBValue α T y` along `quadHJBState α t₀ T x₀ y`, so
`hjbPenalizedCost` equals `quadHJBValue α T y t₀ x₀`. -/
theorem quadHJB_zero_penalties_witness {α t₀ T : ℝ} (hα : 0 < α) (ht : t₀ ≤ T)
    (β₁ β₂ β₃ : ℝ) (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    let Hfun := hjbHamiltonian (fun _ _ (u : EuclideanSpace ℝ (Fin 2)) ↦ u)
      (fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Set.univ
    let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (α / 2) * ‖x - y‖ ^ 2
    let Φ := quadHJBValue α T y
    let zStar := quadHJBState α t₀ T x₀ y
    hjbTimePenalty Hfun Φ zStar t₀ T = 0 ∧
      hjbFinalPenalty G Φ T (zStar T) = 0 ∧
      hjbGradPenalty G Φ T (zStar T) = 0 ∧
      hjbPenalizedCost (fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) G Hfun Φ β₁ β₂ β₃ t₀ T zStar
          (quadHJBControl α t₀ T x₀ y) =
        bolzaCost (fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) G t₀ T zStar
          (quadHJBControl α t₀ T x₀ y) := by
  have hΦ := isClassicalHJBSolution_quadHJBValue hα t₀ T y
  exact ⟨hjbTimePenalty_eq_zero_of_isClassicalHJBSolution ht hΦ _,
    hjbFinalPenalty_eq_zero_of_isClassicalHJBSolution hΦ _,
    hjbGradPenalty_eq_zero_of_isClassicalHJBSolution hΦ _,
    hjbPenalizedCost_eq_bolzaCost_of_isClassicalHJBSolution ht hΦ β₁ β₂ β₃ _ _⟩

/-- **Penalty sharpness witness on `EuclideanSpace ℝ (Fin 2)`**: for the identically zero candidate
`Ψ ≡ 0`, terminal cost `G x = (α / 2) * ‖x - y‖ ^ 2` with `α > 0`, and any `x ≠ y`, both
`hjbFinalPenalty G Ψ T x` and `hjbGradPenalty G Ψ T x` are strictly positive. -/
theorem quadHJB_zero_value_penalty_sharpness_witness {α T : ℝ} (hα : 0 < α)
    {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y) :
    let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (α / 2) * ‖z - y‖ ^ 2
    let Ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    0 < hjbFinalPenalty G Ψ T x ∧ 0 < hjbGradPenalty G Ψ T x := by
  intro G Ψ
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hG_pos : 0 < G x := by simp only [G]; positivity
  have hfinal : 0 < hjbFinalPenalty G Ψ T x := by
    rw [hjbFinalPenalty_apply]; simp only [Ψ, zero_sub, abs_neg, abs_of_pos hG_pos]; exact hG_pos
  have hgradG : gradient G x = α • (x - y) := by
    have hfn : G = (α / 2) • (fun z ↦ ‖z - y‖ ^ 2) := by funext z; simp [G]
    rw [hfn, TauCeti.gradient_const_smul, TauCeti.gradient_norm_sq_sub, RCLike.conj_to_real,
      smul_smul]
    congr 1; ring
  have hgradΨ : gradient (Ψ T) x = 0 := by
    change gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0; simp [gradient]
  have hgrad : 0 < hjbGradPenalty G Ψ T x := by
    rw [hjbGradPenalty_apply, hgradΨ, hgradG, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg hα.le]
    exact mul_pos hα hnorm_pos
  exact ⟨hfinal, hgrad⟩

end QuadraticWitness

end Dynamics
