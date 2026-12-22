module

public import PaperLib.Dynamics.Melnikov.SaddleDecay
public import TauCeti.Analysis.ODE.GreenIntegral

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Whole-Line Green's Contraction and Perturbed Hyperbolic Saddle Anchor

This module constructs the unique bounded perturbed hyperbolic saddle trajectory `γ_ε` for a planar
Hamiltonian system with aperiodic perturbation `ε • g t` via a whole-line hyperbolic Green's
contraction. Crucially, the coordinate cut-off radius `r_e` is fixed independently of any smaller
downstream tube radius `r₀ ≤ r₀_max`, so tube uniqueness holds simultaneously for every
`r₀ ∈ (0, r₀_max]` with `C_γ * ε ≤ r₀`. In addition, we establish `O(ε)` bounds on the first and
second time derivatives of `γ_ε` and `O(ε²)` bounds on `H (γ_ε t) - H p₀` and `(d/dt) H (γ_ε t)`.

## Main declarations

* `Dynamics.exists_perturbedHyperbolicSaddle_anchor`: persistence, uniform tube uniqueness, `C²`
  derivative bounds, and `O(ε²)` Hamiltonian energy estimates for `γ_ε`.

## References

* W. A. Coppel, *Dichotomies in Stability Theory*, Lecture Notes in Math. 629, Springer, 1978.
* N. Malhotra and S. Wiggins, *Geometric structures, lobe dynamics, and Lagrangian transport in
  flows with aperiodic time-dependence, with applications to Rossby wave flow*, J. Nonlinear Sci.
  8 (1998), 401–456.
* Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds
  in the Nonautonomous Kerr-Cat Qubit*, arXiv:2604.24042 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric NormedSpace Set Topology
open scoped NNReal BoundedContinuousFunction

namespace Dynamics

section PerturbedSaddleAnchor

private lemma norm_greenIntegral_pointwise_le
    {A P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : ℝ × ℝ,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : ℝ × ℝ,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {f : ℝ → ℝ × ℝ} {M : ℝ} (_hM : 0 ≤ M) (hfM : ∀ s : ℝ, ‖f s‖ ≤ M) (t : ℝ) :
    ‖ContinuousLinearMap.greenIntegral A P f t‖ ≤ (2 * (K : ℝ) / (α : ℝ)) * M := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  rw [ContinuousLinearMap.greenIntegral_def]
  have h₁ : ‖∫ s in Iic t, NormedSpace.exp ((t - s) • A) (P (f s))‖ ≤
      (K : ℝ) * M / (α : ℝ) := by
    have hdom : IntegrableOn (fun s ↦ (K : ℝ) * M * Real.exp (-(α : ℝ) * t) *
        Real.exp ((α : ℝ) * s)) (Iic t) :=
      (integrableOn_exp_mul_Iic hα' t).const_mul _
    calc ‖∫ s in Iic t, NormedSpace.exp ((t - s) • A) (P (f s))‖
        ≤ ∫ s in Iic t, (K : ℝ) * M * Real.exp (-(α : ℝ) * t) * Real.exp ((α : ℝ) * s) := by
          refine norm_integral_le_of_norm_le hdom
            ((ae_restrict_mem measurableSet_Iic).mono fun s hst ↦ ?_)
          calc ‖NormedSpace.exp ((t - s) • A) (P (f s))‖
              ≤ (K : ℝ) * Real.exp (-(α : ℝ) * (t - s)) * ‖f s‖ := hs _ (sub_nonneg.2 hst) _
            _ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * (t - s)) * M := by
                gcongr
                exact hfM s
            _ = (K : ℝ) * M * Real.exp (-(α : ℝ) * t) * Real.exp ((α : ℝ) * s) := by
                rw [show -(α : ℝ) * (t - s) = -(α : ℝ) * t + (α : ℝ) * s by ring, Real.exp_add]
                ring
      _ = (K : ℝ) * M / (α : ℝ) := by
          rw [integral_const_mul, integral_exp_mul_Iic hα' t, ← mul_div_assoc,
            show (K : ℝ) * M * Real.exp (-(α : ℝ) * t) * Real.exp ((α : ℝ) * t) =
              (K : ℝ) * M * (Real.exp (-(α : ℝ) * t) * Real.exp ((α : ℝ) * t)) by ring,
            ← Real.exp_add, show -(α : ℝ) * t + (α : ℝ) * t = 0 by ring, Real.exp_zero, mul_one]
  have h₂ : ‖∫ s in Ioi t, NormedSpace.exp ((t - s) • A) (f s - P (f s))‖ ≤
      (K : ℝ) * M / (α : ℝ) :=
    ContinuousLinearMap.norm_setIntegral_lyapunovPerron_unstable_le hu hα t (fun s _ ↦ hfM s)
  calc ‖(∫ s in Iic t, NormedSpace.exp ((t - s) • A) (P (f s))) -
          ∫ s in Ioi t, NormedSpace.exp ((t - s) • A) (f s - P (f s))‖
      ≤ ‖∫ s in Iic t, NormedSpace.exp ((t - s) • A) (P (f s))‖ +
          ‖∫ s in Ioi t, NormedSpace.exp ((t - s) • A) (f s - P (f s))‖ := norm_sub_le _ _
    _ ≤ (K : ℝ) * M / (α : ℝ) + (K : ℝ) * M / (α : ℝ) := add_le_add h₁ h₂
    _ = (2 * (K : ℝ) / (α : ℝ)) * M := by ring

private lemma eq_greenIntegral_of_bounded_solution
    {A P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : ℝ × ℝ,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : ℝ × ℝ,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hAP : Commute A P)
    {w f : ℝ → ℝ × ℝ} {B M : ℝ} (hf_cont : Continuous f) (hfM : ∀ s : ℝ, ‖f s‖ ≤ M)
    (hw_deriv : ∀ s : ℝ, HasDerivAt w (A (w s) + f s) s)
    (hw_bd : ∀ s : ℝ, ‖w s‖ ≤ B) (t : ℝ) :
    w t = ContinuousLinearMap.greenIntegral A P f t := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hcA : ∀ (r : ℝ) (v : ℝ × ℝ), NormedSpace.exp (r • A) (A v) =
      A (NormedSpace.exp (r • A) v) := fun r v ↦ by
    have hcomm := ((Commute.refl A).smul_right r).exp_right.eq
    exact congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ T v) hcomm.symm
  have hexp : ∀ s : ℝ, HasDerivAt (fun s ↦ NormedSpace.exp ((t - s) • A))
      (-(A * NormedSpace.exp ((t - s) • A))) s := fun s ↦ by
    simpa [Function.comp_def] using
      (hasDerivAt_exp_smul_const' A (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
  have hderiv_L : ∀ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)), Commute A L → ∀ s : ℝ,
      HasDerivAt (fun s ↦ NormedSpace.exp ((t - s) • A) (L (w s)))
        (NormedSpace.exp ((t - s) • A) (L (f s))) s := by
    intro L hL s
    refine ((hexp s).clm_apply (L.hasFDerivAt.comp_hasDerivAt s (hw_deriv s))).congr_deriv ?_
    have hLA : L (A (w s)) = A (L (w s)) :=
      congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ T (w s)) hL.eq.symm
    rw [map_add, hLA, map_add, hcA]
    simp only [neg_apply, mul_apply_eq_comp, Function.comp_apply]
    abel
  have hint_s : IntegrableOn (fun s ↦ NormedSpace.exp ((t - s) • A) (P (f s))) (Iic t) := by
    have hcont : Continuous (fun s ↦ NormedSpace.exp ((t - s) • A) (P (f s))) :=
      ((differentiable_exp_smul_const ℝ A).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply (P.continuous.comp hf_cont)
    have hdom : IntegrableOn (fun s ↦ (K : ℝ) * M * Real.exp (-(α : ℝ) * t) *
        Real.exp ((α : ℝ) * s)) (Iic t) :=
      (integrableOn_exp_mul_Iic hα' t).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Iic).mono fun s hst ↦ ?_)
    calc ‖NormedSpace.exp ((t - s) • A) (P (f s))‖
        ≤ (K : ℝ) * Real.exp (-(α : ℝ) * (t - s)) * ‖f s‖ := hs _ (sub_nonneg.2 hst) _
      _ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * (t - s)) * M := by
          gcongr
          exact hfM s
      _ = (K : ℝ) * M * Real.exp (-(α : ℝ) * t) * Real.exp ((α : ℝ) * s) := by
          rw [show -(α : ℝ) * (t - s) = -(α : ℝ) * t + (α : ℝ) * s by ring, Real.exp_add]
          ring
  have htend_s : Tendsto (fun s ↦ NormedSpace.exp ((t - s) • A) (P (w s))) atBot (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hlim : Tendsto (fun s : ℝ ↦ ((K : ℝ) * B * Real.exp (-(α : ℝ) * t)) *
        Real.exp ((α : ℝ) * s)) atBot (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ Real.exp ((α : ℝ) * s)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hα')
      simpa using h1.const_mul ((K : ℝ) * B * Real.exp (-(α : ℝ) * t))
    refine squeeze_zero_norm' ((eventually_le_atBot t).mono fun s hst ↦ ?_) hlim
    rw [norm_norm]
    calc ‖NormedSpace.exp ((t - s) • A) (P (w s))‖
        ≤ (K : ℝ) * Real.exp (-(α : ℝ) * (t - s)) * ‖w s‖ := hs _ (sub_nonneg.2 hst) _
      _ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * (t - s)) * B := by
          gcongr
          exact hw_bd s
      _ = ((K : ℝ) * B * Real.exp (-(α : ℝ) * t)) * Real.exp ((α : ℝ) * s) := by
          rw [show -(α : ℝ) * (t - s) = -(α : ℝ) * t + (α : ℝ) * s by ring, Real.exp_add]
          ring
  have hstable : (∫ s in Iic t, NormedSpace.exp ((t - s) • A) (P (f s))) = P (w t) := by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (a := t)
      (fun s _ ↦ hderiv_L P hAP s) hint_s htend_s]
    simp
  have hint_u : IntegrableOn (fun s ↦ NormedSpace.exp ((t - s) • A) (f s - P (f s))) (Ioi t) :=
    ContinuousLinearMap.integrableOn_lyapunovPerron_unstable hu hα t
      hf_cont.continuousOn (fun s _ ↦ hfM s)
  have htend_u : Tendsto (fun s ↦ NormedSpace.exp ((t - s) • A) ((1 - P) (w s)))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hlim : Tendsto (fun s : ℝ ↦ ((K : ℝ) * B * Real.exp ((α : ℝ) * t)) *
        Real.exp (-(α : ℝ) * s)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ Real.exp (-(α : ℝ) * s)) atTop (𝓝 0) := by
        simpa [Function.comp_def, neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hα'))
      simpa using h1.const_mul ((K : ℝ) * B * Real.exp ((α : ℝ) * t))
    refine squeeze_zero_norm' ((eventually_ge_atTop t).mono fun s hts ↦ ?_) hlim
    rw [norm_norm, sub_apply, one_apply_eq_self]
    calc ‖NormedSpace.exp ((t - s) • A) (w s - P (w s))‖
        ≤ (K : ℝ) * Real.exp ((α : ℝ) * (t - s)) * ‖w s‖ := hu _ (sub_nonpos.2 hts) _
      _ ≤ (K : ℝ) * Real.exp ((α : ℝ) * (t - s)) * B := by
          gcongr
          exact hw_bd s
      _ = ((K : ℝ) * B * Real.exp ((α : ℝ) * t)) * Real.exp (-(α : ℝ) * s) := by
          rw [show (α : ℝ) * (t - s) = (α : ℝ) * t + -(α : ℝ) * s by ring, Real.exp_add]
          ring
  have hunstable : (∫ s in Ioi t, NormedSpace.exp ((t - s) • A) (f s - P (f s))) =
      -(w t - P (w t)) := by
    have hcomm_Q : Commute A (1 - P) := (Commute.one_right A).sub_right hAP
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t)
      (fun s _ ↦ hderiv_L (1 - P) hcomm_Q s) hint_u htend_u
    simpa [sub_apply] using h
  rw [ContinuousLinearMap.greenIntegral_def, hstable, hunstable]
  abel

/-- Existence, tube uniqueness (for every `r₀ ∈ (0, r₀_max]` once `C_γ * ε ≤ r₀`), `O(ε)` bounds
on the first and second time derivatives, and `O(ε²)` Hamiltonian energy estimates for the
perturbed hyperbolic saddle trajectory `γ_ε`. -/
theorem exists_perturbedHyperbolicSaddle_anchor
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hU_bdd : Bornology.IsBounded U) (hV_open : IsOpen V)
    (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {p₀ : ℝ × ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    (hsaddle : IsPlanarHyperbolicSaddle (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g) :
    let X_H := TauCeti.stdSymplecticForm.hamiltonianVectorField H
    ∃ ε_anchor > 0, ∃ r₀_max > 0, ∃ C_γ > 0, ∃ γ_ε : ℝ → ℝ → ℝ × ℝ,
      r₀_max ≤ δ₀ / 2 ∧
      ∀ ε ∈ Set.Ioo 0 ε_anchor,
        (∀ t : ℝ, HasDerivAt (γ_ε ε) (X_H (γ_ε ε t) + ε • g t (γ_ε ε t)) t) ∧
        (∀ t : ℝ, ‖γ_ε ε t - p₀‖ ≤ C_γ * ε) ∧
        (∀ r₀ : ℝ, r₀ ≤ r₀_max → C_γ * ε ≤ r₀ →
          IsPerturbedHyperbolicSaddle X_H g p₀ r₀ C_γ ε (γ_ε ε)) ∧
        (∀ t : ℝ, ‖X_H (γ_ε ε t) + ε • g t (γ_ε ε t)‖ ≤ C_γ * ε) ∧
        (∃ γ₂ : ℝ → ℝ × ℝ,
          (∀ t : ℝ, HasDerivAt (fun s ↦ X_H (γ_ε ε s) + ε • g s (γ_ε ε s)) (γ₂ t) t) ∧
          (∀ t : ℝ, ‖γ₂ t‖ ≤ C_γ * ε)) ∧
        (∀ t : ℝ, |H (γ_ε ε t) - H p₀| ≤ C_γ * ε ^ 2) ∧
        (∀ t : ℝ, HasDerivAt (fun s ↦ H (γ_ε ε s))
          (ε * fderiv ℝ H (γ_ε ε t) (g t (γ_ε ε t))) t ∧
          |ε * fderiv ℝ H (γ_ε ε t) (g t (γ_ε ε t))| ≤ C_γ * ε ^ 2) := by
  intro X_H
  obtain ⟨hX_p₀, _, e, lam₁, lam₂, hlam₁, hlam₂, hconj⟩ :=
    (isPlanarHyperbolicSaddle_iff _ _).1 hsaddle
  have hfd_p₀ : fderiv ℝ H p₀ = 0 :=
    (TauCeti.SymplecticForm.hamiltonianVectorField_eq_zero_iff
      TauCeti.stdSymplecticForm H p₀).1 hX_p₀
  obtain ⟨M_H, hMH_pos, hMH_bd, hMH_lip⟩ :=
    exists_compactClosure_hamiltonian_bounds hU_bdd hV_open hUV hH
  have hX_c2 : ContDiffOn ℝ 2 X_H V := (contDiffOn_hamiltonianVectorField_std hV_open hH).1
  let α₀ : ℝ := min (-lam₁) lam₂
  have hα₀_pos : 0 < α₀ := lt_min (neg_pos.2 hlam₁) hlam₂
  let α_nn : ℝ≥0 := Real.toNNReal α₀
  have hα_nn_pos : 0 < α_nn := Real.toNNReal_pos.2 hα₀_pos
  let A := diagSaddleCLM lam₁ lam₂
  let P := diagStableProj
  let Ne_norm : ℝ := ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
  let Nes_norm : ℝ := ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
  have hNe_nn : 0 ≤ Ne_norm := norm_nonneg _
  have hNes_nn : 0 ≤ Nes_norm := norm_nonneg _
  let L₁ : ℝ := Nes_norm * M_H * Ne_norm ^ 2 + 1
  let L₂ : ℝ := Nes_norm * (M_g + 1) * Ne_norm + 1
  have hL₁_pos : 0 < L₁ := by positivity
  have hL₂_pos : 0 < L₂ := by positivity
  let r_e : ℝ := min (δ₀ / (2 * (Ne_norm + 1))) (α₀ / (16 * L₁))
  have hr_e_pos : 0 < r_e := lt_min (div_pos hδ₀ (by positivity)) (div_pos hα₀_pos (by positivity))
  have hr_e_ball : ∀ w ∈ closedBall (0 : ℝ × ℝ) r_e, p₀ + e w ∈ closedBall p₀ (δ₀ / 2) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hw' : ‖w‖ ≤ δ₀ / (2 * (Ne_norm + 1)) :=
      (mem_closedBall_zero_iff.1 hw).trans (min_le_left _ _)
    calc ‖e w‖ ≤ Ne_norm * ‖w‖ := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm w
      _ ≤ (Ne_norm + 1) * ‖w‖ := by
          gcongr
          linarith
      _ ≤ (Ne_norm + 1) * (δ₀ / (2 * (Ne_norm + 1))) :=
          mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = δ₀ / 2 := by
          have hden : (Ne_norm + 1) ≠ 0 := by linarith
          field_simp [hden]
  have hr_e_U : ∀ w ∈ closedBall (0 : ℝ × ℝ) r_e, p₀ + e w ∈ U :=
    fun w hw ↦ hp₀_mem (closedBall_subset_closedBall (by linarith) (hr_e_ball w hw))
  let r₀_max : ℝ := min (δ₀ / 2) (r_e / (Nes_norm + 1))
  have hr₀_max_pos : 0 < r₀_max :=
    lt_min (half_pos hδ₀) (div_pos hr_e_pos (by positivity))
  let C_w : ℝ := 4 / α₀ * (Nes_norm + 1) * (M_g + 1)
  have hCw_pos : 0 < C_w := by positivity
  let ε_anchor : ℝ := min (α₀ / (16 * L₂)) (r_e / (2 * C_w))
  have hε_anchor_pos : 0 < ε_anchor :=
    lt_min (div_pos hα₀_pos (by positivity)) (div_pos hr_e_pos (by positivity))
  let R_raw : ℝ → ℝ → (ℝ × ℝ) → ℝ × ℝ := fun ε t w ↦
    e.symm (X_H (p₀ + e w) - X_H p₀ - fderiv ℝ X_H p₀ (e w) + ε • g t (p₀ + e w))
  let R_cut : ℝ → ℝ → (ℝ × ℝ) → ℝ × ℝ := fun ε t w ↦
    R_raw ε t (TauCeti.radialRetraction r_e w)
  have hR_lip_on : ∀ ε ∈ Set.Ioo 0 ε_anchor, ∀ t : ℝ,
      LipschitzOnWith (Real.toNNReal (α₀ / 8)) (R_raw ε t) (closedBall 0 r_e) := by
    intro ε hε t
    refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    have h_diff : R_raw ε t w₁ - R_raw ε t w₂ =
        e.symm ((X_H (p₀ + e w₁) - X_H (p₀ + e w₂) - fderiv ℝ X_H p₀ (e (w₁ - w₂))) +
          ε • (g t (p₀ + e w₁) - g t (p₀ + e w₂))) := by
      dsimp only [R_raw]
      rw [← map_sub]
      congr 1
      rw [map_sub e w₁ w₂, map_sub (fderiv ℝ X_H p₀), smul_sub]
      abel
    rw [h_diff]
    have hX_sub : ‖X_H (p₀ + e w₁) - X_H (p₀ + e w₂) - fderiv ℝ X_H p₀ (e (w₁ - w₂))‖ ≤
        M_H * Ne_norm ^ 2 * r_e * ‖w₁ - w₂‖ := by
      let ψ : (ℝ × ℝ) → (ℝ × ℝ) := fun w ↦ X_H (p₀ + e w) - fderiv ℝ X_H p₀ (e w)
      have hψ_mv :=
        (convex_closedBall (0 : ℝ × ℝ) r_e).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := ψ)
          (f' := fun z ↦ (fderiv ℝ X_H (p₀ + e z) - fderiv ℝ X_H p₀).comp
            (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
          (fun z hz ↦ by
            have hzV : p₀ + e z ∈ V := hUV (subset_closure (hr_e_U z hz))
            have h1 := (((hX_c2.differentiableOn (by norm_num) _ hzV).differentiableAt
              (hV_open.mem_nhds hzV)).hasFDerivAt.comp z
                ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.const_add p₀))
            have h2 :=
              (fderiv ℝ X_H p₀).hasFDerivAt.comp z (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt
            exact (h1.sub h2).hasFDerivWithinAt.congr_fderiv
              (ContinuousLinearMap.ext fun v ↦ by simp))
          (fun z hz ↦ by
            have hz_n : ‖z‖ ≤ r_e := mem_closedBall_zero_iff.1 hz
            have hl := (hMH_lip p₀ δ₀ hp₀_mem (p₀ + e z)
              (closedBall_subset_closedBall (by linarith) (hr_e_ball z hz))
              p₀ (mem_closedBall_self hδ₀.le)).2.2.2.2
            rw [add_sub_cancel_left] at hl
            calc ‖(fderiv ℝ X_H (p₀ + e z) - fderiv ℝ X_H p₀).comp
                  (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
                ≤ ‖fderiv ℝ X_H (p₀ + e z) - fderiv ℝ X_H p₀‖ * Ne_norm :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ (M_H * ‖e z‖) * Ne_norm :=
                  mul_le_mul_of_nonneg_right hl (norm_nonneg _)
              _ ≤ (M_H * (Ne_norm * r_e)) * Ne_norm :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm z).trans
                      (mul_le_mul_of_nonneg_left hz_n (norm_nonneg _))) hMH_pos.le)
                    (norm_nonneg _)
              _ = M_H * Ne_norm ^ 2 * r_e := by ring)
          hw₂ hw₁
      have hψ_eq : ψ w₁ - ψ w₂ =
          X_H (p₀ + e w₁) - X_H (p₀ + e w₂) - fderiv ℝ X_H p₀ (e (w₁ - w₂)) := by
        dsimp only [ψ]
        rw [map_sub, map_sub]
        abel
      rwa [hψ_eq] at hψ_mv
    have hg_sub : ‖ε • (g t (p₀ + e w₁) - g t (p₀ + e w₂))‖ ≤
        ε * M_g * Ne_norm * ‖w₁ - w₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg hε.1.le]
      have hS_conv := convex_closedBall p₀ (δ₀ / 2)
      have hUV_open : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV_open
      have hgl := hS_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := g t)
        (f' := fun y ↦ (fderiv ℝ (Function.uncurry g) (t, y)).comp
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
        (fun y hy ↦ by
          have hyU : y ∈ U := hp₀_mem (closedBall_subset_closedBall (by linarith) hy)
          have hyV : (t, y) ∈ Set.univ ×ˢ V := ⟨trivial, hUV (subset_closure hyU)⟩
          have hd := ((hg_smooth.differentiableOn (by norm_num) _ hyV).differentiableAt
            (hUV_open.mem_nhds hyV)).hasFDerivAt
          exact (hd.comp y (hasFDerivAt_prodMk_right t y)).hasFDerivWithinAt)
        (fun y hy ↦ by
          have hyU : y ∈ U := hp₀_mem (closedBall_subset_closedBall (by linarith) hy)
          calc ‖(fderiv ℝ (Function.uncurry g) (t, y)).comp
                (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))‖
              ≤ ‖fderiv ℝ (Function.uncurry g) (t, y)‖ * 1 :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (ℝ × ℝ))
                    (norm_nonneg _))
            _ ≤ M_g := by linarith [hg_d1 t y hyU])
        (hr_e_ball w₂ hw₂) (hr_e_ball w₁ hw₁)
      rw [add_sub_add_left_eq_sub, ← map_sub] at hgl
      calc ε * ‖g t (p₀ + e w₁) - g t (p₀ + e w₂)‖
          ≤ ε * (M_g * ‖e (w₁ - w₂)‖) := mul_le_mul_of_nonneg_left hgl hε.1.le
        _ ≤ ε * (M_g * (Ne_norm * ‖w₁ - w₂‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _) hMg) hε.1.le
        _ = ε * M_g * Ne_norm * ‖w₁ - w₂‖ := by ring
    have hcoef_le : Nes_norm * (M_H * Ne_norm ^ 2 * r_e + ε * M_g * Ne_norm) ≤ α₀ / 8 := by
      have hre_le : L₁ * r_e ≤ α₀ / 16 := by
        have h1 : r_e ≤ α₀ / (16 * L₁) := min_le_right _ _
        calc L₁ * r_e ≤ L₁ * (α₀ / (16 * L₁)) := mul_le_mul_of_nonneg_left h1 hL₁_pos.le
          _ = α₀ / 16 := by field_simp [hL₁_pos.ne']
      have hε_le : L₂ * ε ≤ α₀ / 16 := by
        have h1 : ε ≤ α₀ / (16 * L₂) := hε.2.le.trans (min_le_left _ _)
        calc L₂ * ε ≤ L₂ * (α₀ / (16 * L₂)) := mul_le_mul_of_nonneg_left h1 hL₂_pos.le
          _ = α₀ / 16 := by field_simp [hL₂_pos.ne']
      have hpart1 : Nes_norm * (M_H * Ne_norm ^ 2 * r_e) ≤ L₁ * r_e := by
        dsimp only [L₁]
        nlinarith [hr_e_pos]
      have hpart2 : Nes_norm * (ε * M_g * Ne_norm) ≤ L₂ * ε := by
        dsimp only [L₂]
        nlinarith [hε.1, norm_nonneg (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
          norm_nonneg (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))]
      linarith
    calc ‖e.symm ((X_H (p₀ + e w₁) - X_H (p₀ + e w₂) - fderiv ℝ X_H p₀ (e (w₁ - w₂))) +
            ε • (g t (p₀ + e w₁) - g t (p₀ + e w₂)))‖
        ≤ Nes_norm * ‖(X_H (p₀ + e w₁) - X_H (p₀ + e w₂) - fderiv ℝ X_H p₀ (e (w₁ - w₂))) +
            ε • (g t (p₀ + e w₁) - g t (p₀ + e w₂))‖ :=
          (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
      _ ≤ Nes_norm * (M_H * Ne_norm ^ 2 * r_e * ‖w₁ - w₂‖ + ε * M_g * Ne_norm * ‖w₁ - w₂‖) :=
          mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add hX_sub hg_sub)) (norm_nonneg _)
      _ = Nes_norm * (M_H * Ne_norm ^ 2 * r_e + ε * M_g * Ne_norm) * ‖w₁ - w₂‖ := by ring
      _ ≤ (α₀ / 8) * ‖w₁ - w₂‖ :=
          mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _)
  have hR_cut_cont_bd : ∀ ε ∈ Set.Ioo 0 ε_anchor, ∀ w : ℝ →ᵇ (ℝ × ℝ),
      Continuous (fun t ↦ R_cut ε t (w t)) ∧
        ∀ t : ℝ, ‖R_cut ε t (w t)‖ ≤ Nes_norm * M_g * ε + (α₀ / 4) * r_e := by
    intro ε hε w
    have hcont_raw : Continuous (fun t : ℝ ↦ R_raw ε t (TauCeti.radialRetraction r_e (w t))) := by
      have hret_cont : Continuous (fun t : ℝ ↦ TauCeti.radialRetraction r_e (w t)) :=
        (TauCeti.lipschitzWith_radialRetraction hr_e_pos.le).continuous.comp w.continuous
      let z : ℝ → ℝ × ℝ := fun t ↦ p₀ + e (TauCeti.radialRetraction r_e (w t))
      have hz_cont : Continuous z :=
        continuous_const.add ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).continuous.comp hret_cont)
      have hz_V : ∀ t : ℝ, z t ∈ V := fun t ↦
        hUV (subset_closure
          (hr_e_U _ (TauCeti.radialRetraction_mem_closedBall hr_e_pos.le (w t))))
      have hX_z : Continuous (fun t ↦ X_H (z t)) :=
        hX_c2.continuousOn.comp_continuous hz_cont hz_V
      have hg_z : Continuous (fun t ↦ g t (z t)) :=
        hg_smooth.continuousOn.comp_continuous (continuous_id.prodMk hz_cont)
          (fun t ↦ ⟨trivial, hz_V t⟩)
      have hlin_z : Continuous (fun t ↦
          fderiv ℝ X_H p₀ (e (TauCeti.radialRetraction r_e (w t)))) :=
        (fderiv ℝ X_H p₀).continuous.comp
          ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).continuous.comp hret_cont)
      exact (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).continuous.comp
        (((hX_z.sub continuous_const).sub hlin_z).add (hg_z.const_smul ε))
    refine ⟨hcont_raw, fun t ↦ ?_⟩
    have hr0 : TauCeti.radialRetraction r_e (0 : ℝ × ℝ) = 0 :=
      TauCeti.radialRetraction_of_norm_eq_zero norm_zero
    have hdist0 : ‖R_cut ε t (w t) - R_cut ε t 0‖ ≤ (α₀ / 4) * r_e := by
      have hmem_ret : TauCeti.radialRetraction r_e (w t) ∈ closedBall (0 : ℝ × ℝ) r_e :=
        TauCeti.radialRetraction_mem_closedBall hr_e_pos.le (w t)
      have hmem_0 : (0 : ℝ × ℝ) ∈ closedBall (0 : ℝ × ℝ) r_e := mem_closedBall_self hr_e_pos.le
      have h1 : ‖R_raw ε t (TauCeti.radialRetraction r_e (w t)) - R_raw ε t 0‖ ≤
          (Real.toNNReal (α₀ / 8) : ℝ) * ‖TauCeti.radialRetraction r_e (w t) - 0‖ := by
        simpa [dist_eq_norm] using (hR_lip_on ε hε t).dist_le_mul _ hmem_ret 0 hmem_0
      have hcut0 : R_cut ε t 0 = R_raw ε t 0 := by
        dsimp only [R_cut]
        rw [hr0]
      change ‖R_raw ε t (TauCeti.radialRetraction r_e (w t)) - R_cut ε t 0‖ ≤ _
      rw [hcut0]
      have hnorm_ret : ‖TauCeti.radialRetraction r_e (w t) - 0‖ ≤ r_e := by
        rw [sub_zero, TauCeti.norm_radialRetraction hr_e_pos.le]
        exact min_le_right _ _
      rw [Real.coe_toNNReal _ (by positivity)] at h1
      calc ‖R_raw ε t (TauCeti.radialRetraction r_e (w t)) - R_raw ε t 0‖
          ≤ (α₀ / 8) * r_e :=
            h1.trans (mul_le_mul_of_nonneg_left hnorm_ret (by positivity))
        _ ≤ (α₀ / 4) * r_e := by linarith [mul_pos hα₀_pos hr_e_pos]
    have h0_bd : ‖R_cut ε t 0‖ ≤ Nes_norm * M_g * ε := by
      have hp₀U : p₀ ∈ U := hp₀_mem (mem_closedBall_self hδ₀.le)
      dsimp only [R_cut, R_raw]
      rw [hr0, map_zero, add_zero, sub_self, map_zero, sub_zero,
        zero_add, map_smul, norm_smul, Real.norm_of_nonneg hε.1.le]
      calc ε * ‖e.symm (g t p₀)‖ ≤ ε * (Nes_norm * ‖g t p₀‖) :=
            mul_le_mul_of_nonneg_left ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _) hε.1.le
        _ ≤ ε * (Nes_norm * M_g) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hg_bd t p₀ hp₀U) (norm_nonneg _)) hε.1.le
        _ = Nes_norm * M_g * ε := by ring
    calc ‖R_cut ε t (w t)‖ ≤ ‖R_cut ε t 0‖ + ‖R_cut ε t (w t) - R_cut ε t 0‖ :=
          norm_le_insert' _ _
      _ ≤ Nes_norm * M_g * ε + (α₀ / 4) * r_e := add_le_add h0_bd hdist0
  let hs_A := fun (t : ℝ) (ht : 0 ≤ t) (v : ℝ × ℝ) ↦
    norm_exp_diagSaddleCLM_stable_le hlam₁ hlam₂ ht v
  let hu_A := fun (t : ℝ) (ht : t ≤ 0) (v : ℝ × ℝ) ↦
    norm_exp_diagSaddleCLM_unstable_le hlam₁ hlam₂ ht v
  let T_op : ∀ ε : ℝ, ε ∈ Set.Ioo 0 ε_anchor →
      (ℝ →ᵇ (ℝ × ℝ)) → (ℝ →ᵇ (ℝ × ℝ)) := fun ε hε w ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (ContinuousLinearMap.greenIntegral A P (fun t ↦ R_cut ε t (w t)))
      (ContinuousLinearMap.continuous_greenIntegral hs_A hu_A hα_nn_pos
        (hR_cut_cont_bd ε hε w).1 (hR_cut_cont_bd ε hε w).2)
      ((2 * (1 : ℝ) / α₀) * (Nes_norm * M_g * ε + (α₀ / 4) * r_e))
      (fun t ↦ by
        have hM_nn : 0 ≤ Nes_norm * M_g * ε + (α₀ / 4) * r_e :=
          add_nonneg (mul_nonneg (mul_nonneg hNes_nn hMg) hε.1.le) (by positivity)
        have h := norm_greenIntegral_pointwise_le hs_A hu_A hα_nn_pos hM_nn
          (hR_cut_cont_bd ε hε w).2 t
        have hα_coe : (α_nn : ℝ) = α₀ := Real.coe_toNNReal _ hα₀_pos.le
        rw [NNReal.coe_one, hα_coe] at h
        exact h)
  have hT_con : ∀ ε (hε : ε ∈ Set.Ioo 0 ε_anchor), ContractingWith (1 / 2 : ℝ≥0) (T_op ε hε) := by
    intro ε hε
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine (BoundedContinuousFunction.norm_le
      (mul_nonneg (by norm_num) (norm_nonneg _))).2 fun t ↦ ?_
    change ‖ContinuousLinearMap.greenIntegral A P (fun τ ↦ R_cut ε τ (w₁ τ)) t -
      ContinuousLinearMap.greenIntegral A P (fun τ ↦ R_cut ε τ (w₂ τ)) t‖ ≤ _
    rw [← ContinuousLinearMap.greenIntegral_sub hs_A hu_A hα_nn_pos
      (hR_cut_cont_bd ε hε w₁).1 (hR_cut_cont_bd ε hε w₁).2
      (hR_cut_cont_bd ε hε w₂).1 (hR_cut_cont_bd ε hε w₂).2 t]
    have hpt : ∀ s : ℝ, ‖(fun τ ↦ R_cut ε τ (w₁ τ) - R_cut ε τ (w₂ τ)) s‖ ≤
        (α₀ / 4) * ‖w₁ - w₂‖ := by
      intro s
      have hlip_cut := (hR_lip_on ε hε s).comp_radialRetraction hr_e_pos.le
      have h1 : ‖R_cut ε s (w₁ s) - R_cut ε s (w₂ s)‖ ≤
          ((Real.toNNReal (α₀ / 8) * 2 : ℝ≥0) : ℝ) * ‖w₁ s - w₂ s‖ := by
        simpa [dist_eq_norm] using hlip_cut.dist_le_mul (w₁ s) (w₂ s)
      have h2 : ‖w₁ s - w₂ s‖ ≤ ‖w₁ - w₂‖ := BoundedContinuousFunction.norm_coe_le_norm (w₁ - w₂) s
      calc ‖R_cut ε s (w₁ s) - R_cut ε s (w₂ s)‖
          ≤ (α₀ / 4) * ‖w₁ s - w₂ s‖ := by
            refine h1.trans_eq ?_
            rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (by positivity)]
            ring
        _ ≤ (α₀ / 4) * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hgr := norm_greenIntegral_pointwise_le hs_A hu_A hα_nn_pos (by positivity) hpt t
    rw [NNReal.coe_one, Real.coe_toNNReal _ hα₀_pos.le] at hgr
    exact hgr.trans_eq (by
      field_simp [hα₀_pos.ne']
      ring)
  classical
  let γ_ε : ℝ → ℝ → ℝ × ℝ := fun ε t ↦
    if hε : ε ∈ Set.Ioo 0 ε_anchor then
      p₀ + e ((ContractingWith.fixedPoint _ (hT_con ε hε)) t)
    else p₀
  let C_γ0 : ℝ := Ne_norm * C_w + 1
  let C_γ1 : ℝ := M_H * C_γ0 + M_g + 1
  let C_γ2 : ℝ := M_H * C_γ1 + (ε_anchor + 1) * M_g * (1 + C_γ1) + 1
  let C_γH : ℝ := M_H * C_γ0 ^ 2 + M_H * C_γ0 * M_g + 1
  let C_γ : ℝ := max C_γ0 (max C_γ1 (max C_γ2 C_γH))
  have hCγ_pos : 0 < C_γ := by
    have h0 : 0 < C_γ0 := by positivity
    exact lt_of_lt_of_le h0 (le_max_left _ _)
  refine ⟨ε_anchor, hε_anchor_pos, r₀_max, hr₀_max_pos, C_γ, hCγ_pos, γ_ε,
    min_le_left _ _, fun ε hε ↦ ?_⟩
  let w_ε := ContractingWith.fixedPoint _ (hT_con ε hε)
  have hε_nn : 0 ≤ ε := hε.1.le
  have hγ_eq : γ_ε ε = fun t ↦ p₀ + e (w_ε t) := by
    funext t
    simp only [γ_ε, hε, ↓reduceDIte]
    rfl
  have hw_fix : T_op ε hε w_ε = w_ε := (hT_con ε hε).fixedPoint_isFixedPt
  have hT0_norm : ‖T_op ε hε 0‖ ≤ (C_w / 2) * ε := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t ↦ ?_
    change ‖ContinuousLinearMap.greenIntegral A P (fun s ↦ R_cut ε s 0) t‖ ≤ _
    have h0_pt : ∀ s : ℝ, ‖R_cut ε s 0‖ ≤ Nes_norm * M_g * ε := by
      intro s
      have hp₀U : p₀ ∈ U := hp₀_mem (mem_closedBall_self hδ₀.le)
      have hr0 : TauCeti.radialRetraction r_e (0 : ℝ × ℝ) = 0 :=
        TauCeti.radialRetraction_of_norm_eq_zero norm_zero
      dsimp only [R_cut, R_raw]
      rw [hr0, map_zero, add_zero, sub_self, map_zero, sub_zero,
        zero_add, map_smul, norm_smul, Real.norm_of_nonneg hε.1.le]
      calc ε * ‖e.symm (g s p₀)‖ ≤ ε * (Nes_norm * ‖g s p₀‖) :=
            mul_le_mul_of_nonneg_left ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _) hε.1.le
        _ ≤ ε * (Nes_norm * M_g) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hg_bd s p₀ hp₀U) (norm_nonneg _)) hε.1.le
        _ = Nes_norm * M_g * ε := by ring
    have h0_nn : 0 ≤ Nes_norm * M_g * ε := mul_nonneg (mul_nonneg hNes_nn hMg) hε_nn
    have hgr := norm_greenIntegral_pointwise_le hs_A hu_A hα_nn_pos h0_nn h0_pt t
    have hα_coe : (α_nn : ℝ) = α₀ := Real.coe_toNNReal _ hα₀_pos.le
    rw [NNReal.coe_one, hα_coe] at hgr
    refine hgr.trans ?_
    dsimp only [C_w]
    have hle1 : Nes_norm ≤ Nes_norm + 1 := le_add_of_nonneg_right zero_le_one
    have hle2 : M_g ≤ M_g + 1 := le_add_of_nonneg_right zero_le_one
    calc (2 * 1 / α₀) * (Nes_norm * M_g * ε)
        ≤ (2 * 1 / α₀) * ((Nes_norm + 1) * (M_g + 1) * ε) := by gcongr
      _ = (4 / α₀ * (Nes_norm + 1) * (M_g + 1) / 2) * ε := by ring
  have hw_norm : ‖w_ε‖ ≤ C_w * ε := by
    have htri : ‖w_ε‖ ≤ (1 / 2 : ℝ) * ‖w_ε‖ + (C_w / 2) * ε := by
      have hstep : ‖T_op ε hε w_ε - T_op ε hε 0‖ ≤ (1 / 2 : ℝ) * ‖w_ε‖ := by
        simpa [dist_eq_norm] using (hT_con ε hε).2.dist_le_mul w_ε 0
      calc ‖w_ε‖ = ‖(T_op ε hε w_ε - T_op ε hε 0) + T_op ε hε 0‖ := by
            conv_lhs => rw [← hw_fix]
            congr 1
            abel
        _ ≤ ‖T_op ε hε w_ε - T_op ε hε 0‖ + ‖T_op ε hε 0‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖w_ε‖ + (C_w / 2) * ε := add_le_add hstep hT0_norm
    linarith
  have hw_le_re : ∀ t : ℝ, ‖w_ε t‖ ≤ r_e := by
    intro t
    have h1 : C_w * ε ≤ r_e / 2 := by
      have hlt : ε < r_e / (2 * C_w) := hε.2.trans_le (min_le_right _ _)
      calc C_w * ε ≤ C_w * (r_e / (2 * C_w)) := mul_le_mul_of_nonneg_left hlt.le hCw_pos.le
        _ = r_e / 2 := by field_simp [hCw_pos.ne']
    exact ((BoundedContinuousFunction.norm_coe_le_norm w_ε t).trans hw_norm).trans
      (h1.trans (by linarith))
  have hw_deriv : ∀ t : ℝ, HasDerivAt w_ε (A (w_ε t) + R_raw ε t (w_ε t)) t := by
    intro t
    have hfun : (w_ε : ℝ → ℝ × ℝ) =
        ContinuousLinearMap.greenIntegral A P (fun s ↦ R_cut ε s (w_ε s)) := by
      funext s
      exact congrArg (fun u : ℝ →ᵇ (ℝ × ℝ) ↦ u s) hw_fix.symm
    have hd := ContinuousLinearMap.hasDerivAt_greenIntegral hs_A hu_A hα_nn_pos
      (hR_cut_cont_bd ε hε w_ε).1 (hR_cut_cont_bd ε hε w_ε).2 t
    rw [← hfun] at hd
    have hcut_eq : R_cut ε t (w_ε t) = R_raw ε t (w_ε t) := by
      dsimp only [R_cut]
      rw [TauCeti.radialRetraction_of_norm_le (hw_le_re t)]
    rwa [hcut_eq] at hd
  have hγ_sol : ∀ t : ℝ, HasDerivAt (γ_ε ε) (X_H (γ_ε ε t) + ε • g t (γ_ε ε t)) t := by
    intro t
    rw [hγ_eq]
    have hd := ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      (hw_deriv t)).const_add p₀
    refine hd.congr_deriv ?_
    rw [map_add]
    simp only [ContinuousLinearEquiv.coe_coe]
    dsimp only [R_raw, X_H] at hX_p₀ hconj ⊢
    rw [ContinuousLinearEquiv.apply_symm_apply, hX_p₀, sub_zero,
      show e (A (w_ε t)) = fderiv ℝ X_H p₀ (e (w_ε t)) from (hconj (w_ε t)).symm]
    abel
  have hγ_bd0 : ∀ t : ℝ, ‖γ_ε ε t - p₀‖ ≤ C_γ0 * ε := by
    intro t
    rw [hγ_eq, add_sub_cancel_left]
    have hle : Ne_norm * C_w ≤ C_γ0 := by
      dsimp only [C_γ0]
      linarith
    calc ‖e (w_ε t)‖ ≤ Ne_norm * ‖w_ε t‖ := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
      _ ≤ Ne_norm * (C_w * ε) :=
          mul_le_mul_of_nonneg_left
            ((BoundedContinuousFunction.norm_coe_le_norm w_ε t).trans hw_norm) hNe_nn
      _ = (Ne_norm * C_w) * ε := by ring
      _ ≤ C_γ0 * ε := mul_le_mul_of_nonneg_right hle hε_nn
  have hγ_bd : ∀ t : ℝ, ‖γ_ε ε t - p₀‖ ≤ C_γ * ε := fun t ↦
    (hγ_bd0 t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)
  have hγ_mem_ball : ∀ t : ℝ, γ_ε ε t ∈ closedBall p₀ (δ₀ / 2) := by
    intro t
    rw [hγ_eq]
    exact hr_e_ball (w_ε t) (mem_closedBall_zero_iff.2 (hw_le_re t))
  have hγ_U : ∀ t : ℝ, γ_ε ε t ∈ U := fun t ↦
    hp₀_mem (closedBall_subset_closedBall (by linarith) (hγ_mem_ball t))
  have hγ_V : ∀ t : ℝ, γ_ε ε t ∈ V := fun t ↦ hUV (subset_closure (hγ_U t))
  have hγ_saddle : ∀ r₀ : ℝ, r₀ ≤ r₀_max → C_γ * ε ≤ r₀ →
      IsPerturbedHyperbolicSaddle X_H g p₀ r₀ C_γ ε (γ_ε ε) := by
    intro r₀ hr₀_le hCε_le
    refine (isPerturbedHyperbolicSaddle_iff _ _ _ _ _ _ _).2
      ⟨hγ_sol, hγ_bd, fun t ↦ (hγ_bd t).trans hCε_le, fun ψ hψ_sol hψ_bd ↦ ?_⟩
    let w_ψ_fun : ℝ → ℝ × ℝ := fun t ↦ e.symm (ψ t - p₀)
    have hw_ψ_re : ∀ t : ℝ, ‖w_ψ_fun t‖ ≤ r_e := by
      intro t
      have hr₀_re : r₀ ≤ r_e / (Nes_norm + 1) := hr₀_le.trans (min_le_right _ _)
      have hle_nes : Nes_norm ≤ Nes_norm + 1 := le_add_of_nonneg_right zero_le_one
      calc ‖e.symm (ψ t - p₀)‖ ≤ Nes_norm * ‖ψ t - p₀‖ :=
            (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
        _ ≤ (Nes_norm + 1) * r₀ :=
            mul_le_mul hle_nes (hψ_bd t) (norm_nonneg _) (by positivity)
        _ ≤ (Nes_norm + 1) * (r_e / (Nes_norm + 1)) :=
            mul_le_mul_of_nonneg_left hr₀_re (by positivity)
        _ = r_e := mul_div_cancel₀ _ (by positivity)
    have hw_ψ_cont : Continuous w_ψ_fun :=
      (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).continuous.comp
        ((continuous_iff_continuousAt.2 fun t ↦ (hψ_sol t).continuousAt).sub continuous_const)
    let w_ψ : ℝ →ᵇ (ℝ × ℝ) :=
      BoundedContinuousFunction.ofNormedAddCommGroup w_ψ_fun hw_ψ_cont r_e hw_ψ_re
    have hw_ψ_deriv : ∀ t : ℝ, HasDerivAt w_ψ_fun (A (w_ψ_fun t) + R_cut ε t (w_ψ t)) t := by
      intro t
      have hd := (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
        ((hψ_sol t).sub_const p₀)
      refine hd.congr_deriv ?_
      have hcut_eq : R_cut ε t (w_ψ t) = R_raw ε t (w_ψ_fun t) := by
        change R_raw ε t (TauCeti.radialRetraction r_e (w_ψ_fun t)) = R_raw ε t (w_ψ_fun t)
        rw [TauCeti.radialRetraction_of_norm_le (hw_ψ_re t)]
      rw [hcut_eq]
      simp only [ContinuousLinearEquiv.coe_coe]
      dsimp only [R_raw, X_H] at hX_p₀ hconj ⊢
      have he_w : p₀ + e (w_ψ_fun t) = ψ t := by simp [w_ψ_fun]
      have he_A : e.symm (fderiv ℝ X_H p₀ (e (w_ψ_fun t))) = A (w_ψ_fun t) := by
        rw [hconj (w_ψ_fun t), ContinuousLinearEquiv.symm_apply_apply]
        rfl
      rw [he_w, hX_p₀, sub_zero, map_add e.symm, map_add e.symm, map_sub e.symm, he_A]
      abel
    have hw_ψ_fix : T_op ε hε w_ψ = w_ψ := by
      refine BoundedContinuousFunction.ext fun t ↦ ?_
      change ContinuousLinearMap.greenIntegral A P (fun s ↦ R_cut ε s (w_ψ s)) t = w_ψ_fun t
      exact (eq_greenIntegral_of_bounded_solution hs_A hu_A hα_nn_pos
        (commute_diagSaddleCLM_diagStableProj lam₁ lam₂)
        (hR_cut_cont_bd ε hε w_ψ).1 (hR_cut_cont_bd ε hε w_ψ).2 hw_ψ_deriv hw_ψ_re t).symm
    have hw_eq : w_ψ = w_ε := (hT_con ε hε).fixedPoint_unique hw_ψ_fix
    funext t
    have ht_eq := congrArg (fun u : ℝ →ᵇ (ℝ × ℝ) ↦ p₀ + e (u t)) hw_eq
    change p₀ + e (w_ψ_fun t) = p₀ + e (w_ε t) at ht_eq
    rw [hγ_eq]
    simpa [w_ψ_fun] using ht_eq
  have hγ_d1_bd : ∀ t : ℝ, ‖X_H (γ_ε ε t) + ε • g t (γ_ε ε t)‖ ≤ C_γ1 * ε := by
    intro t
    have hl := (hMH_lip p₀ δ₀ hp₀_mem (γ_ε ε t)
      (closedBall_subset_closedBall (by linarith) (hγ_mem_ball t))
      p₀ (mem_closedBall_self hδ₀.le)).2.2.2.1
    dsimp only [X_H] at hX_p₀ hl ⊢
    rw [hX_p₀, sub_zero] at hl
    have hX_bd : ‖X_H (γ_ε ε t)‖ ≤ M_H * C_γ0 * ε :=
      hl.trans ((mul_le_mul_of_nonneg_left (hγ_bd0 t) hMH_pos.le).trans_eq (by ring))
    have hg_t : ‖ε • g t (γ_ε ε t)‖ ≤ M_g * ε := by
      rw [norm_smul, Real.norm_of_nonneg hε.1.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg_bd t _ (hγ_U t)) hε.1.le
    have hle_c1 : M_H * C_γ0 + M_g ≤ C_γ1 := by
      dsimp only [C_γ1]
      linarith
    calc ‖X_H (γ_ε ε t) + ε • g t (γ_ε ε t)‖
        ≤ ‖X_H (γ_ε ε t)‖ + ‖ε • g t (γ_ε ε t)‖ := norm_add_le _ _
      _ ≤ M_H * C_γ0 * ε + M_g * ε := add_le_add hX_bd hg_t
      _ = (M_H * C_γ0 + M_g) * ε := by ring
      _ ≤ C_γ1 * ε := mul_le_mul_of_nonneg_right hle_c1 hε_nn
  let v_γ : ℝ → ℝ × ℝ := fun t ↦ X_H (γ_ε ε t) + ε • g t (γ_ε ε t)
  let γ₂ : ℝ → ℝ × ℝ := fun t ↦
    fderiv ℝ X_H (γ_ε ε t) (v_γ t) +
      ε • fderiv ℝ (Function.uncurry g) (t, γ_ε ε t) (1, v_γ t)
  have hγ₂_deriv : ∀ t : ℝ, HasDerivAt v_γ (γ₂ t) t := by
    intro t
    have hdX : HasDerivAt (fun s ↦ X_H (γ_ε ε s)) (fderiv ℝ X_H (γ_ε ε t) (v_γ t)) t :=
      (((hX_c2.differentiableOn (by norm_num) _ (hγ_V t)).differentiableAt
        (hV_open.mem_nhds (hγ_V t))).hasFDerivAt).comp_hasDerivAt t (hγ_sol t)
    have hUV_open : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV_open
    have hdg : HasDerivAt (fun s ↦ g s (γ_ε ε s))
        (fderiv ℝ (Function.uncurry g) (t, γ_ε ε t) (1, v_γ t)) t := by
      simpa [Function.comp_def, v_γ] using
        (((hg_smooth.differentiableOn (by norm_num) (t, γ_ε ε t) ⟨trivial, hγ_V t⟩).differentiableAt
          (hUV_open.mem_nhds ⟨trivial, hγ_V t⟩)).hasFDerivAt).comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hγ_sol t))
    exact hdX.add (hdg.const_smul ε)
  have hCγ1_pos : 0 < C_γ1 := by
    dsimp only [C_γ1]
    positivity
  have hγ₂_bd : ∀ t : ℝ, ‖γ₂ t‖ ≤ C_γ2 * ε := by
    intro t
    have h1 : ‖fderiv ℝ X_H (γ_ε ε t) (v_γ t)‖ ≤ M_H * C_γ1 * ε := by
      calc ‖fderiv ℝ X_H (γ_ε ε t) (v_γ t)‖
          ≤ ‖fderiv ℝ X_H (γ_ε ε t)‖ * ‖v_γ t‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_H * (C_γ1 * ε) :=
            mul_le_mul (hMH_bd _ (subset_closure (hγ_U t))).2.2.2.2.2.1 (hγ_d1_bd t)
              (norm_nonneg _) hMH_pos.le
        _ = M_H * C_γ1 * ε := by ring
    have h2 : ‖ε • fderiv ℝ (Function.uncurry g) (t, γ_ε ε t) (1, v_γ t)‖ ≤
        (ε_anchor + 1) * M_g * (1 + C_γ1) * ε := by
      rw [norm_smul, Real.norm_of_nonneg hε.1.le]
      have hp_norm : ‖((1 : ℝ), v_γ t)‖ ≤ 1 + C_γ1 * ε_anchor := by
        rw [Prod.norm_def, Real.norm_eq_abs, abs_one]
        have hv_bd : ‖v_γ t‖ ≤ C_γ1 * ε_anchor :=
          (hγ_d1_bd t).trans (mul_le_mul_of_nonneg_left hε.2.le hCγ1_pos.le)
        exact max_le (le_add_of_nonneg_right (by positivity))
          (hv_bd.trans (le_add_of_nonneg_left zero_le_one))
      have hfd_bd : ‖fderiv ℝ (Function.uncurry g) (t, γ_ε ε t) (1, v_γ t)‖ ≤
          M_g * (1 + C_γ1 * ε_anchor) :=
        ((fderiv ℝ (Function.uncurry g) (t, γ_ε ε t)).le_opNorm _).trans
          (mul_le_mul (hg_d1 t _ (hγ_U t)) hp_norm (norm_nonneg _) hMg)
      have h_lin : 1 + C_γ1 * ε_anchor ≤ (ε_anchor + 1) * (1 + C_γ1) := by
        have h_id : (ε_anchor + 1) * (1 + C_γ1) - (1 + C_γ1 * ε_anchor) = ε_anchor + C_γ1 := by
          ring
        linarith [hε_anchor_pos, hCγ1_pos]
      calc ε * ‖fderiv ℝ (Function.uncurry g) (t, γ_ε ε t) (1, v_γ t)‖
          ≤ ε * (M_g * (1 + C_γ1 * ε_anchor)) := mul_le_mul_of_nonneg_left hfd_bd hε_nn
        _ ≤ ε * (M_g * ((ε_anchor + 1) * (1 + C_γ1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_lin hMg) hε_nn
        _ = (ε_anchor + 1) * M_g * (1 + C_γ1) * ε := by ring
    have hle_c2 : M_H * C_γ1 + (ε_anchor + 1) * M_g * (1 + C_γ1) ≤ C_γ2 := by
      dsimp only [C_γ2]
      linarith
    calc ‖γ₂ t‖ ≤ ‖fderiv ℝ X_H (γ_ε ε t) (v_γ t)‖ +
          ‖ε • fderiv ℝ (Function.uncurry g) (t, γ_ε ε t) (1, v_γ t)‖ := norm_add_le _ _
      _ ≤ M_H * C_γ1 * ε + (ε_anchor + 1) * M_g * (1 + C_γ1) * ε := add_le_add h1 h2
      _ = (M_H * C_γ1 + (ε_anchor + 1) * M_g * (1 + C_γ1)) * ε := by ring
      _ ≤ C_γ2 * ε := mul_le_mul_of_nonneg_right hle_c2 hε_nn
  have hCγ0_pos : 0 < C_γ0 := by
    dsimp only [C_γ0]
    positivity
  have hH_diff_bd : ∀ t : ℝ, |H (γ_ε ε t) - H p₀| ≤ C_γ * ε ^ 2 := by
    intro t
    have hsq := norm_image_sub_fderiv_le_sq (f := H) (f' := fderiv ℝ H)
      (x₀ := p₀) (R := δ₀ / 2) (L := M_H) hMH_pos.le
      (fun z hz ↦ by
        have hzV : z ∈ V := hUV (subset_closure
          (hp₀_mem (closedBall_subset_closedBall (by linarith) hz)))
        exact ((hH.differentiableOn (by norm_num) z hzV).differentiableAt
          (hV_open.mem_nhds hzV)).hasFDerivAt)
      (fun z hz ↦ (hMH_lip p₀ δ₀ hp₀_mem z
        (closedBall_subset_closedBall (by linarith) hz)
        p₀ (mem_closedBall_self hδ₀.le)).2.1)
      (hγ_mem_ball t)
    rw [hfd_p₀, zero_apply, sub_zero, Real.norm_eq_abs] at hsq
    have hle_ch1 : M_H * C_γ0 ^ 2 ≤ C_γH := by
      dsimp only [C_γH]
      linarith [mul_nonneg (mul_nonneg hMH_pos.le hCγ0_pos.le) hMg]
    have h1 : M_H * ‖γ_ε ε t - p₀‖ ^ 2 ≤ C_γH * ε ^ 2 := by
      have hbd_sq : ‖γ_ε ε t - p₀‖ ^ 2 ≤ (C_γ0 * ε) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hγ_bd0 t) 2
      calc M_H * ‖γ_ε ε t - p₀‖ ^ 2 ≤ M_H * (C_γ0 * ε) ^ 2 :=
            mul_le_mul_of_nonneg_left hbd_sq hMH_pos.le
        _ = (M_H * C_γ0 ^ 2) * ε ^ 2 := by ring
        _ ≤ C_γH * ε ^ 2 := mul_le_mul_of_nonneg_right hle_ch1 (sq_nonneg ε)
    exact (hsq.trans h1).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (sq_nonneg ε))
  have hH_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ H (γ_ε ε s))
      (ε * fderiv ℝ H (γ_ε ε t) (g t (γ_ε ε t))) t ∧
      |ε * fderiv ℝ H (γ_ε ε t) (g t (γ_ε ε t))| ≤ C_γ * ε ^ 2 := by
    intro t
    have hdH_at : HasFDerivAt H (fderiv ℝ H (γ_ε ε t)) (γ_ε ε t) :=
      ((hH.differentiableOn (by norm_num) _ (hγ_V t)).differentiableAt
        (hV_open.mem_nhds (hγ_V t))).hasFDerivAt
    have hd := (hdH_at.comp_hasDerivAt t (hγ_sol t)).congr_deriv (by
      rw [map_add, TauCeti.SymplecticForm.fderiv_apply_hamiltonianVectorField, zero_add,
        map_smul, smul_eq_mul])
    refine ⟨hd, ?_⟩
    have hdH_norm : ‖fderiv ℝ H (γ_ε ε t)‖ ≤ M_H * C_γ0 * ε := by
      have hl := (hMH_lip p₀ δ₀ hp₀_mem (γ_ε ε t)
        (closedBall_subset_closedBall (by linarith) (hγ_mem_ball t))
        p₀ (mem_closedBall_self hδ₀.le)).2.1
      rw [hfd_p₀, sub_zero] at hl
      exact hl.trans ((mul_le_mul_of_nonneg_left (hγ_bd0 t) hMH_pos.le).trans_eq (by ring))
    have hval : |fderiv ℝ H (γ_ε ε t) (g t (γ_ε ε t))| ≤ M_H * C_γ0 * M_g * ε := by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ H (γ_ε ε t) (g t (γ_ε ε t))‖
          ≤ ‖fderiv ℝ H (γ_ε ε t)‖ * ‖g t (γ_ε ε t)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M_H * C_γ0 * ε) * M_g :=
            mul_le_mul hdH_norm (hg_bd t _ (hγ_U t)) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hMH_pos.le hCγ0_pos.le) hε_nn)
        _ = M_H * C_γ0 * M_g * ε := by ring
    have hle_ch2 : M_H * C_γ0 * M_g ≤ C_γH := by
      dsimp only [C_γH]
      linarith [mul_nonneg hMH_pos.le (sq_nonneg C_γ0)]
    rw [abs_mul, abs_of_pos hε.1]
    calc ε * |fderiv ℝ H (γ_ε ε t) (g t (γ_ε ε t))|
        ≤ ε * (M_H * C_γ0 * M_g * ε) := mul_le_mul_of_nonneg_left hval hε_nn
      _ = (M_H * C_γ0 * M_g) * ε ^ 2 := by ring
      _ ≤ C_γH * ε ^ 2 := mul_le_mul_of_nonneg_right hle_ch2 (sq_nonneg ε)
      _ ≤ C_γ * ε ^ 2 :=
          mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (sq_nonneg ε)
  refine ⟨hγ_sol, hγ_bd, hγ_saddle, fun t ↦ (hγ_d1_bd t).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε.1.le),
    ⟨γ₂, hγ₂_deriv, fun t ↦ (hγ₂_bd t).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hε.1.le)⟩,
    hH_diff_bd, hH_deriv⟩

end PerturbedSaddleAnchor

end Dynamics
