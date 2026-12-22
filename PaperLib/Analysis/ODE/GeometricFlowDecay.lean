/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Affine Differential Inequalities, Spectral Energy Decay, and Eigenmode Convergence

Under standard Lean axioms, comparison, decay, and convergence theorems for differential
inequalities arising in
geometric flows and dissipative evolution equations:

1. **Affine exponential comparison (`AffineComparison`)**:
   - classical differentiable comparison `ODE.affine_ode_upper_bound` for `A'(t) ≤ C - α A(t)`;
   - normalized area-ratio bounds `ODE.normalized_ricci_area_bound` and
     `ODE.normalized_ricci_area_bound_of_gap`;
   - strict rigidity drop `ODE.strict_damped_ode_drop` for `A'(t) ≤ C - (1 + δ) A(t)`;
   - finite-epoch piecewise / surgery propagation `ODE.piecewise_affine_ode_upper_bound` and
     `ODE.piecewise_affine_ode_upper_bound_of_deriv` across non-increasing left jumps;
   - weak absolutely continuous and Lipschitz almost-everywhere extensions
     `ODE.affine_ode_upper_bound_ac` and `ODE.affine_ode_upper_bound_ae`.
2. **Super-exponential spectral energy decay & Banach eigenmode convergence (`SpectralDecay`)**:
   - quantitative weighted decay `ODE.spectral_energy_decay_bound_of_rate` and
     `ODE.spectral_energy_decay_bound`, together with asymptotic vanishing
     `ODE.tendsto_exp_mul_spectral_energy` for `E'(t) ≤ -2(1 + δ) E(t) + K exp (-β t)` (`β > 2`);
   - pairwise increment estimate `ODE.norm_exp_smul_sub_le_of_hasDerivAt_add_le` and Banach-space
     eigenmode convergence with explicit rate `ODE.exists_limit_exp_smul_of_hasDerivAt_add_le`
     and `ODE.exists_limit_exp_smul_of_deriv_add_le` for `‖v'(t) + v(t)‖ ≤ K exp (-α t)` (`α > 1`).
3. **Coupled area-drop inequality (`AreaDrop`)**:
   - quantitative positive-time drop `ODE.mcf_area_drop` for `A'(t) ≤ -F(t)`, `F(0) ≥ 2 δ A(0)`,
     and `F'(t) ≥ -C₁ A(0)`.
4. **Sharpness and attainment witnesses (`Witnesses`)**:
   - exact equality attainment `ODE.affine_ode_upper_bound_eq_witness`;
   - sharpness counterexamples at critical exponents `ODE.spectral_energy_decay_sharpness_beta_two`
     (`β = 2`) and `ODE.eigenmode_convergence_sharpness_alpha_one` (`α = 1`, on any nontrivial real
     normed space);
   - explicit non-vacuity witness `ODE.mcf_area_drop_witness`.

## Main declarations

* `ODE.affine_ode_upper_bound`, `ODE.normalized_ricci_area_bound`,
  `ODE.normalized_ricci_area_bound_of_gap`, `ODE.strict_damped_ode_drop`.
* `ODE.piecewise_affine_ode_upper_bound`, `ODE.piecewise_affine_ode_upper_bound_of_deriv`.
* `ODE.affine_ode_upper_bound_ac`, `ODE.affine_ode_upper_bound_ae`.
* `ODE.spectral_energy_decay_bound_of_rate`, `ODE.spectral_energy_decay_bound`,
  `ODE.tendsto_exp_mul_spectral_energy`.
* `ODE.norm_exp_smul_sub_le_of_hasDerivAt_add_le`,
  `ODE.exists_limit_exp_smul_of_hasDerivAt_add_le`,
  `ODE.exists_limit_exp_smul_of_deriv_add_le`.
* `ODE.mcf_area_drop`.
* `ODE.affine_ode_upper_bound_eq_witness`, `ODE.spectral_energy_decay_sharpness_beta_two`,
  `ODE.eigenmode_convergence_sharpness_alpha_one`, `ODE.mcf_area_drop_witness`.

## References

* Ben Lowe, Andre Neves, *Minimal Surface Entropy and Average Area Ratio*, arXiv:2110.09451
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Affine Exponential Comparison Inequalities -/

section AffineComparison

private lemma affine_bound_of_integratingFactor_le {t₀ t₁ A₀ A₁ C α : ℝ}
    (hle : Real.exp (α * t₁) * (A₁ - C / α) ≤ Real.exp (α * t₀) * (A₀ - C / α)) :
    A₁ ≤ Real.exp (-α * (t₁ - t₀)) * A₀ + (C / α) * (1 - Real.exp (-α * (t₁ - t₀))) := by
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-α * t₁)).le
  have hexp1 : Real.exp (-α * t₁) * Real.exp (α * t₁) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp2 : Real.exp (-α * t₁) * Real.exp (α * t₀) = Real.exp (-α * (t₁ - t₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : A₁ - C / α ≤ Real.exp (-α * (t₁ - t₀)) * (A₀ - C / α) := by
    calc A₁ - C / α
        = Real.exp (-α * t₁) * Real.exp (α * t₁) * (A₁ - C / α) := by rw [hexp1, one_mul]
      _ = Real.exp (-α * t₁) * (Real.exp (α * t₁) * (A₁ - C / α)) := by ring
      _ ≤ Real.exp (-α * t₁) * (Real.exp (α * t₀) * (A₀ - C / α)) := hmul
      _ = Real.exp (-α * (t₁ - t₀)) * (A₀ - C / α) := by rw [← mul_assoc, hexp2]
  linarith

private lemma hasDerivAt_integratingFactor {A : ℝ → ℝ} {t C α : ℝ} (hα : 0 < α)
    (hA : DifferentiableAt ℝ A t) :
    HasDerivAt (fun s ↦ Real.exp (α * s) * (A s - C / α))
      (Real.exp (α * t) * (deriv A t + α * A t - C)) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (α * s)) (Real.exp (α * t) * α) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul α).exp
  have hsub : HasDerivAt (fun s ↦ A s - C / α) (deriv A t) t := by
    simpa using hA.hasDerivAt.sub_const (C / α)
  convert hexp.mul hsub using 1
  have hα0 : α ≠ 0 := hα.ne'
  field_simp [hα0]
  ring

/-- Classical affine differential-inequality comparison: if `A` is continuous on `[t₀, t₁]`,
differentiable on `(t₀, t₁)`, and satisfies `deriv A t ≤ C - α * A t` on `(t₀, t₁)` with `α > 0`,
then `A t₁ ≤ exp (-α * (t₁ - t₀)) * A t₀ + (C / α) * (1 - exp (-α * (t₁ - t₀)))`. -/
theorem affine_ode_upper_bound {A : ℝ → ℝ} {t₀ t₁ C α : ℝ}
    (ht : t₀ ≤ t₁) (hα : 0 < α)
    (hcont : ContinuousOn A (Icc t₀ t₁))
    (hdiff : DifferentiableOn ℝ A (Ioo t₀ t₁))
    (hderiv : ∀ t ∈ Ioo t₀ t₁, deriv A t ≤ C - α * A t) :
    A t₁ ≤ Real.exp (-α * (t₁ - t₀)) * A t₀ + (C / α) * (1 - Real.exp (-α * (t₁ - t₀))) := by
  let u : ℝ → ℝ := fun t ↦ Real.exp (α * t) * (A t - C / α)
  have hu_cont : ContinuousOn u (Icc t₀ t₁) :=
    ((continuous_const.mul continuous_id).rexp.continuousOn).mul (hcont.sub continuousOn_const)
  have hu_diff : DifferentiableOn ℝ u (interior (Icc t₀ t₁)) := by
    rw [interior_Icc]
    intro t ht'
    exact (hasDerivAt_integratingFactor hα
      (hdiff.differentiableAt (isOpen_Ioo.mem_nhds ht'))).differentiableAt.differentiableWithinAt
  have hu_deriv : ∀ t ∈ interior (Icc t₀ t₁), deriv u t ≤ 0 := by
    rw [interior_Icc]
    intro t ht'
    rw [(hasDerivAt_integratingFactor hα
      (hdiff.differentiableAt (isOpen_Ioo.mem_nhds ht'))).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hderiv t ht'])
  have hu_anti := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hu_cont hu_diff hu_deriv
  exact affine_bound_of_integratingFactor_le (hu_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

/-- Normalized affine area-ratio bound (`α = 1`, `t₀ = 0`, `C > 0`): if `A` is continuous on
`[0, t]`, differentiable on `(0, t)`, and satisfies `deriv A s ≤ C - A s` on `(0, t)`, then
`A t / C ≤ 1 - exp (-t) * (1 - A 0 / C)`. -/
theorem normalized_ricci_area_bound {A : ℝ → ℝ} {t C : ℝ}
    (ht : 0 ≤ t) (hC : 0 < C)
    (hcont : ContinuousOn A (Icc 0 t))
    (hdiff : DifferentiableOn ℝ A (Ioo 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, deriv A s ≤ C - A s) :
    A t / C ≤ 1 - Real.exp (-t) * (1 - A 0 / C) := by
  have h := affine_ode_upper_bound (α := 1) ht zero_lt_one hcont hdiff
    (fun s hs ↦ by simpa only [one_mul] using hderiv s hs)
  have hdiv : A t / C ≤ (Real.exp (-t) * A 0 + C * (1 - Real.exp (-t))) / C := by
    rw [div_le_div_iff_of_pos_right hC]
    simpa only [neg_one_mul, sub_zero, div_one] using h
  have hC0 : C ≠ 0 := hC.ne'
  calc A t / C ≤ (Real.exp (-t) * A 0 + C * (1 - Real.exp (-t))) / C := hdiv
    _ = 1 - Real.exp (-t) * (1 - A 0 / C) := by field_simp [hC0]; ring

/-- Gap propagation for the normalized affine area-ratio inequality: under the hypotheses of
`ODE.normalized_ricci_area_bound`, if `A 0 / C ≤ 1 - δ`, then `A t / C ≤ 1 - δ * exp (-t)`. -/
theorem normalized_ricci_area_bound_of_gap {A : ℝ → ℝ} {t C δ : ℝ}
    (ht : 0 ≤ t) (hC : 0 < C)
    (hcont : ContinuousOn A (Icc 0 t))
    (hdiff : DifferentiableOn ℝ A (Ioo 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, deriv A s ≤ C - A s)
    (hgap : A 0 / C ≤ 1 - δ) :
    A t / C ≤ 1 - δ * Real.exp (-t) := by
  have h := normalized_ricci_area_bound ht hC hcont hdiff hderiv
  have h1 : δ * Real.exp (-t) ≤ Real.exp (-t) * (1 - A 0 / C) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos (-t)).le
  linarith

/-- Strict rigidity drop under enhanced damping: if `A t₀ / C ≤ 1` and
`deriv A t ≤ C - (1 + δ) * A t` on `(t₀, t₁)` with `t₀ < t₁`, `C > 0`, and `δ > 0`, then `A t₁ / C`
satisfies the explicit convex-combination bound strictly below `1`. -/
theorem strict_damped_ode_drop {A : ℝ → ℝ} {t₀ t₁ C δ : ℝ}
    (ht : t₀ < t₁) (hC : 0 < C) (hδ : 0 < δ)
    (hinit : A t₀ / C ≤ 1)
    (hcont : ContinuousOn A (Icc t₀ t₁))
    (hdiff : DifferentiableOn ℝ A (Ioo t₀ t₁))
    (hderiv : ∀ t ∈ Ioo t₀ t₁, deriv A t ≤ C - (1 + δ) * A t) :
    A t₁ / C ≤ Real.exp (-(1 + δ) * (t₁ - t₀)) +
        (1 - Real.exp (-(1 + δ) * (t₁ - t₀))) / (1 + δ) ∧
      Real.exp (-(1 + δ) * (t₁ - t₀)) +
        (1 - Real.exp (-(1 + δ) * (t₁ - t₀))) / (1 + δ) < 1 := by
  have hα : 0 < 1 + δ := by linarith
  have h := affine_ode_upper_bound ht.le hα hcont hdiff hderiv
  have hdiv : A t₁ / C ≤
      (Real.exp (-(1 + δ) * (t₁ - t₀)) * A t₀ +
        (C / (1 + δ)) * (1 - Real.exp (-(1 + δ) * (t₁ - t₀)))) / C :=
    (div_le_div_iff_of_pos_right hC).mpr h
  have hC0 : C ≠ 0 := hC.ne'
  have hα0 : 1 + δ ≠ 0 := hα.ne'
  have heq : (Real.exp (-(1 + δ) * (t₁ - t₀)) * A t₀ +
      (C / (1 + δ)) * (1 - Real.exp (-(1 + δ) * (t₁ - t₀)))) / C =
      Real.exp (-(1 + δ) * (t₁ - t₀)) * (A t₀ / C) +
        (1 - Real.exp (-(1 + δ) * (t₁ - t₀))) / (1 + δ) := by
    field_simp [hC0, hα0]
  have hbound : A t₁ / C ≤ Real.exp (-(1 + δ) * (t₁ - t₀)) +
      (1 - Real.exp (-(1 + δ) * (t₁ - t₀))) / (1 + δ) := by
    rw [heq] at hdiv
    have hmul : Real.exp (-(1 + δ) * (t₁ - t₀)) * (A t₀ / C) ≤
        Real.exp (-(1 + δ) * (t₁ - t₀)) * 1 :=
      mul_le_mul_of_nonneg_left hinit (Real.exp_pos _).le
    linarith
  have hexp_lt : Real.exp (-(1 + δ) * (t₁ - t₀)) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  have hstrict : Real.exp (-(1 + δ) * (t₁ - t₀)) +
      (1 - Real.exp (-(1 + δ) * (t₁ - t₀))) / (1 + δ) < 1 := by
    have hpos : 0 < 1 - Real.exp (-(1 + δ) * (t₁ - t₀)) := by linarith
    have hlt : (1 - Real.exp (-(1 + δ) * (t₁ - t₀))) / (1 + δ) <
        1 - Real.exp (-(1 + δ) * (t₁ - t₀)) := by
      rw [div_lt_iff₀ hα]
      nlinarith
    linarith
  exact ⟨hbound, hstrict⟩

private lemma affine_semigroup_step {A₀ A₁ A₂ C α d₁ d₂ : ℝ}
    (h1 : A₁ ≤ Real.exp (-α * d₁) * A₀ + (C / α) * (1 - Real.exp (-α * d₁)))
    (h2 : A₂ ≤ Real.exp (-α * d₂) * A₁ + (C / α) * (1 - Real.exp (-α * d₂))) :
    A₂ ≤ Real.exp (-α * (d₁ + d₂)) * A₀ + (C / α) * (1 - Real.exp (-α * (d₁ + d₂))) := by
  have hexp : Real.exp (-α * d₂) * Real.exp (-α * d₁) = Real.exp (-α * (d₁ + d₂)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-α * d₂)).le
  calc A₂ ≤ Real.exp (-α * d₂) * A₁ + (C / α) * (1 - Real.exp (-α * d₂)) := h2
    _ ≤ Real.exp (-α * d₂) *
          (Real.exp (-α * d₁) * A₀ + (C / α) * (1 - Real.exp (-α * d₁))) +
          (C / α) * (1 - Real.exp (-α * d₂)) := by linarith
    _ = Real.exp (-α * (d₁ + d₂)) * A₀ + (C / α) * (1 - Real.exp (-α * (d₁ + d₂))) := by
        linear_combination (A₀ - C / α) * hexp

/-- Finite-epoch piecewise propagation of the affine exponential comparison bound across surgery
times: if `t : Fin (k + 1) → ℝ` is monotone and on every subinterval `[t i, t (i + 1)]` the
function `A` satisfies the affine exponential bound relative to `t i`, then the global affine
exponential bound relative to `t 0` holds for every `s ∈ [t 0, t (Fin.last k)]`. -/
theorem piecewise_affine_ode_upper_bound {A : ℝ → ℝ} {C α : ℝ} {k : ℕ}
    {t : Fin (k + 1) → ℝ} (ht : Monotone t)
    (hstep : ∀ (i : Fin k), ∀ s ∈ Icc (t i.castSucc) (t i.succ),
      A s ≤ Real.exp (-α * (s - t i.castSucc)) * A (t i.castSucc) +
        (C / α) * (1 - Real.exp (-α * (s - t i.castSucc))))
    {s : ℝ} (hs : s ∈ Icc (t 0) (t (Fin.last k))) :
    A s ≤ Real.exp (-α * (s - t 0)) * A (t 0) + (C / α) * (1 - Real.exp (-α * (s - t 0))) := by
  induction k generalizing s with
  | zero =>
    have hs_eq : s = t 0 := le_antisymm hs.2 hs.1
    subst hs_eq
    simp
  | succ k ih =>
    let t' : Fin (k + 1) → ℝ := fun j ↦ t j.castSucc
    have ht' : Monotone t' := fun a b hab ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hstep' : ∀ (i : Fin k), ∀ r ∈ Icc (t' i.castSucc) (t' i.succ),
        A r ≤ Real.exp (-α * (r - t' i.castSucc)) * A (t' i.castSucc) +
          (C / α) * (1 - Real.exp (-α * (r - t' i.castSucc))) := by
      intro i r hr
      exact hstep i.castSucc r hr
    by_cases hs_le : s ≤ t (Fin.last k).castSucc
    · exact ih ht' hstep' ⟨hs.1, hs_le⟩
    · push Not at hs_le
      have hprev : A (t (Fin.last k).castSucc) ≤
          Real.exp (-α * (t (Fin.last k).castSucc - t 0)) * A (t 0) +
            (C / α) * (1 - Real.exp (-α * (t (Fin.last k).castSucc - t 0))) :=
        ih ht' hstep' ⟨ht (Fin.zero_le _), le_rfl⟩
      have hlast : A s ≤
          Real.exp (-α * (s - t (Fin.last k).castSucc)) * A (t (Fin.last k).castSucc) +
            (C / α) * (1 - Real.exp (-α * (s - t (Fin.last k).castSucc))) :=
        hstep (Fin.last k) s ⟨hs_le.le, hs.2⟩
      have hcomb := affine_semigroup_step hprev hlast
      have hd : t (Fin.last k).castSucc - t 0 + (s - t (Fin.last k).castSucc) = s - t 0 := by ring
      rwa [hd] at hcomb

/-- Differential-inequality version of `ODE.piecewise_affine_ode_upper_bound` with non-increasing
left jumps at surgery times: if `t : Fin (k + 1) → ℝ` is strictly increasing, `A` is continuous on
each half-open epoch `[t i, t (i + 1))`, differentiable on `(t i, t (i + 1))` with
`deriv A r ≤ C - α * A r`, and satisfies the non-increasing left-jump condition at each surgery
time `t (i + 1)` (whenever `A r ≤ B` eventually as `r → t (i + 1)⁻`, then `A (t (i + 1)) ≤ B`),
then the global affine bound holds for all `s ∈ [t 0, t (Fin.last k)]`. -/
theorem piecewise_affine_ode_upper_bound_of_deriv {A : ℝ → ℝ} {C α : ℝ} {k : ℕ}
    {t : Fin (k + 1) → ℝ} (ht : StrictMono t) (hα : 0 < α)
    (hcont : ∀ i : Fin k, ContinuousOn A (Ico (t i.castSucc) (t i.succ)))
    (hdiff : ∀ i : Fin k, DifferentiableOn ℝ A (Ioo (t i.castSucc) (t i.succ)))
    (hderiv : ∀ i : Fin k, ∀ r ∈ Ioo (t i.castSucc) (t i.succ), deriv A r ≤ C - α * A r)
    (hjump : ∀ i : Fin k, ∀ B : ℝ,
      (∀ᶠ r in 𝓝[<] (t i.succ), A r ≤ B) → A (t i.succ) ≤ B)
    {s : ℝ} (hs : s ∈ Icc (t 0) (t (Fin.last k))) :
    A s ≤ Real.exp (-α * (s - t 0)) * A (t 0) + (C / α) * (1 - Real.exp (-α * (s - t 0))) := by
  refine piecewise_affine_ode_upper_bound ht.monotone (fun i r hr ↦ ?_) hs
  rcases hr.2.eq_or_lt with rfl | hr_lt
  · let Φ : ℝ → ℝ := fun u ↦
      Real.exp (-α * (u - t i.castSucc)) * A (t i.castSucc) +
        (C / α) * (1 - Real.exp (-α * (u - t i.castSucc)))
    refine le_of_forall_pos_le_add fun ε hε ↦ hjump i (Φ (t i.succ) + ε) ?_
    have hΦ_cont : Continuous Φ := by fun_prop
    have hΦ_ev : ∀ᶠ u in 𝓝[<] (t i.succ), Φ u < Φ (t i.succ) + ε :=
      (hΦ_cont.tendsto (t i.succ)).mono_left nhdsWithin_le_nhds
        (gt_mem_nhds (by linarith))
    have hlt_t : t i.castSucc < t i.succ := ht (Fin.castSucc_lt_succ)
    have hIoo_ev : ∀ᶠ u in 𝓝[<] (t i.succ), u ∈ Ioo (t i.castSucc) (t i.succ) :=
      Ioo_mem_nhdsLT hlt_t
    filter_upwards [hΦ_ev, hIoo_ev] with u huΦ huIoo
    have hsub := affine_ode_upper_bound huIoo.1.le hα
      ((hcont i).mono (fun x hx ↦ ⟨hx.1, hx.2.trans_lt huIoo.2⟩))
      ((hdiff i).mono (Ioo_subset_Ioo_right huIoo.2.le))
      (fun x hx ↦ hderiv i x ⟨hx.1, hx.2.trans huIoo.2⟩)
    exact hsub.trans huΦ.le
  · exact affine_ode_upper_bound hr.1 hα
      ((hcont i).mono (fun x hx ↦ ⟨hx.1, hx.2.trans_lt hr_lt⟩))
      ((hdiff i).mono (Ioo_subset_Ioo_right hr_lt.le))
      (fun x hx ↦ hderiv i x ⟨hx.1, hx.2.trans hr_lt⟩)

/-- Absolutely continuous almost-everywhere version of `ODE.affine_ode_upper_bound`: if `A` is
absolutely continuous on `[t₀, t₁]` and satisfies `deriv A t ≤ C - α * A t` for almost every
`t ∈ (t₀, t₁)` with `α > 0`, then the affine exponential upper bound holds at `t₁`. -/
theorem affine_ode_upper_bound_ac {A : ℝ → ℝ} {t₀ t₁ C α : ℝ}
    (ht : t₀ ≤ t₁) (hα : 0 < α)
    (hAC : AbsolutelyContinuousOnInterval A t₀ t₁)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), deriv A t ≤ C - α * A t) :
    A t₁ ≤ Real.exp (-α * (t₁ - t₀)) * A t₀ + (C / α) * (1 - Real.exp (-α * (t₁ - t₀))) := by
  let u : ℝ → ℝ := fun t ↦ Real.exp (α * t) * (A t - C / α)
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (α * t)) t₀ t₁ :=
    (((contDiff_const.mul contDiff_id).exp).contDiffOn).absolutelyContinuousOnInterval
  have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ C / α) t₀ t₁ :=
    (contDiffOn_const (c := C / α)).absolutelyContinuousOnInterval
  have hu_ac : AbsolutelyContinuousOnInterval u t₀ t₁ := hexp_ac.mul (hAC.sub hconst_ac)
  have hftc : ∫ t in t₀..t₁, deriv u t = u t₁ - u t₀ := hu_ac.integral_deriv_eq_sub
  have hae_diff : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), DifferentiableAt ℝ A t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hAC.ae_differentiableAt] with t hAt ht'
    exact hAt (uIcc_of_le ht ▸ Ioo_subset_Icc_self ht')
  have hae_nonpos : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), deriv u t ≤ 0 := by
    filter_upwards [hae_diff, hderiv] with t hAt hdt
    rw [(hasDerivAt_integratingFactor hα hAt).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hint_nonpos : ∫ t in t₀..t₁, deriv u t ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
    exact integral_nonpos_of_ae hae_nonpos
  exact affine_bound_of_integratingFactor_le (by linarith : u t₁ ≤ u t₀)

/-- Lipschitz almost-everywhere version of `ODE.affine_ode_upper_bound`: if `A` is Lipschitz on
`[t₀, t₁]` and satisfies `deriv A t ≤ C - α * A t` for almost every `t ∈ (t₀, t₁)` with `α > 0`,
then `A t₁ ≤ exp (-α * (t₁ - t₀)) * A t₀ + (C / α) * (1 - exp (-α * (t₁ - t₀)))`. -/
theorem affine_ode_upper_bound_ae {A : ℝ → ℝ} {t₀ t₁ C α : ℝ} {K : ℝ≥0}
    (ht : t₀ ≤ t₁) (hα : 0 < α)
    (hlip : LipschitzOnWith K A (Icc t₀ t₁))
    (hderiv : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), deriv A t ≤ C - α * A t) :
    A t₁ ≤ Real.exp (-α * (t₁ - t₀)) * A t₀ + (C / α) * (1 - Real.exp (-α * (t₁ - t₀))) :=
  affine_ode_upper_bound_ac ht hα
    ((uIcc_of_le ht).symm ▸ hlip).absolutelyContinuousOnInterval hderiv

end AffineComparison

/-! ### 2. Super-Exponential Spectral Energy Decay & Eigenmode Convergence -/

section SpectralDecay

/-- General-rate quantitative spectral energy decay bound: if `E ≥ 0` on `[0, ∞)` is continuous on
`[0, ∞)`, differentiable on `(0, ∞)`, and satisfies
`deriv E t ≤ -2 * (1 + δ) * E t + K * exp (-β * t)` for all `t > 0`, then for any rate `γ` with
`γ ≤ 2 * δ` and `2 + γ < β`, one has
`exp ((2 + γ) * t) * E t ≤ E 0 + K / (β - (2 + γ))` for all `t ≥ 0`. -/
theorem spectral_energy_decay_bound_of_rate {E : ℝ → ℝ} {δ K β γ : ℝ}
    (hK : 0 ≤ K) (hγδ : γ ≤ 2 * δ) (hγβ : 2 + γ < β)
    (hnonneg : ∀ t ≥ 0, 0 ≤ E t)
    (hcont : ContinuousOn E (Ici 0))
    (hdiff : DifferentiableOn ℝ E (Ioi 0))
    (hderiv : ∀ t ∈ Ioi 0, deriv E t ≤ -2 * (1 + δ) * E t + K * Real.exp (-β * t))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((2 + γ) * t) * E t ≤ E 0 + K / (β - (2 + γ)) := by
  let r : ℝ := β - (2 + γ)
  have hr : 0 < r := sub_pos.mpr hγβ
  let w : ℝ → ℝ := fun s ↦ Real.exp ((2 + γ) * s) * E s + (K / r) * Real.exp (-r * s)
  have hw_cont : ContinuousOn w (Icc 0 t) :=
    (((continuous_const.mul continuous_id).rexp.continuousOn).mul
      (hcont.mono Icc_subset_Ici_self)).add
      (continuousOn_const.mul ((continuous_const.mul continuous_id).rexp.continuousOn))
  have hw_hasDeriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt w (Real.exp ((2 + γ) * s) * (deriv E s + (2 + γ) * E s) -
        K * Real.exp (-r * s)) s := by
    intro s hs
    have hEs : DifferentiableAt ℝ E s :=
      hdiff.differentiableAt (isOpen_Ioi.mem_nhds hs.1)
    have h1 : HasDerivAt (fun x ↦ Real.exp ((2 + γ) * x))
        (Real.exp ((2 + γ) * s) * (2 + γ)) s := by
      simpa [mul_one] using ((hasDerivAt_id s).const_mul (2 + γ)).exp
    have h2 : HasDerivAt (fun x ↦ (K / r) * Real.exp (-r * x))
        (-K * Real.exp (-r * s)) s := by
      have hexp : HasDerivAt (fun x ↦ Real.exp (-r * x)) (Real.exp (-r * s) * (-r)) s := by
        simpa [mul_one] using ((hasDerivAt_id s).const_mul (-r)).exp
      convert hexp.const_mul (K / r) using 1
      have hr0 : r ≠ 0 := hr.ne'
      field_simp [hr0]
    convert (h1.mul hEs.hasDerivAt).add h2 using 1
    ring
  have hw_diff : DifferentiableOn ℝ w (interior (Icc 0 t)) := by
    rw [interior_Icc]
    exact fun s hs ↦ (hw_hasDeriv s hs).differentiableAt.differentiableWithinAt
  have hw_deriv : ∀ s ∈ interior (Icc 0 t), deriv w s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    rw [(hw_hasDeriv s hs).deriv]
    have hds := hderiv s hs.1
    have hEs_nn : 0 ≤ E s := hnonneg s hs.1.le
    have hexp_mul : Real.exp ((2 + γ) * s) * Real.exp (-β * s) = Real.exp (-r * s) := by
      rw [← Real.exp_add]; congr 1; simp only [r]; ring
    have hstep1 : Real.exp ((2 + γ) * s) * (deriv E s + (2 + γ) * E s) ≤
        Real.exp ((2 + γ) * s) * ((γ - 2 * δ) * E s + K * Real.exp (-β * s)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith
    have hstep2 : Real.exp ((2 + γ) * s) * ((γ - 2 * δ) * E s + K * Real.exp (-β * s)) =
        Real.exp ((2 + γ) * s) * ((γ - 2 * δ) * E s) + K * Real.exp (-r * s) := by
      calc Real.exp ((2 + γ) * s) * ((γ - 2 * δ) * E s + K * Real.exp (-β * s))
          = Real.exp ((2 + γ) * s) * ((γ - 2 * δ) * E s) +
              K * (Real.exp ((2 + γ) * s) * Real.exp (-β * s)) := by ring
        _ = Real.exp ((2 + γ) * s) * ((γ - 2 * δ) * E s) + K * Real.exp (-r * s) := by
            rw [hexp_mul]
    have hstep3 : Real.exp ((2 + γ) * s) * ((γ - 2 * δ) * E s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hEs_nn)
    linarith
  have hw_anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hw_cont hw_diff hw_deriv
  have hwt : w t ≤ w 0 := hw_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hw0 : w 0 = E 0 + K / r := by simp [w]
  have htail : 0 ≤ (K / r) * Real.exp (-r * t) := by positivity
  linarith [hwt, hw0, htail]

/-- Canonical quantitative spectral energy decay bound with explicit excess decay rate
`γ = min δ ((β - 2) / 2) > 0`. -/
theorem spectral_energy_decay_bound {E : ℝ → ℝ} {δ K β : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hβ : 2 < β)
    (hnonneg : ∀ t ≥ 0, 0 ≤ E t)
    (hcont : ContinuousOn E (Ici 0))
    (hdiff : DifferentiableOn ℝ E (Ioi 0))
    (hderiv : ∀ t ∈ Ioi 0, deriv E t ≤ -2 * (1 + δ) * E t + K * Real.exp (-β * t))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((2 + min δ ((β - 2) / 2)) * t) * E t ≤
      E 0 + K / (β - (2 + min δ ((β - 2) / 2))) := by
  have hγδ : min δ ((β - 2) / 2) ≤ 2 * δ := (min_le_left _ _).trans (by linarith)
  have hγβ : 2 + min δ ((β - 2) / 2) < β := by
    have h1 : min δ ((β - 2) / 2) ≤ (β - 2) / 2 := min_le_right _ _
    linarith
  exact spectral_energy_decay_bound_of_rate hK hγδ hγβ hnonneg hcont hdiff hderiv ht

/-- Asymptotic vanishing of the weighted spectral energy `t ↦ exp (2 * t) * E t` whenever
`E'(t) ≤ -2(1 + δ) E(t) + K exp (-β t)` with `δ > 0`, `K ≥ 0`, and `β > 2`. -/
theorem tendsto_exp_mul_spectral_energy {E : ℝ → ℝ} {δ K β : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hβ : 2 < β)
    (hnonneg : ∀ t ≥ 0, 0 ≤ E t)
    (hcont : ContinuousOn E (Ici 0))
    (hdiff : DifferentiableOn ℝ E (Ioi 0))
    (hderiv : ∀ t ∈ Ioi 0, deriv E t ≤ -2 * (1 + δ) * E t + K * Real.exp (-β * t)) :
    Tendsto (fun t ↦ Real.exp (2 * t) * E t) atTop (𝓝 0) := by
  let γ : ℝ := min δ ((β - 2) / 2)
  have hγ : 0 < γ := lt_min hδ (by linarith)
  let M : ℝ := E 0 + K / (β - (2 + γ))
  have hlim : Tendsto (fun t ↦ M * Real.exp (-γ * t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t ↦ Real.exp (-γ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ)))
    simpa only [mul_zero] using hexp.const_mul M
  refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩) hlim
  · exact mul_nonneg (Real.exp_pos _).le (hnonneg t ht)
  · have hbound := spectral_energy_decay_bound hδ hK hβ hnonneg hcont hdiff hderiv ht
    have hsplit : Real.exp (2 * t) * E t =
        Real.exp (-γ * t) * (Real.exp ((2 + γ) * t) * E t) := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hsplit, mul_comm M]
    exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le

/-- Pairwise increment bound for a Banach-space curve `v : ℝ → F` satisfying
`‖v'(t) + v(t)‖ ≤ K * exp (-α * t)` on `(0, ∞)` with `α > 1`: for every `0 ≤ s ≤ t`,
`‖exp t • v t - exp s • v s‖ ≤ (K / (α - 1)) * (exp (-(α - 1) * s) - exp (-(α - 1) * t))`. -/
theorem norm_exp_smul_sub_le_of_hasDerivAt_add_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v v' : ℝ → F} {K α : ℝ} (hα : 1 < α)
    (hcont : ContinuousOn v (Ici 0))
    (hdiff : ∀ t ∈ Ioi 0, HasDerivAt v (v' t) t)
    (hderiv : ∀ t ∈ Ioi 0, ‖v' t + v t‖ ≤ K * Real.exp (-α * t))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖Real.exp t • v t - Real.exp s • v s‖ ≤
      (K / (α - 1)) * (Real.exp (-(α - 1) * s) - Real.exp (-(α - 1) * t)) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hpos_case : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ‖Real.exp b • v b - Real.exp a • v a‖ ≤
        (K / (α - 1)) * (Real.exp (-(α - 1) * a) - Real.exp (-(α - 1) * b)) := by
    intro a b ha hab
    let f : ℝ → F := fun r ↦ Real.exp r • v r - Real.exp a • v a
    let B : ℝ → ℝ := fun r ↦
      (K / (α - 1)) * (Real.exp (-(α - 1) * a) - Real.exp (-(α - 1) * r))
    have hf_cont : ContinuousOn f (Icc a b) :=
      ((Real.continuous_exp.continuousOn).smul
        (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha.le)))).sub
        continuousOn_const
    have hf_deriv : ∀ r ∈ Ico a b, HasDerivWithinAt f (Real.exp r • (v' r + v r)) (Ici r) r := by
      intro r hr
      have hr0 : r ∈ Ioi (0 : ℝ) := ha.trans_le hr.1
      have hsmul : HasDerivAt (fun x ↦ Real.exp x • v x)
          (Real.exp r • v' r + Real.exp r • v r) r :=
        (Real.hasDerivAt_exp r).fun_smul (hdiff r hr0)
      have hsub : HasDerivAt f (Real.exp r • (v' r + v r)) r := by
        convert hsmul.sub_const (Real.exp a • v a) using 1
        rw [smul_add]
      exact hsub.hasDerivWithinAt
    have hB_deriv : ∀ r : ℝ, HasDerivAt B (K * Real.exp (-(α - 1) * r)) r := by
      intro r
      have hexp : HasDerivAt (fun x ↦ Real.exp (-(α - 1) * x))
          (Real.exp (-(α - 1) * r) * (-(α - 1))) r := by
        simpa [mul_one] using ((hasDerivAt_id r).const_mul (-(α - 1))).exp
      convert (hexp.const_sub (Real.exp (-(α - 1) * a))).const_mul (K / (α - 1)) using 1
      have hne : α - 1 ≠ 0 := hα1.ne'
      field_simp [hne]
    have hbound : ∀ r ∈ Ico a b, ‖Real.exp r • (v' r + v r)‖ ≤ K * Real.exp (-(α - 1) * r) := by
      intro r hr
      have hr0 : r ∈ Ioi (0 : ℝ) := ha.trans_le hr.1
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos r).le]
      calc Real.exp r * ‖v' r + v r‖
          ≤ Real.exp r * (K * Real.exp (-α * r)) :=
            mul_le_mul_of_nonneg_left (hderiv r hr0) (Real.exp_pos r).le
        _ = K * (Real.exp r * Real.exp (-α * r)) := by ring
        _ = K * Real.exp (-(α - 1) * r) := by
            rw [← Real.exp_add]; congr 2; ring
    have ha0 : ‖f a‖ ≤ B a := by simp [f, B]
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hf_cont hf_deriv ha0 hB_deriv
      hbound ⟨hab, le_rfl⟩
  rcases hs.eq_or_lt with rfl | hs_pos
  · rcases hst.eq_or_lt with rfl | ht_pos
    · simp
    · have h_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          ‖Real.exp t • v t - Real.exp r • v r‖ ≤
            (K / (α - 1)) * (Real.exp (-(α - 1) * r) - Real.exp (-(α - 1) * t)) := by
        filter_upwards [Ioo_mem_nhdsGT ht_pos] with r hr
        exact hpos_case hr.1 hr.2.le
      have hv_lim : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0)) :=
        (hcont 0 Set.self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hlhs : Tendsto (fun r ↦ ‖Real.exp t • v t - Real.exp r • v r‖) (𝓝[>] (0 : ℝ))
          (𝓝 ‖Real.exp t • v t - Real.exp 0 • v 0‖) :=
        (tendsto_const_nhds.sub
          ((Real.continuous_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul
            hv_lim)).norm
      have hrhs : Tendsto (fun r ↦ (K / (α - 1)) *
            (Real.exp (-(α - 1) * r) - Real.exp (-(α - 1) * t))) (𝓝[>] (0 : ℝ))
          (𝓝 ((K / (α - 1)) * (Real.exp (-(α - 1) * 0) - Real.exp (-(α - 1) * t)))) := by
        have hc : Continuous (fun r ↦ (K / (α - 1)) *
            (Real.exp (-(α - 1) * r) - Real.exp (-(α - 1) * t))) := by fun_prop
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hlhs hrhs h_ev
  · exact hpos_case hs_pos hst

/-- Banach-space eigenmode convergence (`HasDerivAt` version): if `v : ℝ → F` into a complete
real normed space is continuous on `[0, ∞)` and satisfies `HasDerivAt v (v' t) t` with
`‖v' t + v t‖ ≤ K * exp (-α * t)` for all `t > 0` (`K ≥ 0`, `α > 1`), then `exp t • v t`
converges as `t → +∞` to a limit `vbar : F` with explicit exponential rate
`‖exp t • v t - vbar‖ ≤ (K / (α - 1)) * exp (-(α - 1) * t)` for all `t ≥ 0`. -/
theorem exists_limit_exp_smul_of_hasDerivAt_add_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {v v' : ℝ → F} {K α : ℝ} (hK : 0 ≤ K) (hα : 1 < α)
    (hcont : ContinuousOn v (Ici 0))
    (hdiff : ∀ t ∈ Ioi 0, HasDerivAt v (v' t) t)
    (hderiv : ∀ t ∈ Ioi 0, ‖v' t + v t‖ ≤ K * Real.exp (-α * t)) :
    ∃ vbar : F, Tendsto (fun t ↦ Real.exp t • v t) atTop (𝓝 vbar) ∧
      ∀ t ≥ 0, ‖Real.exp t • v t - vbar‖ ≤ (K / (α - 1)) * Real.exp (-(α - 1) * t) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let w : ℝ → F := fun t ↦ Real.exp t • v t
  have hw_bound : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      ‖w t - w s‖ ≤ (K / (α - 1)) * Real.exp (-(α - 1) * s) := by
    intro s t hs hst
    have h1 := norm_exp_smul_sub_le_of_hasDerivAt_add_le hα hcont hdiff hderiv hs hst
    have htail : 0 ≤ (K / (α - 1)) * Real.exp (-(α - 1) * t) := by positivity
    linarith
  have hcauchy : Cauchy (map w atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨atTop_neBot.map w, fun ε hε ↦ ?_⟩
    have htail_lim : Tendsto (fun T : ℝ ↦ (K / (α - 1)) * Real.exp (-(α - 1) * T))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun T : ℝ ↦ Real.exp (-(α - 1) * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα1))
      simpa only [mul_zero] using hexp.const_mul (K / (α - 1))
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds hε))
    let T : ℝ := max 0 T₀
    have hT_nn : 0 ≤ T := le_max_left _ _
    have hT_lt : (K / (α - 1)) * Real.exp (-(α - 1) * T) < ε := hT₀ T (le_max_right _ _)
    refine ⟨w '' Ici T, image_mem_map (Ici_mem_atTop T), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [dist_eq_norm]
    rcases le_total s t with hst | hts
    · rw [norm_sub_rev]
      calc ‖w t - w s‖ ≤ (K / (α - 1)) * Real.exp (-(α - 1) * s) :=
            hw_bound (hT_nn.trans hs) hst
        _ ≤ (K / (α - 1)) * Real.exp (-(α - 1) * T) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.out])) (by positivity)
        _ < ε := hT_lt
    · calc ‖w s - w t‖ ≤ (K / (α - 1)) * Real.exp (-(α - 1) * t) :=
            hw_bound (hT_nn.trans ht) hts
        _ ≤ (K / (α - 1)) * Real.exp (-(α - 1) * T) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.out])) (by positivity)
        _ < ε := hT_lt
  obtain ⟨vbar, hvbar⟩ := CompleteSpace.complete hcauchy
  refine ⟨vbar, hvbar, fun t ht ↦ ?_⟩
  have hnorm_lim : Tendsto (fun r ↦ ‖w t - w r‖) atTop (𝓝 ‖w t - vbar‖) :=
    (tendsto_const_nhds.sub hvbar).norm
  refine le_of_tendsto hnorm_lim (eventually_atTop.mpr ⟨t, fun r hr ↦ ?_⟩)
  rw [norm_sub_rev]
  exact hw_bound ht hr

/-- Banach-space eigenmode convergence (`deriv` version): if `v : ℝ → F` into a complete real
normed space is continuous on `[0, ∞)`, differentiable on `(0, ∞)`, and satisfies
`‖deriv v t + v t‖ ≤ K * exp (-α * t)` for all `t > 0` (`K ≥ 0`, `α > 1`), then `exp t • v t`
converges as `t → +∞` to a limit `vbar : F` with
`‖exp t • v t - vbar‖ ≤ (K / (α - 1)) * exp (-(α - 1) * t)` for all `t ≥ 0`. -/
theorem exists_limit_exp_smul_of_deriv_add_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {v : ℝ → F} {K α : ℝ} (hK : 0 ≤ K) (hα : 1 < α)
    (hcont : ContinuousOn v (Ici 0))
    (hdiff : DifferentiableOn ℝ v (Ioi 0))
    (hderiv : ∀ t ∈ Ioi 0, ‖deriv v t + v t‖ ≤ K * Real.exp (-α * t)) :
    ∃ vbar : F, Tendsto (fun t ↦ Real.exp t • v t) atTop (𝓝 vbar) ∧
      ∀ t ≥ 0, ‖Real.exp t • v t - vbar‖ ≤ (K / (α - 1)) * Real.exp (-(α - 1) * t) :=
  exists_limit_exp_smul_of_hasDerivAt_add_le hK hα hcont
    (fun _ ht ↦ (hdiff.differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt) hderiv

end SpectralDecay

/-! ### 3. Coupled Area-Drop Inequality for Mean Curvature Flow -/

section AreaDrop

/-- Mean curvature flow area-drop inequality: if `A, F : ℝ → ℝ` are continuous on `[0, T]` and
differentiable on `(0, T)` with `A 0 > 0`, `deriv A t ≤ -F t`, `F 0 ≥ 2 * δ * A 0`, and
`deriv F t ≥ -C₁ * A 0` (`δ > 0`, `C₁ > 0`), then for any `t₁ ∈ (0, min T (δ / C₁)]`:
1. `F t ≥ δ * A 0` for all `t ∈ [0, t₁]`,
2. `A t ≤ A 0` for all `t ∈ [0, t₁]`,
3. `A t₁ ≤ exp (-δ * t₁) * A 0 < A 0`. -/
theorem mcf_area_drop {A F : ℝ → ℝ} {T δ C₁ t₁ : ℝ}
    (hA0 : 0 < A 0) (hδ : 0 < δ) (hC₁ : 0 < C₁)
    (hA_cont : ContinuousOn A (Icc 0 T)) (hF_cont : ContinuousOn F (Icc 0 T))
    (hA_diff : DifferentiableOn ℝ A (Ioo 0 T)) (hF_diff : DifferentiableOn ℝ F (Ioo 0 T))
    (hA_deriv : ∀ t ∈ Ioo 0 T, deriv A t ≤ -F t)
    (hF0 : 2 * δ * A 0 ≤ F 0)
    (hF_deriv : ∀ t ∈ Ioo 0 T, -C₁ * A 0 ≤ deriv F t)
    (ht₁ : t₁ ∈ Ioc 0 (min T (δ / C₁))) :
    (∀ t ∈ Icc 0 t₁, δ * A 0 ≤ F t) ∧
      (∀ t ∈ Icc 0 t₁, A t ≤ A 0) ∧
      A t₁ ≤ Real.exp (-δ * t₁) * A 0 ∧
      Real.exp (-δ * t₁) * A 0 < A 0 := by
  have ht₁_pos : 0 < t₁ := ht₁.1
  have ht₁_T : t₁ ≤ T := ht₁.2.trans (min_le_left _ _)
  have ht₁_ratio : t₁ ≤ δ / C₁ := ht₁.2.trans (min_le_right _ _)
  have hIcc_sub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁_T
  have hIoo_sub : Ioo 0 t₁ ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht₁_T
  have hF_lower : ∀ t ∈ Icc 0 t₁, δ * A 0 ≤ F t := by
    let g : ℝ → ℝ := fun t ↦ F t + C₁ * A 0 * t
    have hg_cont : ContinuousOn g (Icc 0 t₁) :=
      (hF_cont.mono hIcc_sub).add (continuousOn_const.mul continuousOn_id)
    have hg_hasDeriv : ∀ t ∈ Ioo 0 t₁, HasDerivAt g (deriv F t + C₁ * A 0) t := by
      intro t ht
      have hFt : DifferentiableAt ℝ F t :=
        hF_diff.differentiableAt (isOpen_Ioo.mem_nhds (hIoo_sub ht))
      simpa [mul_one] using hFt.hasDerivAt.fun_add ((hasDerivAt_id t).const_mul (C₁ * A 0))
    have hg_diff : DifferentiableOn ℝ g (interior (Icc 0 t₁)) := by
      rw [interior_Icc]
      exact fun t ht ↦ (hg_hasDeriv t ht).differentiableAt.differentiableWithinAt
    have hg_deriv : ∀ t ∈ interior (Icc 0 t₁), 0 ≤ deriv g t := by
      rw [interior_Icc]
      intro t ht
      rw [(hg_hasDeriv t ht).deriv]
      linarith [hF_deriv t (hIoo_sub ht)]
    have hg_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁) hg_cont hg_diff hg_deriv
    intro t ht
    have hgt : g 0 ≤ g t := hg_mono ⟨le_rfl, ht₁_pos.le⟩ ht ht.1
    have hC₁t : C₁ * t ≤ δ := by
      have := (le_div_iff₀' hC₁).mp ht₁_ratio
      nlinarith [ht.2]
    have hprod : C₁ * A 0 * t ≤ δ * A 0 := by nlinarith
    simp only [g, mul_zero, add_zero] at hgt
    linarith
  have hA_upper : ∀ t ∈ Icc 0 t₁, A t ≤ A 0 := by
    have hA_diff' : DifferentiableOn ℝ A (interior (Icc 0 t₁)) := by
      rw [interior_Icc]; exact hA_diff.mono hIoo_sub
    have hA_nonpos : ∀ t ∈ interior (Icc 0 t₁), deriv A t ≤ 0 := by
      rw [interior_Icc]
      intro t ht
      have hFt := hF_lower t (Ioo_subset_Icc_self ht)
      have hdt := hA_deriv t (hIoo_sub ht)
      nlinarith
    have hA_anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁)
      (hA_cont.mono hIcc_sub) hA_diff' hA_nonpos
    intro t ht
    exact hA_anti ⟨le_rfl, ht₁_pos.le⟩ ht ht.1
  have hA_drop : A t₁ ≤ Real.exp (-δ * t₁) * A 0 := by
    have hbound := affine_ode_upper_bound (C := 0) (α := δ) ht₁_pos.le hδ
      (hA_cont.mono hIcc_sub) (hA_diff.mono hIoo_sub) (fun t ht ↦ by
        have hFt := hF_lower t (Ioo_subset_Icc_self ht)
        have hAt := hA_upper t (Ioo_subset_Icc_self ht)
        have hdt := hA_deriv t (hIoo_sub ht)
        nlinarith)
    simpa only [sub_zero, zero_div, zero_mul, add_zero] using hbound
  have hstrict : Real.exp (-δ * t₁) * A 0 < A 0 := by
    have hexp_lt : Real.exp (-δ * t₁) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith
    nlinarith
  exact ⟨hF_lower, hA_upper, hA_drop, hstrict⟩

end AreaDrop

/-! ### 4. Sharpness and Attainment Witnesses -/

section Witnesses

/-- Exact equality attainment witness for `ODE.affine_ode_upper_bound`: the affine exponential
solution `A(t) = C / α + (A₀ - C / α) * exp (-α * (t - t₀))` satisfies `deriv A t = C - α * A t`
everywhere and attains equality in `ODE.affine_ode_upper_bound` at every `t₁`. -/
theorem affine_ode_upper_bound_eq_witness (t₀ t₁ A₀ C α : ℝ) (hα : 0 < α) :
    let A : ℝ → ℝ := fun t ↦ C / α + (A₀ - C / α) * Real.exp (-α * (t - t₀))
    A t₀ = A₀ ∧ ContinuousOn A (Icc t₀ t₁) ∧ DifferentiableOn ℝ A (Ioo t₀ t₁) ∧
      (∀ t : ℝ, deriv A t = C - α * A t) ∧
      A t₁ = Real.exp (-α * (t₁ - t₀)) * A t₀ + (C / α) * (1 - Real.exp (-α * (t₁ - t₀))) := by
  intro A
  have hA0 : A t₀ = A₀ := by simp [A]
  have hderiv : ∀ t : ℝ, HasDerivAt A (C - α * A t) t := by
    intro t
    have hlin : HasDerivAt (fun s ↦ -α * (s - t₀)) (-α) t := by
      simpa [mul_one] using ((hasDerivAt_id t).sub_const t₀).const_mul (-α)
    have hexp : HasDerivAt (fun s ↦ Real.exp (-α * (s - t₀)))
        (Real.exp (-α * (t - t₀)) * (-α)) t := hlin.exp
    have hmul := (hexp.const_mul (A₀ - C / α)).const_add (C / α)
    convert hmul using 1
    have hα0 : α ≠ 0 := hα.ne'
    simp only [A]
    field_simp [hα0]
    ring
  refine ⟨hA0, (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt),
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt),
    (fun t ↦ (hderiv t).deriv), ?_⟩
  rw [hA0]
  simp only [A]
  ring

/-- Sharpness counterexample for `ODE.tendsto_exp_mul_spectral_energy` at the critical forcing
exponent `β = 2`: for every `δ > 0`, `E(t) = exp (-2 * t)` satisfies all hypotheses with
`K = 2 * δ > 0` and `β = 2`, yet `exp (2 * t) * E t = 1` does not tend to `0`. -/
theorem spectral_energy_decay_sharpness_beta_two {δ : ℝ} (hδ : 0 < δ) :
    let E : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
    0 < 2 * δ ∧ (∀ t ≥ 0, 0 ≤ E t) ∧ ContinuousOn E (Ici 0) ∧ DifferentiableOn ℝ E (Ioi 0) ∧
      (∀ t ∈ Ioi 0, deriv E t ≤ -2 * (1 + δ) * E t + (2 * δ) * Real.exp (-2 * t)) ∧
      (∀ t : ℝ, Real.exp (2 * t) * E t = 1) ∧
      ¬ Tendsto (fun t ↦ Real.exp (2 * t) * E t) atTop (𝓝 0) := by
  intro E
  have hderiv : ∀ t : ℝ, HasDerivAt E (-2 * Real.exp (-2 * t)) t := by
    intro t
    convert ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp using 1
    ring
  have hprod : ∀ t : ℝ, Real.exp (2 * t) * E t = 1 := fun t ↦ by
    simp only [E, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  refine ⟨by linarith, fun t _ ↦ (Real.exp_pos _).le,
    fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt,
    fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt,
    fun t _ ↦ by rw [(hderiv t).deriv]; simp only [E]; linarith,
    hprod, ?_⟩
  intro hlim
  have h1 : Tendsto (fun t ↦ Real.exp (2 * t) * E t) atTop (𝓝 (1 : ℝ)) := by
    simp_rw [hprod]; exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique h1 hlim)

/-- Sharpness counterexample for `ODE.exists_limit_exp_smul_of_deriv_add_le` at the critical
exponent `α = 1`: on any nontrivial real normed space `F`, there exist `v : ℝ → F` and `K > 0`
satisfying `‖deriv v t + v t‖ ≤ K * exp (-1 * t)` for all `t > 0`, yet `t ↦ exp t • v t` has no
limit as `t → +∞`. -/
theorem eigenmode_convergence_sharpness_alpha_one
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    ∃ (v : ℝ → F) (K : ℝ), 0 < K ∧ ContinuousOn v (Ici 0) ∧ DifferentiableOn ℝ v (Ioi 0) ∧
      (∀ t ∈ Ioi 0, ‖deriv v t + v t‖ ≤ K * Real.exp (-1 * t)) ∧
      ¬ ∃ vbar : F, Tendsto (fun t ↦ Real.exp t • v t) atTop (𝓝 vbar) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  let v : ℝ → F := fun t ↦ (t * Real.exp (-t)) • x
  have hderiv : ∀ t : ℝ, HasDerivAt v (((1 - t) * Real.exp (-t)) • x) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    have hscal : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-s)) ((1 - t) * Real.exp (-t)) t := by
      convert (hasDerivAt_id' t).fun_mul hexp using 1
      ring
    exact hscal.smul_const x
  refine ⟨v, ‖x‖, norm_pos_iff.mpr hx,
    fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt,
    fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt,
    fun t _ ↦ ?_, ?_⟩
  · rw [(hderiv t).deriv]
    have hadd : ((1 - t) * Real.exp (-t)) • x + v t = Real.exp (-t) • x := by
      simp only [v, ← add_smul]
      congr 1; ring
    rw [hadd, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, neg_one_mul]
  · rintro ⟨vbar, hvbar⟩
    have hnorm : Tendsto (fun t ↦ ‖Real.exp t • v t‖) atTop (𝓝 ‖vbar‖) := hvbar.norm
    have heq : ∀ t ≥ (0 : ℝ), ‖Real.exp t • v t‖ = t * ‖x‖ := by
      intro t ht
      have h1 : Real.exp t • v t = t • x := by
        simp only [v, smul_smul]
        congr 1
        calc Real.exp t * (t * Real.exp (-t)) = t * (Real.exp t * Real.exp (-t)) := by ring
          _ = t := by rw [← Real.exp_add]; simp
      rw [h1, norm_smul, Real.norm_of_nonneg ht]
    have hlin : Tendsto (fun t : ℝ ↦ t * ‖x‖) atTop atTop :=
      tendsto_id.atTop_mul_const (norm_pos_iff.mpr hx)
    have htop : Tendsto (fun t ↦ ‖Real.exp t • v t‖) atTop atTop :=
      hlin.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (heq t ht).symm⟩)
    exact not_tendsto_nhds_of_tendsto_atTop htop ‖vbar‖ hnorm

/-- Non-vacuity witness for `ODE.mcf_area_drop` with quadratic area `A(t) = 1 - 2t + t² / 2` and
linear dissipation `F(t) = 2 - t` on `[0, 1]`. -/
theorem mcf_area_drop_witness :
    let A : ℝ → ℝ := fun t ↦ 1 - 2 * t + t ^ 2 / 2
    let F : ℝ → ℝ := fun t ↦ 2 - t
    0 < A 0 ∧ (0 : ℝ) < 1 ∧ ContinuousOn A (Icc 0 1) ∧ ContinuousOn F (Icc 0 1) ∧
      DifferentiableOn ℝ A (Ioo 0 1) ∧ DifferentiableOn ℝ F (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, deriv A t ≤ -F t) ∧
      2 * (1 : ℝ) * A 0 ≤ F 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, -(1 : ℝ) * A 0 ≤ deriv F t) ∧
      (1 / 2 : ℝ) ∈ Ioc 0 (min 1 ((1 : ℝ) / 1)) := by
  intro A F
  have hA_d : ∀ t : ℝ, HasDerivAt A (t - 2) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t := by
      simpa [mul_one] using ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s * s) (t + t) t := by
        simpa [one_mul, mul_one] using (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)
      have hdiv : HasDerivAt (fun s : ℝ ↦ s * s / 2) ((t + t) / 2) t := hsq.div_const 2
      simpa [sq, add_halves] using hdiv
    convert h1.fun_add h2 using 1; ring
  have hF_d : ∀ t : ℝ, HasDerivAt F (-1) t := by
    intro t
    simpa using (hasDerivAt_id t).const_sub (2 : ℝ)
  refine ⟨by norm_num [A], zero_lt_one,
    fun t _ ↦ (hA_d t).continuousAt.continuousWithinAt,
    fun t _ ↦ (hF_d t).continuousAt.continuousWithinAt,
    fun t _ ↦ (hA_d t).differentiableAt.differentiableWithinAt,
    fun t _ ↦ (hF_d t).differentiableAt.differentiableWithinAt,
    fun t _ ↦ by rw [(hA_d t).deriv]; simp only [F]; linarith,
    by norm_num [A, F],
    fun t _ ↦ by rw [(hF_d t).deriv]; norm_num [A],
    by norm_num⟩

end Witnesses

end ODE
