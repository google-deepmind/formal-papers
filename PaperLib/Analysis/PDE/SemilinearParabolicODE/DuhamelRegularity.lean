module

public import PaperLib.Analysis.PDE.SemilinearParabolicODE.SpectralSemigroup
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Time Regularity of Scalar and Parabolic Dirichlet Duhamel Integrals

$C^1$-regularity and differential identities for the scalar linear Duhamel integral
`PaperLib.SemilinearParabolicODE.scalarDuhamel` under continuous forcing and for the Dirichlet
parabolic Duhamel integral `PaperLib.SemilinearParabolicODE.dirichletDuhamel` under
Hölder-continuous forcing in `SemilinearParabolicODE.DirichletH10Space l` ($l > 0$). All
declarations in this file are proved under standard Lean axioms.

## Main declarations

* `PaperLib.SemilinearParabolicODE.scalarDuhamel`,
  `PaperLib.SemilinearParabolicODE.scalarDuhamel_def`,
  `PaperLib.SemilinearParabolicODE.scalarDuhamel_init`,
  `PaperLib.SemilinearParabolicODE.scalarDuhamel_restart`,
  `PaperLib.SemilinearParabolicODE.continuousOn_scalarDuhamel`,
  `PaperLib.SemilinearParabolicODE.hasDerivAt_scalarDuhamel`,
  `PaperLib.SemilinearParabolicODE.contDiffOn_scalarDuhamel`,
  `PaperLib.SemilinearParabolicODE.scalarDuhamel_lipschitzOn`:
  scalar linear Duhamel flow $e^{c^2(t - t_0)} y_0 + \int_{t_0}^t e^{c^2(t - s)} h(s)\,ds$,
  restart cocycle law, continuity, $C^1$-differentiability solving $\dot{y} = c^2 y + h$, and
  Lipschitz continuity on compact subintervals.
* `PaperLib.SemilinearParabolicODE.contDiffOn_and_modal_deriv_dirichletDuhamel`:
  $C^1$ time regularity of `dirichletDuhamel hl a t₁ x₁ g` on $(t_1, t_2)$ under
  $\gamma$-Hölder forcing $g$ ($\gamma \in (0, 1]$), together with the modal parabolic identity
  $\langle \dot{x}(t) - g(t), e_k \rangle = -\mu_k \langle x(t), e_k \rangle$ for all $k \in
  \mathbb{N}$.

## References

* Sergey Dashkovskiy, Vitalii Slynko, *Dwell-time stability conditions for infinite dimensional
  impulsive systems*, arXiv:2106.11224 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open SemilinearParabolicODE

namespace PaperLib.SemilinearParabolicODE

open Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped ContDiff InnerProductSpace Real Topology

/-! ### 1. Scalar Exponential Duhamel Integral -/

private lemma expDuhamel_eq_mul_primitive (α t₀ y₀ : ℝ) (h : ℝ → ℝ) (τ : ℝ) :
    Real.exp (α * (τ - t₀)) * y₀ + ∫ s in t₀..τ, Real.exp (α * (τ - s)) * h s =
      Real.exp (α * τ) *
        (Real.exp (-α * t₀) * y₀ + ∫ s in t₀..τ, Real.exp (-α * s) * h s) := by
  have h1 : Real.exp (α * (τ - t₀)) * y₀ = Real.exp (α * τ) * (Real.exp (-α * t₀) * y₀) := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have h2 : ∫ s in t₀..τ, Real.exp (α * (τ - s)) * h s =
      Real.exp (α * τ) * ∫ s in t₀..τ, Real.exp (-α * s) * h s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h1, h2, mul_add]

private lemma hasDerivAt_expDuhamel {α t₀ t₂ y₀ : ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc t₀ t₂)) {t : ℝ} (ht : t ∈ Ioo t₀ t₂) :
    HasDerivAt
      (fun τ ↦ Real.exp (α * (τ - t₀)) * y₀ + ∫ s in t₀..τ, Real.exp (α * (τ - s)) * h s)
      (α * (Real.exp (α * (t - t₀)) * y₀ + ∫ s in t₀..t, Real.exp (α * (t - s)) * h s) + h t)
      t := by
  have hfun : (fun τ ↦ Real.exp (α * (τ - t₀)) * y₀ +
        ∫ s in t₀..τ, Real.exp (α * (τ - s)) * h s) =
      fun τ ↦ Real.exp (α * τ) *
        (Real.exp (-α * t₀) * y₀ + ∫ s in t₀..τ, Real.exp (-α * s) * h s) :=
    funext (expDuhamel_eq_mul_primitive α t₀ y₀ h)
  rw [hfun]
  have hcont_w : ContinuousOn (fun s ↦ Real.exp (-α * s) * h s) (Icc t₀ t₂) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hh
  have hint_t : IntervalIntegrable (fun s ↦ Real.exp (-α * s) * h s) volume t₀ t :=
    (hcont_w.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hcont_at : ContinuousAt (fun s ↦ Real.exp (-α * s) * h s) t :=
    hcont_w.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ Real.exp (-α * s) * h s) (𝓝 t) volume :=
    (hcont_w.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hderiv_int : HasDerivAt (fun τ ↦ ∫ s in t₀..τ, Real.exp (-α * s) * h s)
      (Real.exp (-α * t) * h t) t :=
    intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcont_at
  have hderiv_fac : HasDerivAt (fun τ ↦ Real.exp (α * τ)) (α * Real.exp (α * t)) t := by
    have harg : HasDerivAt (fun τ : ℝ ↦ α * τ) α t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id' t).const_mul α
    simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (α * t)).comp t harg
  have hderiv_rhs : HasDerivAt
      (fun τ ↦ Real.exp (-α * t₀) * y₀ + ∫ s in t₀..τ, Real.exp (-α * s) * h s)
      (Real.exp (-α * t) * h t) t := by
    simpa only [zero_add] using (hasDerivAt_const t (Real.exp (-α * t₀) * y₀)).fun_add hderiv_int
  refine (hderiv_fac.mul hderiv_rhs).congr_deriv ?_
  rw [expDuhamel_eq_mul_primitive α t₀ y₀ h t]
  have hexp_cancel : Real.exp (α * t) * (Real.exp (-α * t) * h t) = h t := by
    rw [← mul_assoc, ← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero, one_mul]
  rw [hexp_cancel]
  ring

/-- Scalar linear Duhamel flow `e^{c²(t - t₀)} y₀ + ∫ s in t₀..t, e^{c²(t - s)} h s`. -/
def scalarDuhamel (c t₀ y₀ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (c ^ 2 * (t - t₀)) * y₀ + ∫ s in t₀..t, Real.exp (c ^ 2 * (t - s)) * h s

/-- Definitional unfolding of `scalarDuhamel`. -/
theorem scalarDuhamel_def (c t₀ y₀ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    scalarDuhamel c t₀ y₀ h t =
      Real.exp (c ^ 2 * (t - t₀)) * y₀ + ∫ s in t₀..t, Real.exp (c ^ 2 * (t - s)) * h s := by
  rfl

/-- Initial value of `scalarDuhamel`: at `t = t₀`, it equals `y₀`. -/
@[simp]
theorem scalarDuhamel_init (c t₀ y₀ : ℝ) (h : ℝ → ℝ) :
    scalarDuhamel c t₀ y₀ h t₀ = y₀ := by
  rw [scalarDuhamel_def, sub_self, mul_zero, Real.exp_zero, one_mul,
    intervalIntegral.integral_same, add_zero]

/-- Restart (cocycle) identity for `scalarDuhamel`. -/
theorem scalarDuhamel_restart {c t₀ t₁ t y₀ : ℝ} (ht₀₁ : t₀ ≤ t₁) (ht₁t : t₁ ≤ t)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc t₀ t)) :
    scalarDuhamel c t₀ y₀ h t = scalarDuhamel c t₁ (scalarDuhamel c t₀ y₀ h t₁) h t := by
  rw [scalarDuhamel_def, scalarDuhamel_def, scalarDuhamel_def, mul_add, add_assoc]
  have h1 : Real.exp (c ^ 2 * (t - t₀)) * y₀ =
      Real.exp (c ^ 2 * (t - t₁)) * (Real.exp (c ^ 2 * (t₁ - t₀)) * y₀) := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h1]
  congr 1
  have hcont : ContinuousOn (fun s ↦ Real.exp (c ^ 2 * (t - s)) * h s) (Icc t₀ t) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul hh
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hcont.mono (Icc_subset_Icc_right ht₁t)).intervalIntegrable_of_Icc ht₀₁)
    ((hcont.mono (Icc_subset_Icc_left ht₀₁)).intervalIntegrable_of_Icc ht₁t)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Continuity of `scalarDuhamel c t₀ y₀ h` on `[t₀, T]` for `h` continuous on `[t₀, T]`. -/
theorem continuousOn_scalarDuhamel {c t₀ T y₀ : ℝ} (hT : t₀ ≤ T) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc t₀ T)) :
    ContinuousOn (scalarDuhamel c t₀ y₀ h) (Icc t₀ T) := by
  have hfun : scalarDuhamel c t₀ y₀ h = fun τ ↦ Real.exp (c ^ 2 * τ) *
      (Real.exp (-c ^ 2 * t₀) * y₀ + ∫ s in t₀..τ, Real.exp (-c ^ 2 * s) * h s) :=
    funext fun τ ↦ by rw [scalarDuhamel_def]; exact expDuhamel_eq_mul_primitive (c ^ 2) t₀ y₀ h τ
  rw [hfun]
  have hcont_w : ContinuousOn (fun s ↦ Real.exp (-c ^ 2 * s) * h s) (Icc t₀ T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hh
  have hint_T : IntervalIntegrable (fun s ↦ Real.exp (-c ^ 2 * s) * h s) volume t₀ T :=
    hcont_w.intervalIntegrable_of_Icc hT
  have hprim : ContinuousOn (fun τ ↦ ∫ s in t₀..τ, Real.exp (-c ^ 2 * s) * h s) (Icc t₀ T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hint_T
      (uIcc_of_le hT ▸ left_mem_Icc.mpr hT)
    rwa [uIcc_of_le hT] at hp
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
    (continuousOn_const.add hprim)

/-- Differentiability and ODE identity `y' = c² y + h` for `scalarDuhamel` on `(t₀, t₂)`. -/
theorem hasDerivAt_scalarDuhamel {c t₀ t₂ y₀ : ℝ} (_ht₀₂ : t₀ < t₂) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc t₀ t₂)) {t : ℝ} (ht : t ∈ Ioo t₀ t₂) :
    HasDerivAt (scalarDuhamel c t₀ y₀ h) (c ^ 2 * scalarDuhamel c t₀ y₀ h t + h t) t := by
  have hfun : scalarDuhamel c t₀ y₀ h =
      fun τ ↦ Real.exp (c ^ 2 * (τ - t₀)) * y₀ + ∫ s in t₀..τ, Real.exp (c ^ 2 * (τ - s)) * h s :=
    funext (scalarDuhamel_def c t₀ y₀ h)
  rw [hfun]
  exact hasDerivAt_expDuhamel hh ht

/-- `C¹` regularity of `scalarDuhamel c t₀ y₀ h` on `(t₀, t₂)` for `h` continuous on `[t₀, t₂]`. -/
theorem contDiffOn_scalarDuhamel {c t₀ t₂ y₀ : ℝ} (ht₀₂ : t₀ < t₂) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc t₀ t₂)) :
    ContDiffOn ℝ 1 (scalarDuhamel c t₀ y₀ h) (Ioo t₀ t₂) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦ (hasDerivAt_scalarDuhamel ht₀₂ hh ht).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  have hderiv : EqOn (deriv (scalarDuhamel c t₀ y₀ h))
      (fun t ↦ c ^ 2 * scalarDuhamel c t₀ y₀ h t + h t) (Ioo t₀ t₂) := fun t ht ↦
    (hasDerivAt_scalarDuhamel ht₀₂ hh ht).deriv
  exact ((continuousOn_const.mul
    ((continuousOn_scalarDuhamel ht₀₂.le hh).mono Ioo_subset_Icc_self)).add
    (hh.mono Ioo_subset_Icc_self)).congr hderiv

/-- Lipschitz continuity of `scalarDuhamel c t₀ y₀ h` on `[t₁, t₂]` for `t₀ < t₁ < t₂`. -/
theorem scalarDuhamel_lipschitzOn {c t₀ t₁ t₂ y₀ : ℝ} (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc t₀ t₂)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ₁ ∈ Icc t₁ t₂, ∀ τ₂ ∈ Icc t₁ t₂,
      |scalarDuhamel c t₀ y₀ h τ₁ - scalarDuhamel c t₀ y₀ h τ₂| ≤ C * |τ₁ - τ₂| := by
  have ht₀₂ : t₀ < t₂ := ht₀₁.trans ht₁₂
  have hcont_y : ContinuousOn (scalarDuhamel c t₀ y₀ h) (Icc t₀ t₂) :=
    continuousOn_scalarDuhamel ht₀₂.le hh
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_y
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let C : ℝ := c ^ 2 * max My 0 + max Mh 0
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hstep : ∀ a b, a ∈ Icc t₁ t₂ → b ∈ Icc t₁ t₂ → a < b →
      |scalarDuhamel c t₀ y₀ h b - scalarDuhamel c t₀ y₀ h a| ≤ C * (b - a) := by
    intro a b ha hb hab
    have hcont_ab : ContinuousOn (scalarDuhamel c t₀ y₀ h) (Icc a b) :=
      hcont_y.mono (Icc_subset_Icc (ht₀₁.le.trans ha.1) hb.2)
    have hderiv_ab : ∀ r ∈ Ioo a b, HasDerivAt (scalarDuhamel c t₀ y₀ h)
        (c ^ 2 * scalarDuhamel c t₀ y₀ h r + h r) r := fun r hr ↦
      hasDerivAt_scalarDuhamel ht₀₂ hh ⟨ht₀₁.trans_le (ha.1.trans hr.1.le), hr.2.trans_le hb.2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (scalarDuhamel c t₀ y₀ h)
      (fun r ↦ c ^ 2 * scalarDuhamel c t₀ y₀ h r + h r) hab hcont_ab hderiv_ab
    have hdiff : scalarDuhamel c t₀ y₀ h b - scalarDuhamel c t₀ y₀ h a =
        (c ^ 2 * scalarDuhamel c t₀ y₀ h ξ + h ξ) * (b - a) := by
      have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      rw [eq_div_iff hne] at hslope
      exact hslope.symm
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    refine mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr hab).le
    have hξ_mem : ξ ∈ Icc t₀ t₂ := ⟨ht₀₁.le.trans (ha.1.trans hξ.1.le), hξ.2.le.trans hb.2⟩
    have hyb : |scalarDuhamel c t₀ y₀ h ξ| ≤ max My 0 :=
      (Real.norm_eq_abs _ ▸ hMy ξ hξ_mem).trans (le_max_left _ _)
    have hhb : |h ξ| ≤ max Mh 0 := (Real.norm_eq_abs _ ▸ hMh ξ hξ_mem).trans (le_max_left _ _)
    calc |c ^ 2 * scalarDuhamel c t₀ y₀ h ξ + h ξ|
        ≤ |c ^ 2 * scalarDuhamel c t₀ y₀ h ξ| + |h ξ| := abs_add_le _ _
      _ = c ^ 2 * |scalarDuhamel c t₀ y₀ h ξ| + |h ξ| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
      _ ≤ c ^ 2 * max My 0 + max Mh 0 :=
          add_le_add (mul_le_mul_of_nonneg_left hyb (sq_nonneg c)) hhb
  refine ⟨C, hC, fun τ₁ h1 τ₂ h2 ↦ ?_⟩
  rcases lt_trichotomy τ₁ τ₂ with hlt | rfl | hlt
  · rw [abs_sub_comm, abs_sub_comm τ₁ τ₂, abs_of_pos (sub_pos.mpr hlt)]
    exact hstep τ₁ τ₂ h1 h2 hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hlt)]
    exact hstep τ₂ τ₁ h2 h1 hlt

/-! ### 2. Hölder-Forcing Parabolic Duhamel `C¹` Regularity -/

private def heatDerivKer {l : ℝ} (hl : 0 < l) (a : ℝ) (g : ℝ → DirichletH10Space l) (t s : ℝ) :
    DirichletH10Space l :=
  if hts : 0 < t - s then dirichletHeatDerivOp hl a hts (g s - g t) else 0

private lemma continuousOn_heatDerivKer_offDiag {l : ℝ} (hl : 0 < l) (a t α β : ℝ)
    {g : ℝ → DirichletH10Space l} (hg : ContinuousOn g (Icc α β)) (hβt : β < t) :
    ContinuousOn (heatDerivKer hl a g t) (Icc α β) := by
  have hδ : 0 < t - β := sub_pos.mpr hβt
  have hpair : ContinuousOn (fun s : ℝ ↦ (t - s, g s - g t)) (Icc α β) :=
    (continuousOn_const.sub continuousOn_id).prodMk (hg.sub continuousOn_const)
  have hmaps : MapsTo (fun s : ℝ ↦ (t - s, g s - g t)) (Icc α β) (Ici (t - β) ×ˢ univ) :=
    fun s hs ↦ ⟨show t - β ≤ t - s by linarith [hs.2], trivial⟩
  exact (continuousOn_dirichletHeatDerivOp_apply hl a hδ).comp hpair hmaps

private lemma intervalIntegrable_heatDerivKer {l : ℝ} (hl : 0 < l) (a : ℝ) {t₁ t₂ γ K : ℝ}
    (hγ : γ ∈ Ioc (0 : ℝ) 1) {g : ℝ → DirichletH10Space l}
    (hg_cont : ContinuousOn g (Icc t₁ t₂))
    (hg_holder : ∀ s₁ ∈ Icc t₁ t₂, ∀ s₂ ∈ Icc t₁ t₂, ‖g s₁ - g s₂‖ ≤ K * |s₁ - s₂| ^ γ)
    {t : ℝ} (ht : t ∈ Ioo t₁ t₂) :
    IntervalIntegrable (heatDerivKer hl a g t) volume t₁ t := by
  have hdom : IntervalIntegrable (fun s : ℝ ↦ K * (t - s) ^ (γ - 1)) volume t₁ t := by
    have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume (t - t₁) (t - t) :=
      intervalIntegral.intervalIntegrable_rpow' (r := γ - 1) (by linarith [hγ.1])
    have hc : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (γ - 1)) volume t₁ t := by
      simpa only [sub_sub_cancel] using hr.comp_sub_left t
    exact hc.const_mul K
  have hcont_ioo : ContinuousOn (heatDerivKer hl a g t) (Ioo t₁ t) := by
    intro s₀ hs₀
    set δ := (t - s₀) / 2
    have hβt : t - δ < t := by dsimp only [δ]; linarith [hs₀.2]
    have hcont_sub := continuousOn_heatDerivKer_offDiag hl a t t₁ (t - δ)
      (hg_cont.mono (Icc_subset_Icc_right (by linarith [hβt, ht.2]))) hβt
    have hmem_nhds : Icc t₁ (t - δ) ∈ 𝓝 s₀ :=
      Icc_mem_nhds hs₀.1 (by dsimp only [δ]; linarith [hs₀.2])
    exact (hcont_sub.continuousAt hmem_nhds).continuousWithinAt
  have hmeas : AEStronglyMeasurable (heatDerivKer hl a g t) (volume.restrict (uIoc t₁ t)) := by
    rw [uIoc_of_le ht.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hcont_ioo.aestronglyMeasurable measurableSet_Ioo
  refine hdom.mono_fun' hmeas ?_
  rw [uIoc_of_le ht.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 < t - s := sub_pos.mpr hs.2
  simp only [heatDerivKer, hts, ↓reduceDIte]
  have hh := hg_holder s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩ t ⟨ht.1.le, ht.2.le⟩
  rw [abs_sub_comm, abs_of_pos hts] at hh
  calc ‖dirichletHeatDerivOp hl a hts (g s - g t)‖
      ≤ (1 / (t - s)) * ‖g s - g t‖ := norm_dirichletHeatDerivOp_apply_le hl a hts (g s - g t)
    _ ≤ (1 / (t - s)) * (K * (t - s) ^ γ) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = K * (t - s) ^ (γ - 1) := by
        rw [Real.rpow_sub hts, Real.rpow_one]; ring

private lemma norm_integral_heatDerivKer_tail_le {l : ℝ} (hl : 0 < l) (a : ℝ) {t₁ t₂ γ K : ℝ}
    (hγ : γ ∈ Ioc (0 : ℝ) 1) {g : ℝ → DirichletH10Space l}
    (hg_cont : ContinuousOn g (Icc t₁ t₂))
    (hg_holder : ∀ s₁ ∈ Icc t₁ t₂, ∀ s₂ ∈ Icc t₁ t₂, ‖g s₁ - g s₂‖ ≤ K * |s₁ - s₂| ^ γ)
    {t ε : ℝ} (ht : t ∈ Ioo t₁ t₂) (hε : 0 < ε) (hεt : t₁ ≤ t - ε) :
    ‖∫ s in (t - ε)..t, heatDerivKer hl a g t s‖ ≤ (K / γ) * ε ^ γ := by
  have hint_ker : IntervalIntegrable (heatDerivKer hl a g t) volume (t - ε) t :=
    (intervalIntegrable_heatDerivKer hl a hγ hg_cont hg_holder ht).mono_set
      (by
        rw [uIcc_of_le (by linarith : t - ε ≤ t), uIcc_of_le ht.1.le]
        exact Icc_subset_Icc_left hεt)
  have hdom : IntervalIntegrable (fun s : ℝ ↦ K * (t - s) ^ (γ - 1)) volume (t - ε) t := by
    have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume (t - (t - ε)) (t - t) :=
      intervalIntegral.intervalIntegrable_rpow' (r := γ - 1) (by linarith [hγ.1])
    have hc : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (γ - 1)) volume (t - ε) t := by
      simpa only [sub_sub_cancel] using hr.comp_sub_left t
    exact hc.const_mul K
  have hle_ae : ∀ᵐ s ∂volume, s ∈ Ioc (t - ε) t →
      ‖heatDerivKer hl a g t s‖ ≤ K * (t - s) ^ (γ - 1) := by
    have hne : ∀ᵐ s ∂volume, s ≠ t := by
      rw [ae_iff]; simp
    filter_upwards [hne] with s hne_t hs
    have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne_t)
    simp only [heatDerivKer, hts, ↓reduceDIte]
    have hh := hg_holder s ⟨hεt.trans hs.1.le, hs.2.trans ht.2.le⟩ t ⟨ht.1.le, ht.2.le⟩
    rw [abs_sub_comm, abs_of_pos hts] at hh
    calc ‖dirichletHeatDerivOp hl a hts (g s - g t)‖
        ≤ (1 / (t - s)) * ‖g s - g t‖ := norm_dirichletHeatDerivOp_apply_le hl a hts (g s - g t)
      _ ≤ (1 / (t - s)) * (K * (t - s) ^ γ) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = K * (t - s) ^ (γ - 1) := by rw [Real.rpow_sub hts, Real.rpow_one]; ring
  have hnorm_le := (intervalIntegral.norm_integral_le_integral_norm (by linarith : t - ε ≤ t)).trans
    (intervalIntegral.integral_mono_ae_restrict (by linarith : t - ε ≤ t) hint_ker.norm hdom
      (by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        exact (ae_restrict_iff' measurableSet_Ioc).mpr hle_ae))
  have hcomp : ∫ s in (t - ε)..t, K * (t - s) ^ (γ - 1) = (K / γ) * ε ^ γ := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (γ - 1)) t, sub_self,
      sub_sub_cancel, integral_rpow (Or.inl (by linarith [hγ.1]))]
    rw [show γ - 1 + 1 = γ by ring, Real.zero_rpow hγ.1.ne', sub_zero]
    ring
  exact hnorm_le.trans_eq hcomp

private lemma continuousOn_truncHeatDerivIntegral {l : ℝ} (hl : 0 < l) (a : ℝ)
    {t₁ t₂ γ K tStar δ ε : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) (hK : 0 ≤ K)
    {g : ℝ → DirichletH10Space l} (hg_cont : ContinuousOn g (Icc t₁ t₂))
    (hg_holder : ∀ s₁ ∈ Icc t₁ t₂, ∀ s₂ ∈ Icc t₁ t₂, ‖g s₁ - g s₂‖ ≤ K * |s₁ - s₂| ^ γ)
    (hδ1 : t₁ + 2 * δ < tStar) (hδ2 : tStar + δ < t₂) (hε_pos : 0 < ε) (hε_le : ε ≤ δ) :
    ContinuousOn (fun t ↦ ∫ s in t₁..(t - ε), heatDerivKer hl a g t s)
      (Icc (tStar - δ) (tStar + δ)) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  set M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hgb : ∀ s ∈ Icc t₁ t₂, ‖g s‖ ≤ M := fun s hs ↦ (hM₀ s hs).trans (le_max_left _ _)
  let C₁ : ℝ := 2 * M / ε + 4 * M * (t₂ - t₁) / ε ^ 2
  let C₂ : ℝ := (t₂ - t₁) * K / ε
  have hstep : ∀ τ t, τ ∈ Icc (tStar - δ) (tStar + δ) → t ∈ Icc (tStar - δ) (tStar + δ) →
      τ ≤ t →
      ‖(∫ s in t₁..(t - ε), heatDerivKer hl a g t s) -
          (∫ s in t₁..(τ - ε), heatDerivKer hl a g τ s)‖ ≤
        C₁ * (t - τ) + C₂ * (t - τ) ^ γ := by
    intro τ t hτ ht hτt
    have hτ1 : t₁ ≤ τ - ε := by linarith [hτ.1]
    have ht1 : t₁ ≤ t - ε := by linarith
    have hint_t1 : IntervalIntegrable (heatDerivKer hl a g t) volume t₁ (τ - ε) :=
      (continuousOn_heatDerivKer_offDiag hl a t t₁ (τ - ε)
        (hg_cont.mono (Icc_subset_Icc_right (by linarith [hτ.2])))
        (by linarith)).intervalIntegrable_of_Icc hτ1
    have hint_t2 : IntervalIntegrable (heatDerivKer hl a g t) volume (τ - ε) (t - ε) :=
      (continuousOn_heatDerivKer_offDiag hl a t (τ - ε) (t - ε)
        (hg_cont.mono (Icc_subset_Icc hτ1 (by linarith [ht.2])))
        (by linarith)).intervalIntegrable_of_Icc (by linarith)
    have hint_τ : IntervalIntegrable (heatDerivKer hl a g τ) volume t₁ (τ - ε) :=
      (continuousOn_heatDerivKer_offDiag hl a τ t₁ (τ - ε)
        (hg_cont.mono (Icc_subset_Icc_right (by linarith [hτ.2])))
        (by linarith)).intervalIntegrable_of_Icc hτ1
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_t1 hint_t2, add_sub_right_comm,
      ← intervalIntegral.integral_sub hint_t1 hint_τ]
    have htail : ‖∫ s in (τ - ε)..(t - ε), heatDerivKer hl a g t s‖ ≤ (2 * M / ε) * (t - τ) := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M / ε)
        (a := τ - ε) (b := t - ε) (f := heatDerivKer hl a g t) fun s hs ↦ by
          rw [uIoc_of_le (by linarith)] at hs
          have hts : ε ≤ t - s := by linarith [hs.2]
          have hts_pos : 0 < t - s := hε_pos.trans_le hts
          simp only [heatDerivKer, hts_pos, ↓reduceDIte]
          have hgs : ‖g s - g t‖ ≤ 2 * M := (norm_sub_le _ _).trans <| by
            have h1 := hgb s ⟨hτ1.trans hs.1.le, by linarith [hs.2, ht.2]⟩
            have h2 := hgb t ⟨by linarith [ht.1], by linarith [ht.2]⟩
            linarith
          calc ‖dirichletHeatDerivOp hl a hts_pos (g s - g t)‖
              ≤ (1 / (t - s)) * ‖g s - g t‖ :=
                norm_dirichletHeatDerivOp_apply_le hl a hts_pos (g s - g t)
            _ ≤ (1 / ε) * (2 * M) :=
                mul_le_mul (one_div_le_one_div_of_le hε_pos hts) hgs (norm_nonneg _) (by positivity)
            _ = 2 * M / ε := by ring
      rwa [show t - ε - (τ - ε) = t - τ by ring, abs_of_nonneg (sub_nonneg.mpr hτt)] at hb
    have hmain : ‖∫ s in t₁..(τ - ε), heatDerivKer hl a g t s - heatDerivKer hl a g τ s‖ ≤
        (4 * M * (t₂ - t₁) / ε ^ 2) * (t - τ) + C₂ * (t - τ) ^ γ := by
      set B := (K / ε) * (t - τ) ^ γ + (4 * M / ε ^ 2) * (t - τ)
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
        (a := t₁) (b := τ - ε) (f := fun s ↦ heatDerivKer hl a g t s - heatDerivKer hl a g τ s)
        fun s hs ↦ by
          rw [uIoc_of_le hτ1] at hs
          have hτs : ε ≤ τ - s := by linarith [hs.2]
          have hτs_pos : 0 < τ - s := hε_pos.trans_le hτs
          have hts : ε ≤ t - s := by linarith
          have hts_pos : 0 < t - s := hε_pos.trans_le hts
          simp only [heatDerivKer, hts_pos, hτs_pos, ↓reduceDIte]
          have hdecomp : dirichletHeatDerivOp hl a hts_pos (g s - g t) -
                dirichletHeatDerivOp hl a hτs_pos (g s - g τ) =
              dirichletHeatDerivOp hl a hts_pos (g τ - g t) +
                (dirichletHeatDerivOp hl a hts_pos - dirichletHeatDerivOp hl a hτs_pos)
                  (g s - g τ) := by
            simp only [map_sub, sub_apply]
            abel
          rw [hdecomp]
          have hp1 : ‖dirichletHeatDerivOp hl a hts_pos (g τ - g t)‖ ≤ (K / ε) * (t - τ) ^ γ := by
            have hh := hg_holder τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
              t ⟨by linarith [ht.1], by linarith [ht.2]⟩
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτt)] at hh
            calc ‖dirichletHeatDerivOp hl a hts_pos (g τ - g t)‖
                ≤ (1 / (t - s)) * ‖g τ - g t‖ :=
                  norm_dirichletHeatDerivOp_apply_le hl a hts_pos (g τ - g t)
              _ ≤ (1 / ε) * (K * (t - τ) ^ γ) :=
                  mul_le_mul (one_div_le_one_div_of_le hε_pos hts) hh (norm_nonneg _)
                    (by positivity)
              _ = (K / ε) * (t - τ) ^ γ := by ring
          have hp2 : ‖(dirichletHeatDerivOp hl a hts_pos - dirichletHeatDerivOp hl a hτs_pos)
                (g s - g τ)‖ ≤ (4 * M / ε ^ 2) * (t - τ) := by
            have hgs : ‖g s - g τ‖ ≤ 2 * M := (norm_sub_le _ _).trans <| by
              have h1 := hgb s ⟨hs.1.le, by linarith [hs.2, hτ.2]⟩
              have h2 := hgb τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
              linarith
            have hop : ‖dirichletHeatDerivOp hl a hts_pos - dirichletHeatDerivOp hl a hτs_pos‖ ≤
                2 * (t - τ) / ε ^ 2 := by
              calc _ ≤ 2 * ((t - s) - (τ - s)) / (τ - s) ^ 2 :=
                    norm_dirichletHeatDerivOp_sub_le hl a hτs_pos hts_pos (by linarith)
                _ = 2 * (t - τ) / (τ - s) ^ 2 := by ring
                _ ≤ 2 * (t - τ) / ε ^ 2 := by
                    have hsq : ε ^ 2 ≤ (τ - s) ^ 2 := pow_le_pow_left₀ hε_pos.le hτs 2
                    exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hε_pos) hsq
            refine (ContinuousLinearMap.le_opNorm _ (g s - g τ)).trans ?_
            calc _ ≤ (2 * (t - τ) / ε ^ 2) * (2 * M) :=
                  mul_le_mul hop hgs (norm_nonneg _) (by positivity)
              _ = (4 * M / ε ^ 2) * (t - τ) := by ring
          exact (norm_add_le _ _).trans (add_le_add hp1 hp2)
      rw [abs_of_nonneg (sub_nonneg.mpr hτ1)] at hb
      have hB_nn : 0 ≤ B := by
        dsimp only [B]; have := Real.rpow_nonneg (sub_nonneg.mpr hτt) γ; positivity
      calc _ ≤ B * (τ - ε - t₁) := hb
        _ ≤ B * (t₂ - t₁) := mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hB_nn
        _ = (4 * M * (t₂ - t₁) / ε ^ 2) * (t - τ) + C₂ * (t - τ) ^ γ := by
            dsimp only [B, C₂]; ring
    calc _ ≤ ‖∫ s in t₁..(τ - ε), heatDerivKer hl a g t s - heatDerivKer hl a g τ s‖ +
            ‖∫ s in (τ - ε)..(t - ε), heatDerivKer hl a g t s‖ := norm_add_le _ _
      _ ≤ C₁ * (t - τ) + C₂ * (t - τ) ^ γ := by dsimp only [C₁]; linarith
  rw [Metric.continuousOn_iff]
  intro τ hτ r hr
  let φ : ℝ → ℝ := fun t ↦ C₁ * |t - τ| + C₂ * |t - τ| ^ γ
  have hφ_cont : Continuous φ :=
    (continuous_const.mul (continuous_id.sub continuous_const).abs).add
      (continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const
        fun _ ↦ Or.inr hγ.1.le))
  have hφ0 : φ τ = 0 := by simp [φ, Real.zero_rpow hγ.1.ne']
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuous_iff.mp hφ_cont τ r hr
  refine ⟨η, hη_pos, fun t ht hdist ↦ ?_⟩
  have hφ_lt : φ t < r := by
    have h := hη t hdist
    have ht12 : 0 ≤ t₂ - t₁ := by linarith [hδ1, hδ2, hε_pos, hε_le]
    have hnn : 0 ≤ φ t := by
      dsimp only [φ]
      have h1 : 0 ≤ C₁ := by dsimp only [C₁]; positivity
      have h2 : 0 ≤ C₂ := by dsimp only [C₂]; positivity
      have h3 : 0 ≤ |t - τ| ^ γ := Real.rpow_nonneg (abs_nonneg _) γ
      positivity
    rwa [hφ0, Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
  rw [dist_eq_norm]
  rcases le_total τ t with hle | hle
  · refine (hstep τ t hτ ht hle).trans_lt ?_
    rwa [show φ t = C₁ * (t - τ) + C₂ * (t - τ) ^ γ by
      dsimp only [φ]; rw [abs_of_nonneg (sub_nonneg.mpr hle)]] at hφ_lt
  · rw [norm_sub_rev]
    refine (hstep t τ ht hτ hle).trans_lt ?_
    rwa [show φ t = C₁ * (τ - t) + C₂ * (τ - t) ^ γ by
      dsimp only [φ]; rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]] at hφ_lt

private lemma continuousOn_heatDerivIntegral {l : ℝ} (hl : 0 < l) (a : ℝ) {t₁ t₂ γ K : ℝ}
    (hγ : γ ∈ Ioc (0 : ℝ) 1) (hK : 0 ≤ K) {g : ℝ → DirichletH10Space l}
    (hg_cont : ContinuousOn g (Icc t₁ t₂))
    (hg_holder : ∀ s₁ ∈ Icc t₁ t₂, ∀ s₂ ∈ Icc t₁ t₂, ‖g s₁ - g s₂‖ ≤ K * |s₁ - s₂| ^ γ) :
    ContinuousOn (fun t ↦ ∫ s in t₁..t, heatDerivKer hl a g t s) (Ioo t₁ t₂) := by
  intro tStar htStar
  let δ : ℝ := min ((tStar - t₁) / 3) ((t₂ - tStar) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith [htStar.1]) (by linarith [htStar.2])
  have hδ1 : t₁ + 2 * δ < tStar := by linarith [min_le_left ((tStar - t₁) / 3) ((t₂ - tStar) / 2)]
  have hδ2 : tStar + δ < t₂ := by linarith [min_le_right ((tStar - t₁) / 3) ((t₂ - tStar) / 2)]
  let ε : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_le : ∀ n, ε n ≤ δ := fun n ↦ div_le_self hδ_pos.le (by linarith)
  let F : ℕ → ℝ → DirichletH10Space l := fun n t ↦ ∫ s in t₁..(t - ε n), heatDerivKer hl a g t s
  have hF_cont : ∀ n, ContinuousOn (F n) (Icc (tStar - δ) (tStar + δ)) := fun n ↦
    continuousOn_truncHeatDerivIntegral hl a hγ hK hg_cont hg_holder hδ1 hδ2 (hε_pos n) (hε_le n)
  have hunif : TendstoUniformlyOn F (fun t ↦ ∫ s in t₁..t, heatDerivKer hl a g t s) atTop
      (Icc (tStar - δ) (tStar + δ)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro r hr
    have htend0 : Tendsto (fun n : ℕ ↦ (K / γ) * (ε n) ^ γ) atTop (𝓝 0) := by
      have hdiv : Tendsto ε atTop (𝓝 0) := by
        simpa only [ε] using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hrpow : Tendsto (fun n : ℕ ↦ (ε n) ^ γ) atTop (𝓝 ((0 : ℝ) ^ γ)) :=
        (Real.continuous_rpow_const hγ.1.le).continuousAt.tendsto.comp hdiv
      rw [Real.zero_rpow hγ.1.ne'] at hrpow
      simpa only [mul_zero] using hrpow.const_mul (K / γ)
    filter_upwards [htend0.eventually (Iio_mem_nhds hr)] with n hn t ht
    rw [dist_eq_norm]
    have ht_ioo : t ∈ Ioo t₁ t₂ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hεt : t₁ ≤ t - ε n := by linarith [ht.1, hε_le n]
    have hint_all := intervalIntegrable_heatDerivKer hl a hγ hg_cont hg_holder ht_ioo
    have hint1 := hint_all.mono_set (by
      rw [uIcc_of_le hεt, uIcc_of_le ht_ioo.1.le]
      exact Icc_subset_Icc_right (by linarith [hε_pos n]))
    have hint2 := hint_all.mono_set (by
      rw [uIcc_of_le (by linarith [hε_pos n] : t - ε n ≤ t), uIcc_of_le ht_ioo.1.le]
      exact Icc_subset_Icc_left hεt)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_left]
    exact (norm_integral_heatDerivKer_tail_le hl a hγ hg_cont hg_holder ht_ioo (hε_pos n)
      hεt).trans_lt hn
  have hcont_Icc : ContinuousOn (fun t ↦ ∫ s in t₁..t, heatDerivKer hl a g t s)
      (Icc (tStar - δ) (tStar + δ)) :=
    hunif.continuousOn (Frequently.of_forall hF_cont)
  exact (hcont_Icc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

private lemma inner_heatDeriv_formula {l : ℝ} (hl : 0 < l) (a : ℝ) {t₁ t₂ γ K : ℝ}
    (hγ : γ ∈ Ioc (0 : ℝ) 1) (x₁ : DirichletH10Space l)
    {g : ℝ → DirichletH10Space l} (hg_cont : ContinuousOn g (Icc t₁ t₂))
    (hg_holder : ∀ s₁ ∈ Icc t₁ t₂, ∀ s₂ ∈ Icc t₁ t₂, ‖g s₁ - g s₂‖ ≤ K * |s₁ - s₂| ^ γ)
    {t : ℝ} (ht : t ∈ Ioo t₁ t₂) (k : ℕ) :
    let W : ℝ → DirichletH10Space l := fun τ ↦
      (if hτ : 0 < τ - t₁ then dirichletHeatDerivOp hl a hτ x₁ else 0) +
        dirichletHeatOp hl a (τ - t₁) (g τ) + ∫ s in t₁..τ, heatDerivKer hl a g τ s
    ⟪W t, dirichletSinMode hl k⟫_ℝ =
      -(dirichletDecayRate l a k) * ⟪dirichletDuhamel hl a t₁ x₁ g t, dirichletSinMode hl k⟫_ℝ +
        ⟪g t, dirichletSinMode hl k⟫_ℝ := by
  dsimp only
  set μ := dirichletDecayRate l a k
  have ht1 : 0 < t - t₁ := sub_pos.mpr ht.1
  rw [inner_add_left, inner_add_left]
  simp only [ht1, ↓reduceDIte, inner_dirichletHeatDerivOp_dirichletSinMode]
  rw [inner_dirichletHeatOp_dirichletSinMode hl a ht1.le,
    inner_dirichletDuhamel_dirichletSinMode hl a t₁ x₁ ht.1.le
      (hg_cont.mono (Icc_subset_Icc_right ht.2.le)) k]
  let L : DirichletH10Space l →L[ℝ] ℝ := innerSL ℝ (dirichletSinMode hl k)
  have hL : ∀ u : DirichletH10Space l, L u = ⟪u, dirichletSinMode hl k⟫_ℝ := fun u ↦ by
    dsimp only [L]; rw [innerSL_apply_apply, real_inner_comm]
  have hint_ker := intervalIntegrable_heatDerivKer hl a hγ hg_cont hg_holder ht
  rw [← hL (∫ s in t₁..t, heatDerivKer hl a g t s), ← L.intervalIntegral_comp_comm hint_ker]
  have hcongr : ∫ s in t₁..t, L (heatDerivKer hl a g t s) =
      ∫ s in t₁..t, (-μ * Real.exp (-μ * (t - s))) * (⟪g s, dirichletSinMode hl k⟫_ℝ -
        ⟪g t, dirichletSinMode hl k⟫_ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp
    filter_upwards [hne] with s hne_t hs
    rw [uIoc_of_le ht.1.le] at hs
    have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne_t)
    rw [hL, heatDerivKer]
    simp only [hts, ↓reduceDIte, inner_dirichletHeatDerivOp_dirichletSinMode, inner_sub_left]
    rfl
  rw [hcongr]
  have hgs_cont : ContinuousOn (fun s ↦ ⟪g s, dirichletSinMode hl k⟫_ℝ) (Icc t₁ t) :=
    (L.continuous.continuousOn.comp (hg_cont.mono (Icc_subset_Icc_right ht.2.le))
      (mapsTo_univ _ _)).congr fun s _ ↦ (hL (g s)).symm
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-μ * (t - s))) (Icc t₁ t) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hi1 : IntervalIntegrable
      (fun s ↦ -μ * (Real.exp (-μ * (t - s)) * ⟪g s, dirichletSinMode hl k⟫_ℝ)) volume t₁ t :=
    (continuousOn_const.mul (hexp_cont.mul hgs_cont)).intervalIntegrable_of_Icc ht.1.le
  have hi2 : IntervalIntegrable
      (fun s ↦ (-μ * Real.exp (-μ * (t - s))) * ⟪g t, dirichletSinMode hl k⟫_ℝ) volume t₁ t :=
    ((continuousOn_const.mul hexp_cont).mul continuousOn_const).intervalIntegrable_of_Icc ht.1.le
  have hsplit : ∫ s in t₁..t, (-μ * Real.exp (-μ * (t - s))) *
        (⟪g s, dirichletSinMode hl k⟫_ℝ - ⟪g t, dirichletSinMode hl k⟫_ℝ) =
      (∫ s in t₁..t, -μ * (Real.exp (-μ * (t - s)) * ⟪g s, dirichletSinMode hl k⟫_ℝ)) -
        ∫ s in t₁..t, (-μ * Real.exp (-μ * (t - s))) * ⟪g t, dirichletSinMode hl k⟫_ℝ := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  have hftc : ∫ s in t₁..t, μ * Real.exp (-μ * (t - s)) = 1 - Real.exp (-μ * (t - t₁)) := by
    have hder : ∀ s ∈ uIcc t₁ t,
        HasDerivAt (fun r ↦ Real.exp (-μ * (t - r))) (μ * Real.exp (-μ * (t - s))) s := by
      intro s _
      have harg : HasDerivAt (fun r : ℝ ↦ -μ * (t - r)) μ s := by
        simpa only [id_eq, zero_sub, mul_neg, mul_one, neg_neg] using
          ((hasDerivAt_const s t).fun_sub (hasDerivAt_id' s)).const_mul (-μ)
      simpa only [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (-μ * (t - s))).comp s harg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((continuousOn_const.mul hexp_cont).intervalIntegrable_of_Icc ht.1.le)]
    simp
  have h2_eval : ∫ s in t₁..t, (-μ * Real.exp (-μ * (t - s))) * ⟪g t, dirichletSinMode hl k⟫_ℝ =
      -(1 - Real.exp (-μ * (t - t₁))) * ⟪g t, dirichletSinMode hl k⟫_ℝ := by
    have hrew : (fun s ↦ (-μ * Real.exp (-μ * (t - s))) * ⟪g t, dirichletSinMode hl k⟫_ℝ) =
        fun s ↦ (-⟪g t, dirichletSinMode hl k⟫_ℝ) * (μ * Real.exp (-μ * (t - s))) :=
      funext fun _ ↦ by ring
    rw [hrew, intervalIntegral.integral_const_mul, hftc]; ring
  rw [hsplit, intervalIntegral.integral_const_mul, h2_eval]
  ring

/-- **`C¹` time regularity and modal PDE identity for `dirichletDuhamel` under Hölder forcing**.
If `0 < l`, `t₁ < t₂`, `γ ∈ (0, 1]`, and `g` is continuous and `γ`-Hölder on `[t₁, t₂]`, then
`x := dirichletDuhamel hl a t₁ x₁ g` is `C¹` on `(t₁, t₂)` and satisfies
`⟪x'(t) - g(t), e_k⟫_ℝ = -dirichletDecayRate l a k * ⟪x(t), e_k⟫_ℝ` for all `t ∈ (t₁, t₂)` and
all `k : ℕ`. -/
theorem contDiffOn_and_modal_deriv_dirichletDuhamel
    {l a t₁ t₂ γ K : ℝ} (hl : 0 < l) (ht₁₂ : t₁ < t₂)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hK : 0 ≤ K)
    (x₁ : DirichletH10Space l) {g : ℝ → DirichletH10Space l}
    (hg_cont : ContinuousOn g (Set.Icc t₁ t₂))
    (hg_holder : ∀ s₁ ∈ Set.Icc t₁ t₂, ∀ s₂ ∈ Set.Icc t₁ t₂,
      ‖g s₁ - g s₂‖ ≤ K * |s₁ - s₂| ^ γ) :
    ContDiffOn ℝ 1 (dirichletDuhamel hl a t₁ x₁ g) (Set.Ioo t₁ t₂) ∧
    ∀ t ∈ Set.Ioo t₁ t₂,
      HasDerivAt (dirichletDuhamel hl a t₁ x₁ g)
        (deriv (dirichletDuhamel hl a t₁ x₁ g) t) t ∧
      ∀ k : ℕ, ⟪deriv (dirichletDuhamel hl a t₁ x₁ g) t - g t, dirichletSinMode hl k⟫_ℝ =
        -(dirichletDecayRate l a k) *
          ⟪dirichletDuhamel hl a t₁ x₁ g t, dirichletSinMode hl k⟫_ℝ := by
  let x : ℝ → DirichletH10Space l := dirichletDuhamel hl a t₁ x₁ g
  let W : ℝ → DirichletH10Space l := fun τ ↦
    (if hτ : 0 < τ - t₁ then dirichletHeatDerivOp hl a hτ x₁ else 0) +
      dirichletHeatOp hl a (τ - t₁) (g τ) + ∫ s in t₁..τ, heatDerivKer hl a g τ s
  have hW_cont : ContinuousOn W (Ioo t₁ t₂) := by
    have h1 : ContinuousOn (fun τ ↦ if hτ : 0 < τ - t₁ then dirichletHeatDerivOp hl a hτ x₁ else 0)
        (Ioo t₁ t₂) := by
      intro τ₀ hτ₀
      set δ := (τ₀ - t₁) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith [hτ₀.1]
      have hpair : ContinuousOn (fun τ : ℝ ↦ (τ - t₁, x₁)) (Icc (t₁ + δ) t₂) :=
        (continuousOn_id.sub continuousOn_const).prodMk continuousOn_const
      have hmaps : MapsTo (fun τ : ℝ ↦ (τ - t₁, x₁)) (Icc (t₁ + δ) t₂) (Ici δ ×ˢ univ) :=
        fun τ hτ ↦ ⟨show δ ≤ τ - t₁ by linarith [hτ.1], trivial⟩
      exact (((continuousOn_dirichletHeatDerivOp_apply hl a hδ).comp hpair hmaps).continuousAt
        (Icc_mem_nhds (by dsimp only [δ]; linarith [hτ₀.1]) hτ₀.2)).continuousWithinAt
    have h2 : ContinuousOn (fun τ ↦ dirichletHeatOp hl a (τ - t₁) (g τ)) (Ioo t₁ t₂) :=
      (continuous_dirichletHeatOp_apply hl a).continuousOn.comp
        ((continuousOn_id.sub continuousOn_const).prodMk (hg_cont.mono Ioo_subset_Icc_self))
        (mapsTo_univ _ _)
    have h3 := continuousOn_heatDerivIntegral hl a hγ hK hg_cont hg_holder
    exact (h1.add h2).add h3
  set t_a := (t₁ + t₂) / 2
  have hta_mem : t_a ∈ Ioo t₁ t₂ := ⟨by dsimp only [t_a]; linarith, by dsimp only [t_a]; linarith⟩
  have hrep : ∀ t ∈ Ioo t₁ t₂, x t = x t_a + ∫ s in t_a..t, W s := fun t ht ↦ by
    have hsub : uIcc t_a t ⊆ Ioo t₁ t₂ := by
      rcases le_total t_a t with hle | hle
      · rw [uIcc_of_le hle]; exact fun s hs ↦ ⟨hta_mem.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
      · rw [uIcc_of_ge hle]; exact fun s hs ↦ ⟨ht.1.trans_le hs.1, hs.2.trans_lt hta_mem.2⟩
    have hW_int : IntervalIntegrable W volume t_a t := (hW_cont.mono hsub).intervalIntegrable
    refine eq_of_inner_dirichletSinMode_eq hl fun k ↦ ?_
    let L : DirichletH10Space l →L[ℝ] ℝ := innerSL ℝ (dirichletSinMode hl k)
    have hL : ∀ u : DirichletH10Space l, L u = ⟪u, dirichletSinMode hl k⟫_ℝ := fun u ↦ by
      dsimp only [L]; rw [innerSL_apply_apply, real_inner_comm]
    rw [inner_add_left, ← hL (∫ s in t_a..t, W s), ← L.intervalIntegral_comp_comm hW_int]
    have hgs_cont : ContinuousOn (fun s ↦ ⟪g s, dirichletSinMode hl k⟫_ℝ) (Icc t₁ t₂) :=
      (L.continuous.continuousOn.comp hg_cont (mapsTo_univ _ _)).congr fun s _ ↦ (hL (g s)).symm
    let u_k : ℝ → ℝ := fun τ ↦ ⟪x τ, dirichletSinMode hl k⟫_ℝ
    have hu_k_eq : ∀ τ ∈ Ioo t₁ t₂, u_k τ =
        Real.exp (-dirichletDecayRate l a k * (τ - t₁)) * ⟪x₁, dirichletSinMode hl k⟫_ℝ +
          ∫ s in t₁..τ, Real.exp (-dirichletDecayRate l a k * (τ - s)) *
            ⟪g s, dirichletSinMode hl k⟫_ℝ := fun τ hτ ↦
      inner_dirichletDuhamel_dirichletSinMode hl a t₁ x₁ hτ.1.le
        (hg_cont.mono (Icc_subset_Icc_right hτ.2.le)) k
    have hder_u : ∀ s ∈ uIcc t_a t, HasDerivAt u_k (L (W s)) s := fun s hs ↦ by
      have hs_ioo : s ∈ Ioo t₁ t₂ := hsub hs
      have hhd := hasDerivAt_expDuhamel (α := -dirichletDecayRate l a k)
        (y₀ := ⟪x₁, dirichletSinMode hl k⟫_ℝ) hgs_cont hs_ioo
      have hev : u_k =ᶠ[𝓝 s] fun τ ↦
          Real.exp (-dirichletDecayRate l a k * (τ - t₁)) * ⟪x₁, dirichletSinMode hl k⟫_ℝ +
            ∫ r in t₁..τ, Real.exp (-dirichletDecayRate l a k * (τ - r)) *
              ⟪g r, dirichletSinMode hl k⟫_ℝ :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs_ioo.1 hs_ioo.2) hu_k_eq
      refine (hhd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [hL, inner_heatDeriv_formula hl a hγ x₁ hg_cont hg_holder hs_ioo k, ← hu_k_eq s hs_ioo]
    have hLw_int : IntervalIntegrable (fun s ↦ L (W s)) volume t_a t :=
      (L.continuous.continuousOn.comp (hW_cont.mono hsub) (mapsTo_univ _ _)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder_u hLw_int
    dsimp only [u_k] at hftc
    linarith
  have hhasDeriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt x (W t) t := fun t ht ↦ by
    have hW_int : IntervalIntegrable W volume t_a t := by
      have hsub : uIcc t_a t ⊆ Ioo t₁ t₂ := by
        rcases le_total t_a t with hle | hle
        · rw [uIcc_of_le hle]; exact fun s hs ↦ ⟨hta_mem.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
        · rw [uIcc_of_ge hle]; exact fun s hs ↦ ⟨ht.1.trans_le hs.1, hs.2.trans_lt hta_mem.2⟩
      exact (hW_cont.mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter W (𝓝 t) volume :=
      hW_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hint_der := intervalIntegral.integral_hasDerivAt_right hW_int hmeas
      (hW_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2))
    have hsum_der : HasDerivAt (fun τ ↦ x t_a + ∫ s in t_a..τ, W s) (W t) t := by
      simpa only [zero_add] using (hasDerivAt_const t (x t_a)).fun_add hint_der
    exact hsum_der.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hrep)
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht ↦ (hhasDeriv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hW_cont.congr fun t ht ↦ (hhasDeriv t ht).deriv
  · have hd := hhasDeriv t ht
    refine ⟨hd.deriv ▸ hd, fun k ↦ ?_⟩
    rw [inner_sub_left, hd.deriv, inner_heatDeriv_formula hl a hγ x₁ hg_cont hg_holder ht k]
    ring

end PaperLib.SemilinearParabolicODE

end
