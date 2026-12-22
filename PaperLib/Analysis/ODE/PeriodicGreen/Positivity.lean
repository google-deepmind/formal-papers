module

public import PaperLib.Analysis.ODE.PeriodicGreen.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Topology.Instances.Real.TwistedExtension

/-!
# Positivity Criteria for Second-Order Periodic Green's Functions

Positivity criteria for the canonical `ω`-periodic Green's function `ODE.periodicGreen` of
`u''(t) + p(t) u'(t) + l(t) u(t) = h(t)` with continuous `ω`-periodic coefficients (`0 < ω`):

1. **First-order factorization**: `ODE.firstOrderPeriodicGreen`,
   `ODE.firstOrderPeriodicSol_eq_integral`, `ODE.isPositivePeriodicGreen_of_factorization`, and
   `ODE.isPositivePeriodicGreen_factorization_const_two_one`.
2. **Chu–Fan–Torres criterion**: `ODE.periodicWeightExp` (`ς`), `ODE.periodicWeightWindow` (`ς₁`),
   integrating-factor orthogonality, 1D Hopf strong maximum principle, strict Lyapunov inequality
   `ODE.lyapunov_strict_gt_four`, and `ODE.isPositivePeriodicGreen_of_chuFanTorres`.

## Main declarations

- `ODE.firstOrderPeriodicGreen`, `ODE.firstOrderPeriodicGreen_pos`,
  `ODE.firstOrderPeriodicSol_eq_integral`, `ODE.firstOrderPeriodicSol_eq_zero_of_homog`,
  `ODE.isPeriodicNonresonant_of_factorization`,
  `ODE.periodicGreen_eq_integral_firstOrderPeriodicGreen`,
  `ODE.isPositivePeriodicGreen_of_factorization`.
- `ODE.periodicWeightExp`, `ODE.periodicWeightWindow`,
  `ODE.integral_add_mul_periodicWeightExp_eq_zero`,
  `ODE.eq_zero_of_nonneg_of_eq_zero_of_ode_le`, `ODE.lyapunov_strict_gt_four`,
  `ODE.isPeriodicNonresonant_of_chuFanTorres`, `ODE.periodicSol_pos_of_chuFanTorres`,
  `ODE.periodicGreen_nonneg_of_chuFanTorres`, `ODE.isPositivePeriodicGreen_of_chuFanTorres`.
- `ODE.isPositivePeriodicGreen_factorization_const_two_one`.

## References

* Xiaoxiao Cui, Yonghui Xia, *Second-order differential equation with indefinite and repulsive
  singularities*, arXiv:2204.03908 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace ODE

/-! ### 1. First-Order Factorization Positivity Criterion -/

section Factorization

/-- First-order `ω`-periodic Green's kernel `G_a(t, s)` for `v'(t) + a(t) v(t) = g(t)`,
defined using `A(τ) = ∫ r in 0..τ, a r`. -/
@[expose]
def firstOrderPeriodicGreen (ω : ℝ) (a : ℝ → ℝ) (t s : ℝ) : ℝ :=
  let A : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, a r
  if s ≤ t then Real.exp (A ω - (A t - A s)) / (Real.exp (A ω) - 1)
  else Real.exp (A s - A t) / (Real.exp (A ω) - 1)

/-- Defining formula for `ODE.firstOrderPeriodicGreen`. -/
theorem firstOrderPeriodicGreen_def (ω : ℝ) (a : ℝ → ℝ) (t s : ℝ) :
    firstOrderPeriodicGreen ω a t s =
      let A : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, a r
      if s ≤ t then Real.exp (A ω - (A t - A s)) / (Real.exp (A ω) - 1)
      else Real.exp (A s - A t) / (Real.exp (A ω) - 1) := rfl

@[simp, grind =]
theorem firstOrderPeriodicGreen_of_le {ω : ℝ} {a : ℝ → ℝ} {t s : ℝ} (h : s ≤ t) :
    firstOrderPeriodicGreen ω a t s =
      Real.exp ((∫ r in (0 : ℝ)..ω, a r) -
        ((∫ r in (0 : ℝ)..t, a r) - ∫ r in (0 : ℝ)..s, a r)) /
        (Real.exp (∫ r in (0 : ℝ)..ω, a r) - 1) := by
  simp [firstOrderPeriodicGreen_def, h]

@[simp, grind =]
theorem firstOrderPeriodicGreen_of_lt {ω : ℝ} {a : ℝ → ℝ} {t s : ℝ} (h : t < s) :
    firstOrderPeriodicGreen ω a t s =
      Real.exp ((∫ r in (0 : ℝ)..s, a r) - ∫ r in (0 : ℝ)..t, a r) /
        (Real.exp (∫ r in (0 : ℝ)..ω, a r) - 1) := by
  simp [firstOrderPeriodicGreen_def, not_le.mpr h]

/-- Strict positivity of `ODE.firstOrderPeriodicGreen ω a t s` when `0 < ∫ r in 0..ω, a r`. -/
theorem firstOrderPeriodicGreen_pos {ω : ℝ} {a : ℝ → ℝ}
    (ha_int : 0 < ∫ r in (0 : ℝ)..ω, a r) (t s : ℝ) :
    0 < firstOrderPeriodicGreen ω a t s := by
  have hden : 0 < Real.exp (∫ r in (0 : ℝ)..ω, a r) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr ha_int)
  rw [firstOrderPeriodicGreen_def]
  split_ifs <;> exact div_pos (Real.exp_pos _) hden

/-- Green integral representation on `[0, ω]` for any `ω`-periodic `C¹` solution `v` of
`v'(t) + a(t) v(t) = g(t)` when `0 < ∫ r in 0..ω, a r`. -/
theorem firstOrderPeriodicSol_eq_integral {ω : ℝ} {a g v : ℝ → ℝ}
    (ha_cont : Continuous a) (ha_int : 0 < ∫ r in (0 : ℝ)..ω, a r)
    (hg_cont : Continuous g) (hv_c1 : ContDiff ℝ 1 v) (hv_per : Function.Periodic v ω)
    (hv_ode : ∀ t : ℝ, deriv v t + a t * v t = g t) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    v t = ∫ s in (0 : ℝ)..ω, firstOrderPeriodicGreen ω a t s * g s := by
  let A : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, a r
  have hA_deriv : ∀ τ : ℝ, HasDerivAt A (a τ) τ := fun τ ↦
    (ha_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun τ ↦ (hA_deriv τ).continuousAt
  have heA_deriv : ∀ τ : ℝ, HasDerivAt (fun r ↦ Real.exp (A r) * v r)
      (Real.exp (A τ) * g τ) τ := fun τ ↦ by
    have hv_d : HasDerivAt v (deriv v τ) τ := (hv_c1.differentiable one_ne_zero τ).hasDerivAt
    refine ((hA_deriv τ).exp.mul hv_d).congr_deriv ?_
    calc Real.exp (A τ) * a τ * v τ + Real.exp (A τ) * deriv v τ
        = Real.exp (A τ) * (deriv v τ + a τ * v τ) := by ring
      _ = Real.exp (A τ) * g τ := by rw [hv_ode τ]
  have heA_int : Continuous fun r ↦ Real.exp (A r) * g r :=
    (Real.continuous_exp.comp hA_cont).mul hg_cont
  have hftc : ∀ τ : ℝ, Real.exp (A τ) * v τ - v 0 = ∫ s in (0 : ℝ)..τ, Real.exp (A s) * g s :=
    fun τ ↦ by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ)
        (fun s _ ↦ heA_deriv s) (heA_int.intervalIntegrable 0 τ)
      simp only [A, intervalIntegral.integral_same, Real.exp_zero, one_mul] at h
      exact h.symm
  have hden_pos : 0 < Real.exp (A ω) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha_int)
  have hv0 : v 0 = (∫ s in (0 : ℝ)..ω, Real.exp (A s) * g s) / (Real.exp (A ω) - 1) := by
    have hω_eq := hftc ω
    rw [show v ω = v 0 by simpa using hv_per 0] at hω_eq
    exact eq_div_of_mul_eq hden_pos.ne' (by linarith)
  have hsplit : (∫ s in (0 : ℝ)..ω, Real.exp (A s) * g s) =
      (∫ s in (0 : ℝ)..t, Real.exp (A s) * g s) + ∫ s in t..ω, Real.exp (A s) * g s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (heA_int.intervalIntegrable 0 t) (heA_int.intervalIntegrable t ω)).symm
  have hlow : (∫ s in (0 : ℝ)..t, firstOrderPeriodicGreen ω a t s * g s) =
      Real.exp (-A t) * (Real.exp (A ω) / (Real.exp (A ω) - 1)) *
        ∫ s in (0 : ℝ)..t, Real.exp (A s) * g s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs
    rw [firstOrderPeriodicGreen_of_le hs.2, show A ω - (A t - A s) = -A t + A ω + A s by ring,
      Real.exp_add, Real.exp_add]
    ring
  have hup : (∫ s in t..ω, firstOrderPeriodicGreen ω a t s * g s) =
      Real.exp (-A t) / (Real.exp (A ω) - 1) * ∫ s in t..ω, Real.exp (A s) * g s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.2] at hs
    rw [firstOrderPeriodicGreen_of_lt hs.1, sub_eq_add_neg, add_comm, Real.exp_add]
    ring
  have hG_low_int :
      IntervalIntegrable (fun s ↦ firstOrderPeriodicGreen ω a t s * g s) volume 0 t :=
    ((by fun_prop : Continuous fun s ↦
      Real.exp (A ω - (A t - A s)) / (Real.exp (A ω) - 1) * g s).intervalIntegrable
      0 t).congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs; dsimp only; rw [firstOrderPeriodicGreen_of_le hs.2])
  have hG_up_int :
      IntervalIntegrable (fun s ↦ firstOrderPeriodicGreen ω a t s * g s) volume t ω :=
    ((by fun_prop : Continuous fun s ↦
      Real.exp (A s - A t) / (Real.exp (A ω) - 1) * g s).intervalIntegrable t ω).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
        rw [uIoc_of_le ht.2] at hs; dsimp only; rw [firstOrderPeriodicGreen_of_lt hs.1])
  rw [← intervalIntegral.integral_add_adjacent_intervals hG_low_int hG_up_int, hlow, hup]
  have hvt : v t = Real.exp (-A t) * (v 0 + ∫ s in (0 : ℝ)..t, Real.exp (A s) * g s) := by
    have ht_eq := hftc t
    rw [show v t = Real.exp (-A t) * (Real.exp (A t) * v t) by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul],
      show Real.exp (A t) * v t = v 0 + ∫ s in (0 : ℝ)..t, Real.exp (A s) * g s by linarith]
  rw [hvt, hv0, hsplit]; field_simp [hden_pos.ne']; ring

/-- Uniqueness of the trivial `ω`-periodic `C¹` solution to the homogeneous equation
`v' + a v = 0` when `0 < ∫ r in 0..ω, a r`. -/
theorem firstOrderPeriodicSol_eq_zero_of_homog {ω : ℝ} {a v : ℝ → ℝ}
    (hω : 0 < ω) (ha_cont : Continuous a) (ha_int : 0 < ∫ r in (0 : ℝ)..ω, a r)
    (hv_c1 : ContDiff ℝ 1 v) (hv_per : Function.Periodic v ω)
    (hv_ode : ∀ t : ℝ, deriv v t + a t * v t = 0) : v = 0 := by
  ext t
  obtain ⟨y, hy, hyeq⟩ := hv_per.exists_mem_Ico₀ hω t
  rw [hyeq, firstOrderPeriodicSol_eq_integral ha_cont ha_int continuous_const hv_c1 hv_per
    hv_ode (Ico_subset_Icc_self hy)]
  simp

private lemma nonneg_on_Icc_of_forall_periodic_integral_nonneg {ω : ℝ} (hω : 0 < ω) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 ω))
    (hnonneg : ∀ h : ℝ → ℝ, Continuous h → Function.Periodic h ω → (∀ s, 0 ≤ h s) →
      0 ≤ ∫ s in (0 : ℝ)..ω, f s * h s) :
    ∀ s ∈ Icc 0 ω, 0 ≤ f s := by
  by_contra hnot
  push Not at hnot
  obtain ⟨s₀, hs₀, hfs₀⟩ := hnot
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hf s₀ hs₀) (-(f s₀) / 2) (by linarith)
  let c : ℝ := max 0 (s₀ - δ / 2)
  let d : ℝ := min ω (s₀ + δ / 2)
  have hc0 : 0 ≤ c := le_max_left _ _
  have hdω : d ≤ ω := min_le_left _ _
  have hcd : c < d := by
    refine max_lt (lt_min hω (by linarith [hs₀.1])) (lt_min (by linarith [hs₀.2]) (by linarith))
  have hf_neg : ∀ s ∈ Icc c d, f s < 0 := fun s hs ↦ by
    have hs_Icc : s ∈ Icc 0 ω := ⟨hc0.trans hs.1, hs.2.trans hdω⟩
    have hdist : dist s s₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right 0 (s₀ - δ / 2), hs.1],
        by linarith [min_le_right ω (s₀ + δ / 2), hs.2]⟩
    have hfd := hball hs_Icc hdist
    rw [Real.dist_eq, abs_lt] at hfd
    linarith
  let bump₀ : ℝ → ℝ := fun s ↦ max 0 ((s - c) * (d - s))
  have hbump_cont : Continuous bump₀ := continuous_const.max
    ((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id))
  obtain ⟨h, hh_cont, hh_tw, hh_eq⟩ := TauCeti.exists_continuous_add_eq_apply_eqOn
    hω (Homeomorph.refl ℝ) hbump_cont.continuousOn (by
      simp [bump₀, max_eq_left (show (0 - c) * (d - 0) ≤ 0 by nlinarith),
        max_eq_left (show (ω - c) * (d - ω) ≤ 0 by nlinarith)])
  have hh_per : Function.Periodic h ω := hh_tw
  have hh_nn : ∀ t : ℝ, 0 ≤ h t := fun t ↦ by
    obtain ⟨y, hy, hyeq⟩ := hh_per.exists_mem_Ico₀ hω t
    rw [hyeq, hh_eq (Ico_subset_Icc_self hy)]; exact le_max_left _ _
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..ω, f s * h s := hnonneg h hh_cont hh_per hh_nn
  have hint_pos : 0 < ∫ s in (0 : ℝ)..ω, -(f s * h s) := by
    refine intervalIntegral.integral_pos hω (hf.mul hh_cont.continuousOn).neg (fun s hs ↦ ?_) ?_
    · rw [hh_eq ⟨hs.1.le, hs.2⟩]
      by_cases hmem : s ∈ Icc c d
      · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hf_neg s hmem).le (le_max_left _ _))
      · have hb0 : bump₀ s = 0 := by
          rcases not_and_or.mp hmem with hlt | hgt <;>
            exact max_eq_left (by nlinarith [not_le.mp ‹_›])
        simp [hb0]
    · set m : ℝ := (c + d) / 2
      have hm_cd : m ∈ Ioo c d := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have hm_Icc : m ∈ Icc 0 ω := ⟨hc0.trans hm_cd.1.le, hm_cd.2.le.trans hdω⟩
      refine ⟨m, hm_Icc, neg_pos.mpr
        (mul_neg_of_neg_of_pos (hf_neg m (Ioo_subset_Icc_self hm_cd)) ?_)⟩
      rw [hh_eq hm_Icc]
      exact lt_max_of_lt_right (mul_pos (sub_pos.mpr hm_cd.1) (sub_pos.mpr hm_cd.2))
  rw [intervalIntegral.integral_neg] at hint_pos
  linarith

private lemma factorization_comp_eq {ω : ℝ} {p l a₁ a₂ u : ℝ → ℝ}
    (hl_cont : Continuous l) (ha₁_per : Function.Periodic a₁ ω)
    (ha₂_cont : Continuous a₂) (ha₁_deriv : ∀ t : ℝ, HasDerivAt a₁ (l t - a₁ t * a₂ t) t)
    (hsum : ∀ t : ℝ, a₁ t + a₂ t = p t) (hu_c2 : ContDiff ℝ 2 u) (hu_per : Function.Periodic u ω) :
    ContDiff ℝ 1 (fun t ↦ deriv u t + a₁ t * u t) ∧
      Function.Periodic (fun t ↦ deriv u t + a₁ t * u t) ω ∧
      ∀ t : ℝ, deriv (fun s ↦ deriv u s + a₁ s * u s) t + a₂ t * (deriv u t + a₁ t * u t) =
        iteratedDeriv 2 u t + p t * deriv u t + l t * u t := by
  have ha₁_c1 : ContDiff ℝ 1 a₁ := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (ha₁_deriv t).differentiableAt, by
      rw [show deriv a₁ = fun t ↦ l t - a₁ t * a₂ t from funext fun t ↦ (ha₁_deriv t).deriv]
      exact hl_cont.sub
        ((continuous_iff_continuousAt.mpr fun t ↦ (ha₁_deriv t).continuousAt).mul ha₂_cont)⟩
  have hdu_c1 : ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := 1)).mp hu_c2).2.2
  refine ⟨hdu_c1.add (ha₁_c1.mul (hu_c2.of_le (by decide))),
    hu_per.deriv.add (ha₁_per.mul hu_per), fun t ↦ ?_⟩
  have hd_v : HasDerivAt (fun s ↦ deriv u s + a₁ s * u s)
      (deriv (deriv u) t + ((l t - a₁ t * a₂ t) * u t + a₁ t * deriv u t)) t :=
    ((hdu_c1.differentiable one_ne_zero t).hasDerivAt).add
      ((ha₁_deriv t).mul (hu_c2.differentiable (by decide) t).hasDerivAt)
  rw [hd_v.deriv, iteratedDeriv_succ, iteratedDeriv_one, ← hsum t]; ring

private lemma firstOrderPeriodicGreen_bdd_Icc {ω c d : ℝ} {a : ℝ → ℝ}
    (ha_cont : Continuous a) (ha_int : 0 < ∫ r in (0 : ℝ)..ω, a r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, |firstOrderPeriodicGreen ω a t s| ≤ C := by
  let A : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, a r
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun τ ↦
    (ha_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt.continuousAt
  have hden : 0 < Real.exp (A ω) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha_int)
  rcases lt_or_ge d c with hdc | hcd
  · exact ⟨0, le_rfl, fun t ht ↦ absurd (ht.1.trans ht.2) hdc.not_ge⟩
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hA_cont.continuousOn (s := Icc c d))
    let C : ℝ := max (Real.exp (A ω + 2 * M)) (Real.exp (2 * M)) / (Real.exp (A ω) - 1)
    refine ⟨C, by positivity, fun t ht s hs ↦ ?_⟩
    have hAt : |A t| ≤ M := hM t ht
    have hAs : |A s| ≤ M := hM s hs
    rw [abs_of_pos (firstOrderPeriodicGreen_pos ha_int t s), firstOrderPeriodicGreen_def]
    split_ifs
    · refine div_le_div_of_nonneg_right ((Real.exp_le_exp.mpr ?_).trans (le_max_left _ _)) hden.le
      linarith [(abs_le.mp hAt).1, (abs_le.mp hAs).2]
    · refine div_le_div_of_nonneg_right ((Real.exp_le_exp.mpr ?_).trans (le_max_right _ _)) hden.le
      linarith [(abs_le.mp hAt).1, (abs_le.mp hAs).2]

private lemma measurable_firstOrderPeriodicGreen_prod {ω : ℝ} {a : ℝ → ℝ} (ha_cont : Continuous a) :
    Measurable (fun q : ℝ × ℝ ↦ firstOrderPeriodicGreen ω a q.1 q.2) := by
  have hA_cont : Continuous fun τ ↦ ∫ r in (0 : ℝ)..τ, a r := continuous_iff_continuousAt.mpr
    fun τ ↦ (ha_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt.continuousAt
  simp_rw [firstOrderPeriodicGreen_def]
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    ((Real.continuous_exp.comp (continuous_const.sub
      ((hA_cont.comp continuous_fst).sub (hA_cont.comp continuous_snd)))).div_const _).measurable
    ((Real.continuous_exp.comp
      ((hA_cont.comp continuous_snd).sub (hA_cont.comp continuous_fst))).div_const _).measurable

private lemma measurable_firstOrderPeriodicGreen_snd {ω : ℝ} {a : ℝ → ℝ}
    (ha_cont : Continuous a) (t : ℝ) : Measurable (fun s ↦ firstOrderPeriodicGreen ω a t s) :=
  (measurable_firstOrderPeriodicGreen_prod ha_cont).comp
    (continuous_const.prodMk continuous_id).measurable

/-- Periodic nonresonance under first-order factorization (`a₁ + a₂ = p`, `a₁' + a₁ a₂ = l`,
`0 < ∫₀^ω a₁`, `0 < ∫₀^ω a₂`). -/
theorem isPeriodicNonresonant_of_factorization {ω : ℝ} {p l a₁ a₂ : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (ha₁_per : Function.Periodic a₁ ω) (ha₂_cont : Continuous a₂)
    (ha₁_deriv : ∀ t : ℝ, HasDerivAt a₁ (l t - a₁ t * a₂ t) t)
    (hsum : ∀ t : ℝ, a₁ t + a₂ t = p t)
    (ha₁_int : 0 < ∫ t in (0 : ℝ)..ω, a₁ t) (ha₂_int : 0 < ∫ t in (0 : ℝ)..ω, a₂ t) :
    IsPeriodicNonresonant ω p l := by
  rw [isPeriodicNonresonant_iff_forall_eq_zero hω hp_cont hp_per hl_cont hl_per]
  intro u hu_c2 hu_per hu_ode
  have ha₁_cont : Continuous a₁ :=
    continuous_iff_continuousAt.mpr fun t ↦ (ha₁_deriv t).continuousAt
  obtain ⟨hv_c1, hv_per, hv_eq⟩ :=
    factorization_comp_eq hl_cont ha₁_per ha₂_cont ha₁_deriv hsum hu_c2 hu_per
  have hv_zero := firstOrderPeriodicSol_eq_zero_of_homog hω ha₂_cont ha₂_int hv_c1 hv_per fun t ↦ by
    rw [hv_eq t, hu_ode t]
  exact firstOrderPeriodicSol_eq_zero_of_homog hω ha₁_cont ha₁_int
    (hu_c2.of_le (by decide)) hu_per fun t ↦ congrFun hv_zero t

/-- Exact integral product formula for `ODE.periodicGreen ω p l t s` on `[0, ω] × [0, ω]` under
first-order factorization. -/
theorem periodicGreen_eq_integral_firstOrderPeriodicGreen {ω : ℝ} {p l a₁ a₂ : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (ha₁_per : Function.Periodic a₁ ω) (ha₂_cont : Continuous a₂)
    (ha₁_deriv : ∀ t : ℝ, HasDerivAt a₁ (l t - a₁ t * a₂ t) t)
    (hsum : ∀ t : ℝ, a₁ t + a₂ t = p t)
    (ha₁_int : 0 < ∫ t in (0 : ℝ)..ω, a₁ t) (ha₂_int : 0 < ∫ t in (0 : ℝ)..ω, a₂ t)
    {t s : ℝ} (ht : t ∈ Icc 0 ω) (hs : s ∈ Icc 0 ω) :
    periodicGreen ω p l t s =
      ∫ τ in (0 : ℝ)..ω, firstOrderPeriodicGreen ω a₁ t τ * firstOrderPeriodicGreen ω a₂ τ s := by
  have ha₁_cont : Continuous a₁ :=
    continuous_iff_continuousAt.mpr fun τ ↦ (ha₁_deriv τ).continuousAt
  have hres := isPeriodicNonresonant_of_factorization hω hp_cont hp_per hl_cont hl_per
    ha₁_per ha₂_cont ha₁_deriv hsum ha₁_int ha₂_int
  let Gtilde : ℝ → ℝ := fun r ↦
    ∫ τ in (0 : ℝ)..ω, firstOrderPeriodicGreen ω a₁ t τ * firstOrderPeriodicGreen ω a₂ τ r
  have hGtilde_cont : Continuous Gtilde := by
    refine continuous_iff_continuousAt.mpr fun s₀ ↦ ?_
    let c := min 0 (s₀ - 1)
    let d := max ω (s₀ + 1)
    obtain ⟨C₁, _, hC₁⟩ := firstOrderPeriodicGreen_bdd_Icc (c := 0) (d := ω) ha₁_cont ha₁_int
    obtain ⟨C₂, _, hC₂⟩ := firstOrderPeriodicGreen_bdd_Icc (c := c) (d := d) ha₂_cont ha₂_int
    let A₂ : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, a₂ r
    have hA₂_cont : Continuous A₂ := continuous_iff_continuousAt.mpr fun τ ↦
      (ha₂_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt.continuousAt
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C₁ * C₂) ?_ ?_
      intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall fun r ↦ ?_
      exact ((measurable_firstOrderPeriodicGreen_snd ha₁_cont t).mul
        ((measurable_firstOrderPeriodicGreen_prod ha₂_cont).comp
          (continuous_id.prodMk continuous_const).measurable)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds s₀ zero_lt_one] with r hr
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
      refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
      rw [uIoc_of_le hω.le] at hτ
      have hτ_Icc : τ ∈ Icc 0 ω := ⟨hτ.1.le, hτ.2⟩
      have hτ_cd : τ ∈ Icc c d := ⟨(min_le_left _ _).trans hτ.1.le, hτ.2.trans (le_max_left _ _)⟩
      have hr_cd : r ∈ Icc c d := ⟨(min_le_right _ _).trans (by linarith),
        (by linarith : r ≤ s₀ + 1).trans (le_max_right _ _)⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC₁ t ht τ hτ_Icc) (hC₂ τ hτ_cd r hr_cd) (abs_nonneg _)
        ((abs_nonneg _).trans (hC₁ t ht τ hτ_Icc))
    · filter_upwards [volume.ae_ne s₀] with τ hne _
      refine ContinuousAt.mul continuousAt_const ?_
      rcases lt_or_gt_of_ne hne with hτs | hsτ
      · have h_ev : (fun r ↦ firstOrderPeriodicGreen ω a₂ τ r) =ᶠ[𝓝 s₀]
            fun r ↦ Real.exp (A₂ r - A₂ τ) / (Real.exp (A₂ ω) - 1) := by
          filter_upwards [Ioi_mem_nhds hτs] with r hr
          exact firstOrderPeriodicGreen_of_lt hr
        exact (((Real.continuous_exp.comp
          (hA₂_cont.sub continuous_const)).div_const _).continuousAt).congr h_ev.symm
      · have h_ev : (fun r ↦ firstOrderPeriodicGreen ω a₂ τ r) =ᶠ[𝓝 s₀]
            fun r ↦ Real.exp (A₂ ω - (A₂ τ - A₂ r)) / (Real.exp (A₂ ω) - 1) := by
          filter_upwards [Iio_mem_nhds hsτ] with r hr
          exact firstOrderPeriodicGreen_of_le hr.le
        exact (((Real.continuous_exp.comp (continuous_const.sub
          (continuous_const.sub hA₂_cont))).div_const _).continuousAt).congr h_ev.symm
  have hint_eq : ∀ h : ℝ → ℝ, Continuous h → Function.Periodic h ω →
      ∫ r in (0 : ℝ)..ω, (periodicGreen ω p l t r - Gtilde r) * h r = 0 := by
    intro h hh_cont hh_per
    let u := periodicSol ω p l h
    have hu_c2 := contDiff_periodicSol hω hp_cont hp_per hl_cont hl_per hh_cont hh_per hres
    obtain ⟨hv_c1, hv_per, hv_eq⟩ :=
      factorization_comp_eq hl_cont ha₁_per ha₂_cont ha₁_deriv hsum hu_c2 u.periodic
    have hv_ode : ∀ τ : ℝ, deriv (fun s ↦ deriv u s + a₁ s * u s) τ +
        a₂ τ * (deriv u τ + a₁ τ * u τ) = h τ := fun τ ↦ by
      rw [hv_eq τ]
      exact iteratedDeriv_two_periodicSol hω hp_cont hp_per hl_cont hl_per hh_cont hh_per hres τ
    have hu_int : u t = ∫ τ in (0 : ℝ)..ω, firstOrderPeriodicGreen ω a₁ t τ *
        ∫ r in (0 : ℝ)..ω, firstOrderPeriodicGreen ω a₂ τ r * h r := by
      rw [firstOrderPeriodicSol_eq_integral ha₁_cont ha₁_int hv_c1.continuous
        (hu_c2.of_le (by decide)) u.periodic (fun _ ↦ rfl) ht]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
      rw [uIoc_of_le hω.le] at hτ
      rw [firstOrderPeriodicSol_eq_integral ha₂_cont ha₂_int hh_cont hv_c1 hv_per hv_ode
        ⟨hτ.1.le, hτ.2⟩]
    have hu_G := periodicSol_apply_eq_integral hω hp_cont hp_per hl_cont hl_per hh_cont hh_per
      hres ht
    have hFubini : (∫ τ in (0 : ℝ)..ω, firstOrderPeriodicGreen ω a₁ t τ *
          ∫ r in (0 : ℝ)..ω, firstOrderPeriodicGreen ω a₂ τ r * h r) =
        ∫ r in (0 : ℝ)..ω, Gtilde r * h r := by
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [MeasureTheory.intervalIntegral_intervalIntegral_swap ?_]
      · refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [show (fun τ ↦ firstOrderPeriodicGreen ω a₁ t τ *
            (firstOrderPeriodicGreen ω a₂ τ r * h r)) =
          fun τ ↦ (firstOrderPeriodicGreen ω a₁ t τ * firstOrderPeriodicGreen ω a₂ τ r) * h r
          from funext fun _ ↦ by ring, intervalIntegral.integral_mul_const]
      · obtain ⟨C₁, _, hC₁⟩ := firstOrderPeriodicGreen_bdd_Icc (c := 0) (d := ω) ha₁_cont ha₁_int
        obtain ⟨C₂, _, hC₂⟩ := firstOrderPeriodicGreen_bdd_Icc (c := 0) (d := ω) ha₂_cont ha₂_int
        obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hh_cont.continuousOn (s := Icc 0 ω))
        refine Measure.integrableOn_of_bounded (M := C₁ * (C₂ * H))
          (by rw [Measure.volume_eq_prod, Measure.prod_prod]
              exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne)
          (((measurable_firstOrderPeriodicGreen_snd ha₁_cont t).comp measurable_fst).mul
            ((measurable_firstOrderPeriodicGreen_prod ha₂_cont).mul
              (hh_cont.measurable.comp measurable_snd)) |>.aestronglyMeasurable) ?_
        rw [uIoc_of_le hω.le, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
        refine Filter.Eventually.of_forall fun q hq ↦ ?_
        have hq1 : q.1 ∈ Icc 0 ω := ⟨hq.1.1.le, hq.1.2⟩
        have hq2 : q.2 ∈ Icc 0 ω := ⟨hq.2.1.le, hq.2.2⟩
        change |firstOrderPeriodicGreen ω a₁ t q.1 *
            (firstOrderPeriodicGreen ω a₂ q.1 q.2 * h q.2)| ≤ C₁ * (C₂ * H)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hC₁ t ht q.1 hq1) (mul_le_mul (hC₂ q.1 hq1 q.2 hq2) (hH q.2 hq2)
          (abs_nonneg _) ((abs_nonneg _).trans (hC₂ q.1 hq1 q.2 hq2))) (by positivity)
          ((abs_nonneg _).trans (hC₁ t ht q.1 hq1))
    have hcont_G : Continuous fun r ↦ periodicGreen ω p l t r * h r :=
      ((continuous_periodicGreen hp_cont hl_cont hres).comp
        (continuous_const.prodMk continuous_id)).mul hh_cont
    have hcont_Gt : Continuous fun r ↦ Gtilde r * h r := hGtilde_cont.mul hh_cont
    have hdiff : (∫ r in (0 : ℝ)..ω, periodicGreen ω p l t r * h r - Gtilde r * h r) = 0 := by
      rw [intervalIntegral.integral_sub (hcont_G.intervalIntegrable 0 ω)
        (hcont_Gt.intervalIntegrable 0 ω), ← hu_G, hu_int, hFubini, sub_self]
    exact (intervalIntegral.integral_congr fun r _ ↦ by ring).trans hdiff
  have hf_cont : Continuous fun r ↦ periodicGreen ω p l t r - Gtilde r :=
    ((continuous_periodicGreen hp_cont hl_cont hres).comp
      (continuous_const.prodMk continuous_id)).sub hGtilde_cont
  have hge := nonneg_on_Icc_of_forall_periodic_integral_nonneg hω hf_cont.continuousOn
    (fun h hc hp _ ↦ (hint_eq h hc hp).ge) s hs
  have hle := nonneg_on_Icc_of_forall_periodic_integral_nonneg hω hf_cont.neg.continuousOn
    (fun h hc hp _ ↦ by
      rw [show (∫ r in (0 : ℝ)..ω, (-(fun r ↦ periodicGreen ω p l t r - Gtilde r)) r * h r) =
          -(∫ r in (0 : ℝ)..ω, (periodicGreen ω p l t r - Gtilde r) * h r) by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun r _ ↦ by simp only [Pi.neg_apply]; ring,
        hint_eq h hc hp, neg_zero]) s hs
  exact le_antisymm (sub_nonpos.mp (neg_nonneg.mp hle)) (sub_nonneg.mp hge)

/-- **First-order factorization positivity criterion**: if `u'' + p u' + l u` factors as
`(u' + a₁ u)' + a₂ (u' + a₁ u)` with `0 < ∫₀^ω a₁` and `0 < ∫₀^ω a₂`, then the periodic problem
is nonresonant and its canonical periodic Green's kernel is strictly positive on `[0, ω]^2`. -/
theorem isPositivePeriodicGreen_of_factorization {ω : ℝ} {p l a₁ a₂ : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (ha₁_per : Function.Periodic a₁ ω) (ha₂_cont : Continuous a₂)
    (ha₁_deriv : ∀ t : ℝ, HasDerivAt a₁ (l t - a₁ t * a₂ t) t)
    (hsum : ∀ t : ℝ, a₁ t + a₂ t = p t)
    (ha₁_int : 0 < ∫ t in (0 : ℝ)..ω, a₁ t) (ha₂_int : 0 < ∫ t in (0 : ℝ)..ω, a₂ t) :
    IsPositivePeriodicGreen ω p l := by
  have ha₁_cont : Continuous a₁ :=
    continuous_iff_continuousAt.mpr fun t ↦ (ha₁_deriv t).continuousAt
  refine ⟨isPeriodicNonresonant_of_factorization hω hp_cont hp_per hl_cont hl_per
    ha₁_per ha₂_cont ha₁_deriv hsum ha₁_int ha₂_int, fun t ht s hs ↦ ?_⟩
  rw [periodicGreen_eq_integral_firstOrderPeriodicGreen hω hp_cont hp_per hl_cont hl_per
    ha₁_per ha₂_cont ha₁_deriv hsum ha₁_int ha₂_int ht hs]
  refine intervalIntegral.intervalIntegral_pos_of_pos ?_ (fun τ ↦ mul_pos
    (firstOrderPeriodicGreen_pos ha₁_int t τ) (firstOrderPeriodicGreen_pos ha₂_int τ s)) hω
  obtain ⟨C₁, _, hC₁⟩ := firstOrderPeriodicGreen_bdd_Icc (c := 0) (d := ω) ha₁_cont ha₁_int
  obtain ⟨C₂, _, hC₂⟩ := firstOrderPeriodicGreen_bdd_Icc (c := 0) (d := ω) ha₂_cont ha₂_int
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hω.le]
  refine Measure.integrableOn_of_bounded (M := C₁ * C₂) measure_Ioc_lt_top.ne
    ((measurable_firstOrderPeriodicGreen_snd ha₁_cont t).mul
      ((measurable_firstOrderPeriodicGreen_prod ha₂_cont).comp
        (continuous_id.prodMk continuous_const).measurable)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun τ hτ ↦ by
    change |firstOrderPeriodicGreen ω a₁ t τ * firstOrderPeriodicGreen ω a₂ τ s| ≤ C₁ * C₂
    rw [abs_mul]
    exact mul_le_mul (hC₁ t ht τ ⟨hτ.1.le, hτ.2⟩) (hC₂ τ ⟨hτ.1.le, hτ.2⟩ s hs) (abs_nonneg _)
      ((abs_nonneg _).trans (hC₁ t ht τ ⟨hτ.1.le, hτ.2⟩))

end Factorization

/-! ### 2. Exponential Weights, Strong Maximum Principle, and Chu–Fan–Torres Criterion -/

section ChuFanTorres

/-- Exponential integrating factor `ς(q)(t) = exp (∫ s in 0..t, q s)`. -/
@[expose]
def periodicWeightExp (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, q s)

/-- Defining formula for `ODE.periodicWeightExp`. -/
theorem periodicWeightExp_def (q : ℝ → ℝ) (t : ℝ) :
    periodicWeightExp q t = Real.exp (∫ s in (0 : ℝ)..t, q s) := rfl

@[simp, grind =]
theorem periodicWeightExp_zero (q : ℝ → ℝ) : periodicWeightExp q 0 = 1 := by
  simp [periodicWeightExp_def]

/-- Strict positivity `0 < ODE.periodicWeightExp q t`. -/
theorem periodicWeightExp_pos (q : ℝ → ℝ) (t : ℝ) : 0 < periodicWeightExp q t :=
  Real.exp_pos _

/-- Reciprocal cancellation `ODE.periodicWeightExp (-q) t * ODE.periodicWeightExp q t = 1`. -/
theorem periodicWeightExp_neg_mul_self (q : ℝ → ℝ) (t : ℝ) :
    periodicWeightExp (-q) t * periodicWeightExp q t = 1 := by
  rw [periodicWeightExp_def, periodicWeightExp_def, ← Real.exp_add,
    show (∫ s in (0 : ℝ)..t, (-q) s) = -(∫ s in (0 : ℝ)..t, q s) from intervalIntegral.integral_neg,
    neg_add_cancel, Real.exp_zero]

/-- Continuity of `ODE.periodicWeightExp q` when `q` is continuous. -/
theorem continuous_periodicWeightExp {q : ℝ → ℝ} (hq : Continuous q) :
    Continuous (periodicWeightExp q) :=
  Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive (fun a b ↦ hq.intervalIntegrable a b) 0)

/-- Differentiability of `ODE.periodicWeightExp q` with derivative `q t * periodicWeightExp q t`. -/
theorem hasDerivAt_periodicWeightExp {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    HasDerivAt (periodicWeightExp q) (q t * periodicWeightExp q t) t :=
  ((hq.integral_hasStrictDerivAt 0 t).hasDerivAt.exp :
    HasDerivAt (fun x ↦ Real.exp (∫ s in (0 : ℝ)..x, q s)) _ t).congr_deriv (mul_comm _ _)

/-- Periodicity multiplier formula `ς(q)(t + ω) = ς(q)(ω) * ς(q)(t)` for continuous
`ω`-periodic `q`. -/
theorem periodicWeightExp_add_period {ω : ℝ} {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω) (t : ℝ) :
    periodicWeightExp q (t + ω) = periodicWeightExp q ω * periodicWeightExp q t := by
  have hcomp := intervalIntegral.integral_comp_add_right q ω (a := (0 : ℝ)) (b := t)
  simp only [zero_add] at hcomp
  rw [periodicWeightExp_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hq_cont.intervalIntegrable 0 ω) (hq_cont.intervalIntegrable ω (t + ω)),
    ← hcomp, intervalIntegral.integral_congr fun s _ ↦ hq_per s, Real.exp_add,
    periodicWeightExp_def, periodicWeightExp_def]

/-- Windowed weight `ς₁(q)(t) = ς(q)(ω) ∫₀^t ς(q) + ∫_t^ω ς(q)`. -/
@[expose]
def periodicWeightWindow (ω : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  periodicWeightExp q ω * (∫ s in (0 : ℝ)..t, periodicWeightExp q s) +
    ∫ s in t..ω, periodicWeightExp q s

/-- Defining formula for `ODE.periodicWeightWindow`. -/
theorem periodicWeightWindow_def (ω : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    periodicWeightWindow ω q t =
      periodicWeightExp q ω * (∫ s in (0 : ℝ)..t, periodicWeightExp q s) +
        ∫ s in t..ω, periodicWeightExp q s := rfl

/-- Sliding-window representation `ς₁(q)(t) = ∫ s in t..(t + ω), ς(q) s` for continuous
`ω`-periodic `q`. -/
theorem periodicWeightWindow_eq_integral {ω : ℝ} {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω) (t : ℝ) :
    periodicWeightWindow ω q t = ∫ s in t..(t + ω), periodicWeightExp q s := by
  have hadd : (∫ s in t..(t + ω), periodicWeightExp q s) =
      (∫ s in t..ω, periodicWeightExp q s) + ∫ s in ω..(t + ω), periodicWeightExp q s :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_periodicWeightExp hq_cont).intervalIntegrable t ω)
      ((continuous_periodicWeightExp hq_cont).intervalIntegrable ω (t + ω))).symm
  have hshift : (∫ s in ω..(t + ω), periodicWeightExp q s) =
      periodicWeightExp q ω * ∫ s in (0 : ℝ)..t, periodicWeightExp q s := by
    have hcomp := intervalIntegral.integral_comp_add_right (periodicWeightExp q) ω
      (a := (0 : ℝ)) (b := t)
    simp only [zero_add] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ periodicWeightExp_add_period hq_cont hq_per s
  rw [periodicWeightWindow_def, hadd, hshift, add_comm]

/-- Strict positivity `0 < ODE.periodicWeightWindow ω q t` for `0 < ω` and continuous
`ω`-periodic `q`. -/
theorem periodicWeightWindow_pos {ω : ℝ} {q : ℝ → ℝ}
    (hω : 0 < ω) (hq_cont : Continuous q) (hq_per : Function.Periodic q ω) (t : ℝ) :
    0 < periodicWeightWindow ω q t := by
  rw [periodicWeightWindow_eq_integral hq_cont hq_per t]
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_periodicWeightExp hq_cont).intervalIntegrable t (t + ω))
    (periodicWeightExp_pos q) (by linarith)

/-- Differentiability of `ODE.periodicWeightWindow ω q` with derivative
`(ς(q)(ω) - 1) * ς(q)(t)`. -/
theorem hasDerivAt_periodicWeightWindow {ω : ℝ} {q : ℝ → ℝ} (hq_cont : Continuous q) (t : ℝ) :
    HasDerivAt (periodicWeightWindow ω q)
      ((periodicWeightExp q ω - 1) * periodicWeightExp q t) t := by
  have hς := continuous_periodicWeightExp hq_cont
  rw [show periodicWeightWindow ω q = fun r ↦
      (periodicWeightExp q ω - 1) * (∫ s in (0 : ℝ)..r, periodicWeightExp q s) +
        ∫ s in (0 : ℝ)..ω, periodicWeightExp q s from funext fun r ↦ by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hς.intervalIntegrable (μ := volume) 0 r) (hς.intervalIntegrable r ω)
    rw [periodicWeightWindow_def]; linarith]
  exact ((hς.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul
    (periodicWeightExp q ω - 1)).add_const (∫ s in (0 : ℝ)..ω, periodicWeightExp q s)

/-- Continuity of `ODE.periodicWeightWindow ω q` when `q` is continuous. -/
theorem continuous_periodicWeightWindow {ω : ℝ} {q : ℝ → ℝ} (hq_cont : Continuous q) :
    Continuous (periodicWeightWindow ω q) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_periodicWeightWindow hq_cont t).continuousAt

private lemma periodic_mul_periodicWeightWindow {ω : ℝ} {p : ℝ → ℝ}
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω) :
    Function.Periodic (fun t ↦ periodicWeightExp p t * periodicWeightWindow ω (-p) t) ω :=
  fun t ↦ by
    dsimp only
    have hp_neg_per : Function.Periodic (-p) ω := fun x ↦ by simp [hp_per x]
    rw [periodicWeightExp_add_period hp_cont hp_per t,
      periodicWeightWindow_eq_integral hp_cont.neg hp_neg_per (t + ω),
      periodicWeightWindow_eq_integral hp_cont.neg hp_neg_per t,
      ← intervalIntegral.integral_comp_add_right (periodicWeightExp (-p)) ω (a := t) (b := t + ω),
      show (∫ x in t..(t + ω), periodicWeightExp (-p) (x + ω)) =
        periodicWeightExp (-p) ω * ∫ x in t..(t + ω), periodicWeightExp (-p) x by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦
          periodicWeightExp_add_period hp_cont.neg hp_neg_per x,
      show (periodicWeightExp p ω * periodicWeightExp p t) *
        (periodicWeightExp (-p) ω * ∫ x in t..(t + ω), periodicWeightExp (-p) x) =
        (periodicWeightExp (-p) ω * periodicWeightExp p ω) *
          (periodicWeightExp p t * ∫ x in t..(t + ω), periodicWeightExp (-p) x) by ring,
      periodicWeightExp_neg_mul_self, one_mul]

/-- Integrating-factor orthogonality: for continuous `ω`-periodic `p` and `f ∈ C_ω²`,
`∫₀^ω (f'' + p f') ς(p) ς₁(-p) = 0`. -/
theorem integral_add_mul_periodicWeightExp_eq_zero {ω : ℝ} {p f : ℝ → ℝ}
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hf_c2 : ContDiff ℝ 2 f) (hf_per : Function.Periodic f ω) :
    ∫ s in (0 : ℝ)..ω,
      (iteratedDeriv 2 f s + p s * deriv f s) *
        periodicWeightExp p s * periodicWeightWindow ω (-p) s = 0 := by
  let u : ℝ → ℝ := fun s ↦ deriv f s * periodicWeightExp p s
  let u' : ℝ → ℝ := fun s ↦ (iteratedDeriv 2 f s + p s * deriv f s) * periodicWeightExp p s
  let v : ℝ → ℝ := periodicWeightWindow ω (-p)
  let v' : ℝ → ℝ := fun s ↦ (periodicWeightExp (-p) ω - 1) * periodicWeightExp (-p) s
  have hdu_c1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf_c2).2.2
  have hu_deriv : ∀ s ∈ [[(0 : ℝ), ω]], HasDerivAt u (u' s) s := fun s _ ↦ by
    have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hdu_c1.differentiable one_ne_zero s).hasDerivAt
    exact (hd1.mul (hasDerivAt_periodicWeightExp hp_cont s)).congr_deriv (by dsimp only [u']; ring)
  have hu'_cont : Continuous u' :=
    ((hdu_c1.continuous_deriv le_rfl |>.congr (fun s ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one])).add
      (hp_cont.mul hdu_c1.continuous)).mul (continuous_periodicWeightExp hp_cont)
  have hv'_cont : Continuous v' := continuous_const.mul (continuous_periodicWeightExp hp_cont.neg)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := v) (u' := v')
    (fun s _ ↦ hasDerivAt_periodicWeightWindow hp_cont.neg s) hu_deriv
    (hv'_cont.intervalIntegrable 0 ω) (hu'_cont.intervalIntegrable 0 ω)
  have hbnd : v ω * u ω = v 0 * u 0 := by
    dsimp only [v, u]
    have hper_prod : periodicWeightExp p ω * periodicWeightWindow ω (-p) ω =
        periodicWeightExp p 0 * periodicWeightWindow ω (-p) 0 := by
      simpa using periodic_mul_periodicWeightWindow hp_cont hp_per 0
    have hdf : deriv f ω = deriv f 0 := by simpa using hf_per.deriv 0
    rw [show periodicWeightWindow ω (-p) ω * (deriv f ω * periodicWeightExp p ω) =
        deriv f ω * (periodicWeightExp p ω * periodicWeightWindow ω (-p) ω) by ring,
      hdf, hper_prod]; ring
  have hrest : (∫ s in (0 : ℝ)..ω, v' s * u s) = 0 := by
    rw [show (∫ s in (0 : ℝ)..ω, v' s * u s) =
        (periodicWeightExp (-p) ω - 1) * ∫ s in (0 : ℝ)..ω, deriv f s by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [v', u]
      rw [show (periodicWeightExp (-p) ω - 1) * periodicWeightExp (-p) s *
          (deriv f s * periodicWeightExp p s) = (periodicWeightExp (-p) ω - 1) * deriv f s *
          (periodicWeightExp (-p) s * periodicWeightExp p s) by ring,
        periodicWeightExp_neg_mul_self, mul_one],
      intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hf_c2.differentiable (by decide) s)
        (hdu_c1.continuous.intervalIntegrable 0 ω),
      show f ω = f 0 by simpa using hf_per 0, sub_self, mul_zero]
  rw [show (∫ s in (0 : ℝ)..ω, (iteratedDeriv 2 f s + p s * deriv f s) *
      periodicWeightExp p s * periodicWeightWindow ω (-p) s) = ∫ s in (0 : ℝ)..ω, v s * u' s from
      intervalIntegral.integral_congr fun s _ ↦ by dsimp only [v, u']; ring,
    hibp, hbnd, hrest, sub_self, sub_zero]

/-- 1D Hopf strong maximum principle: a nonnegative `C_ω²` function `w` vanishing at `t₀`
and satisfying `w'' + p w' - c w ≤ 0` for continuous `c` vanishes identically. -/
theorem eq_zero_of_nonneg_of_eq_zero_of_ode_le {ω t₀ : ℝ} {p c w : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hc_cont : Continuous c)
    (hw_c2 : ContDiff ℝ 2 w) (hw_per : Function.Periodic w ω)
    (hw_nn : ∀ t : ℝ, 0 ≤ w t) (hw0 : w t₀ = 0)
    (hode : ∀ t : ℝ, iteratedDeriv 2 w t + p t * deriv w t - c t * w t ≤ 0) :
    w = 0 := by
  have hdw_c1 : ContDiff ℝ 1 (deriv w) := ((contDiff_succ_iff_deriv (n := 1)).mp hw_c2).2.2
  have hdw0 : deriv w t₀ = 0 := by
    have hmin : IsLocalMin w t₀ := Filter.Eventually.of_forall fun t ↦ hw0.symm ▸ hw_nn t
    exact hmin.hasDerivAt_eq_zero (hw_c2.differentiable (by decide) t₀).hasDerivAt
  have hright : ∀ t₁ : ℝ, t₀ < t₁ → w t₁ = 0 := by
    intro t₁ ht₁
    have hςp := continuous_periodicWeightExp hp_cont
    have hςm := continuous_periodicWeightExp hp_cont.neg
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hςm.continuousOn (s := Icc t₀ t₁))
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hc_cont.mul hςp).continuousOn (s := Icc t₀ t₁))
    let K : ℝ := max M₁ 0 * max M₂ 0
    have hK_nn : 0 ≤ K := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    let φ : ℝ → ℝ := fun τ ↦ periodicWeightExp p τ * deriv w τ
    let φ' : ℝ → ℝ := fun r ↦ (iteratedDeriv 2 w r + p r * deriv w r) * periodicWeightExp p r
    have hφ_deriv : ∀ r : ℝ, HasDerivAt φ (φ' r) r := fun r ↦ by
      have hd1 : HasDerivAt (deriv w) (iteratedDeriv 2 w r) r := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hdw_c1.differentiable one_ne_zero r).hasDerivAt
      exact ((hasDerivAt_periodicWeightExp hp_cont r).mul hd1).congr_deriv
        (by dsimp only [φ']; ring)
    have hφ'_cont : Continuous φ' :=
      ((hdw_c1.continuous_deriv le_rfl |>.congr (fun r ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one])).add
        (hp_cont.mul hdw_c1.continuous)).mul hςp
    let Y : ℝ → ℝ := fun t ↦ ∫ r in t₀..t, w r
    have hY_deriv : ∀ t : ℝ, HasDerivAt Y (w t) t := fun t ↦
      (hw_c2.continuous.integral_hasStrictDerivAt t₀ t).hasDerivAt
    have hdw_le : ∀ τ ∈ Icc t₀ t₁, deriv w τ ≤ K * Y τ := fun τ hτ ↦ by
      have hftc : φ τ = ∫ r in t₀..τ, φ' r := by
        have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hφ_deriv r)
          (hφ'_cont.intervalIntegrable t₀ τ)).symm
        have hφ0 : φ t₀ = 0 := by simp [φ, hdw0]
        linarith
      have hφτ : φ τ ≤ max M₂ 0 * Y τ := by
        rw [hftc, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hτ.1 (hφ'_cont.intervalIntegrable t₀ τ)
          ((continuous_const.mul hw_c2.continuous).intervalIntegrable t₀ τ) fun r hr ↦ ?_
        have hcς : c r * periodicWeightExp p r ≤ max M₂ 0 :=
          (le_abs_self _).trans ((hM₂ r ⟨hr.1, hr.2.trans hτ.2⟩).trans (le_max_left _ _))
        have hode_r : φ' r ≤ c r * periodicWeightExp p r * w r := by
          dsimp only [φ']
          exact (mul_le_mul_of_nonneg_right (sub_nonpos.mp (hode r))
            (periodicWeightExp_pos p r).le).trans_eq (by ring)
        exact hode_r.trans (mul_le_mul_of_nonneg_right hcς (hw_nn r))
      have hςm_le : periodicWeightExp (-p) τ ≤ max M₁ 0 :=
        (le_abs_self _).trans ((hM₁ τ hτ).trans (le_max_left _ _))
      have hY_nn : 0 ≤ Y τ := intervalIntegral.integral_nonneg hτ.1 fun r _ ↦ hw_nn r
      have hmul : deriv w τ = periodicWeightExp (-p) τ * φ τ := by
        dsimp only [φ]; rw [← mul_assoc, periodicWeightExp_neg_mul_self, one_mul]
      rw [hmul]
      exact (mul_le_mul_of_nonneg_left hφτ (periodicWeightExp_pos (-p) τ).le).trans
        ((mul_le_mul_of_nonneg_right hςm_le (mul_nonneg (le_max_right _ _) hY_nn)).trans_eq
          (by dsimp only [K]; ring))
    let C : ℝ := (t₁ - t₀) * K
    have hw_le_CY : ∀ t ∈ Icc t₀ t₁, w t ≤ C * Y t := fun t ht ↦ by
      have hftc_w : w t = ∫ τ in t₀..t, deriv w τ := by
        have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ _ ↦ (hw_c2.differentiable (by decide) τ).hasDerivAt)
          (hdw_c1.continuous.intervalIntegrable t₀ t)).symm
        linarith
      have hmono : (∫ τ in t₀..t, deriv w τ) ≤ (t - t₀) * (K * Y t) := by
        refine (intervalIntegral.integral_mono_on ht.1 (hdw_c1.continuous.intervalIntegrable t₀ t)
          intervalIntegrable_const fun τ hτ ↦ ?_).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul])
        exact (hdw_le τ ⟨hτ.1, hτ.2.trans ht.2⟩).trans (mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
            (Filter.Eventually.of_forall fun _ ↦ hw_nn _)
            (hw_c2.continuous.intervalIntegrable t₀ t)) hK_nn)
      rw [hftc_w]
      have hY_nn : 0 ≤ Y t := intervalIntegral.integral_nonneg ht.1 fun r _ ↦ hw_nn r
      calc (∫ τ in t₀..t, deriv w τ) ≤ (t - t₀) * (K * Y t) := hmono
        _ ≤ (t₁ - t₀) * (K * Y t) :=
            mul_le_mul_of_nonneg_right (by linarith [ht.2]) (mul_nonneg hK_nn hY_nn)
        _ = C * Y t := by dsimp only [C]; ring
    let Z : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * Y t
    have hZ_deriv : ∀ t : ℝ, HasDerivAt Z (Real.exp (-C * t) * (w t - C * Y t)) t := fun t ↦ by
      have h1 : HasDerivAt (fun x ↦ Real.exp (-C * x)) (Real.exp (-C * t) * (-C)) t :=
        ((hasDerivAt_id t).const_mul (-C)).congr_deriv (by simp) |>.exp
      exact (h1.mul (hY_deriv t)).congr_deriv (by ring)
    have hZ_anti : AntitoneOn Z (Icc t₀ t₁) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_iff_continuousAt.mpr fun t ↦ (hY_deriv t).continuousAt)).continuousOn
        (fun t _ ↦ (hZ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
          rw [(hZ_deriv t).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (sub_nonpos.mpr (hw_le_CY t (interior_subset ht)))
    have hZt₁ : Z t₁ ≤ 0 := by
      have hle := hZ_anti ⟨le_rfl, ht₁.le⟩ ⟨ht₁.le, le_rfl⟩ ht₁.le
      have hZ0 : Z t₀ = 0 := by simp [Z, Y]
      linarith
    have hYt₁ : Y t₁ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hZt₁ (Real.exp_pos _))
      (intervalIntegral.integral_nonneg ht₁.le fun r _ ↦ hw_nn r)
    by_contra hne
    linarith [intervalIntegral.integral_pos ht₁ hw_c2.continuous.continuousOn (fun r _ ↦ hw_nn r)
      ⟨t₁, ⟨ht₁.le, le_rfl⟩, lt_of_le_of_ne (hw_nn t₁) (Ne.symm hne)⟩]
  ext t
  obtain ⟨n, hn⟩ := exists_nat_gt ((t₀ - t) / ω)
  rw [← show w (t + (n : ℝ) * ω) = w t by simpa [nsmul_eq_mul] using hw_per.nat_mul n t]
  exact hright _ (by linarith [(div_lt_iff₀ hω).mp hn])

private lemma lyapunov_half_gt_one {p v φ : ℝ → ℝ} {x y M B : ℝ}
    (hp_cont : Continuous p) (hxy : x < y) (hM_pos : 0 < M)
    (hv_cont : ContinuousOn v (Icc x y)) (hφ_cont : Continuous φ)
    (hv_int : M = ∫ s in x..y, v s)
    (hv_bd : ∀ s ∈ Ioo x y, v s ≤ M * (periodicWeightExp (-p) s * φ s))
    (hφ_nn : ∀ s ∈ Icc x y, 0 ≤ φ s) (hφ_le : ∀ s ∈ Icc x y, φ s ≤ B)
    {z : ℝ} (hz : z ∈ Icc x y) (hφz : φ z = 0) :
    1 < (∫ s in x..y, periodicWeightExp (-p) s) * B := by
  have hςm := continuous_periodicWeightExp hp_cont.neg
  have hM_le : M ≤ M * ∫ s in x..y, periodicWeightExp (-p) s * φ s := by
    calc M = ∫ s in x..y, v s := hv_int
      _ ≤ ∫ s in x..y, M * (periodicWeightExp (-p) s * φ s) := by
        refine intervalIntegral.integral_mono_ae_restrict hxy.le
          (hv_cont.intervalIntegrable_of_Icc hxy.le)
          ((continuous_const.mul (hςm.mul hφ_cont)).intervalIntegrable x y) ?_
        rw [Filter.EventuallyLE, ← MeasureTheory.ae_restrict_congr_set Ioo_ae_eq_Icc,
          MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall hv_bd
      _ = M * ∫ s in x..y, periodicWeightExp (-p) s * φ s :=
        intervalIntegral.integral_const_mul _ _
  have h1_le : 1 ≤ ∫ s in x..y, periodicWeightExp (-p) s * φ s := by nlinarith
  have hB_pos : 0 < B := by
    by_contra hB
    have hB0 : B = 0 := le_antisymm (not_lt.mp hB) ((hφ_nn x ⟨le_rfl, hxy.le⟩).trans
      (hφ_le x ⟨le_rfl, hxy.le⟩))
    have hint0 : (∫ s in x..y, periodicWeightExp (-p) s * φ s) = 0 := by
      refine (intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ))
        (Filter.Eventually.of_forall fun s hs ↦ ?_)).trans intervalIntegral.integral_zero
      rw [uIoc_of_le hxy.le] at hs
      have hle := hφ_le s ⟨hs.1.le, hs.2⟩
      rw [hB0] at hle
      rw [le_antisymm hle (hφ_nn s ⟨hs.1.le, hs.2⟩), mul_zero]
    linarith
  have hlt : (∫ s in x..y, periodicWeightExp (-p) s * φ s) <
      ∫ s in x..y, periodicWeightExp (-p) s * B := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hxy
      (hςm.mul hφ_cont).continuousOn (hςm.mul continuous_const).continuousOn
      (fun s hs ↦ mul_le_mul_of_nonneg_left (hφ_le s ⟨hs.1.le, hs.2⟩)
        (periodicWeightExp_pos (-p) s).le) ⟨z, hz, ?_⟩
    rw [hφz, mul_zero]
    exact mul_pos (periodicWeightExp_pos (-p) z) hB_pos
  rw [intervalIntegral.integral_mul_const] at hlt
  exact h1_le.trans_lt hlt

/-- Strict Lyapunov inequality: if `u ∈ C²([a, b])` with `0 < b - a ≤ ω`, `u a = u b = 0`,
`u > 0` on `(a, b)`, and `u'' + p u' + l u ≥ 0` on `(a, b)`, then
`4 < (∫ s in a..(a + ω), ς(-p) s) * (∫ s in a..(a + ω), max (l s) 0 * ς(p) s)`. -/
theorem lyapunov_strict_gt_four {ω a b : ℝ} {p l u : ℝ → ℝ}
    (hp_cont : Continuous p) (hl_cont : Continuous l) (hab : a < b) (hb_le : b - a ≤ ω)
    (hu_c2 : ContDiffOn ℝ 2 u (Icc a b)) (hua : u a = 0) (hub : u b = 0)
    (hu_pos : ∀ t ∈ Ioo a b, 0 < u t)
    (hu_ode : ∀ t ∈ Ioo a b, 0 ≤ deriv (deriv u) t + p t * deriv u t + l t * u t) :
    4 < (∫ s in a..(a + ω), periodicWeightExp (-p) s) *
      (∫ s in a..(a + ω), max (l s) 0 * periodicWeightExp p s) := by
  have hu_cont : ContinuousOn u (Icc a b) := hu_c2.continuousOn
  let u₁ : ℝ → ℝ := derivWithin u (Icc a b)
  let u₂ : ℝ → ℝ := derivWithin u₁ (Icc a b)
  have hu₁_c1 : ContDiffOn ℝ 1 u₁ (Icc a b) :=
    hu_c2.derivWithin (uniqueDiffOn_Icc hab) (by decide)
  have hu₁_cont : ContinuousOn u₁ (Icc a b) := hu₁_c1.continuousOn
  have hu₂_cont : ContinuousOn u₂ (Icc a b) :=
    hu₁_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hu_deriv_Ioo : ∀ t ∈ Ioo a b, HasDerivAt u (u₁ t) t ∧ u₁ t = deriv u t := fun t ht ↦ by
    have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have heq : u₁ t = deriv u t := derivWithin_of_mem_nhds hnhds
    exact ⟨heq ▸ ((hu_c2.differentiableOn (by decide)).differentiableAt hnhds).hasDerivAt, heq⟩
  have hu₁_deriv_Ioo : ∀ t ∈ Ioo a b, HasDerivAt u₁ (u₂ t) t ∧ u₂ t = deriv (deriv u) t :=
    fun t ht ↦ by
      have hev : u₁ =ᶠ[𝓝 t] deriv u := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht)
        fun x hx ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
      have heq1 : u₂ t = deriv u₁ t := derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
      exact ⟨heq1 ▸ ((hu₁_c1.differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivAt, heq1.trans hev.deriv_eq⟩
  let mid : ℝ := (a + b) / 2
  have hmid_Ioo : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  obtain ⟨t₁, ht₁_Icc, ht₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨mid, Ioo_subset_Icc_self hmid_Ioo⟩ hu_cont
  let M : ℝ := u t₁
  have hM_pos : 0 < M := lt_of_lt_of_le (hu_pos mid hmid_Ioo)
    (ht₁_max (Ioo_subset_Icc_self hmid_Ioo))
  have ht₁_Ioo : t₁ ∈ Ioo a b := ⟨lt_of_le_of_ne ht₁_Icc.1 fun h ↦ by
    have : M = 0 := by dsimp only [M]; rw [← h, hua]
    linarith, lt_of_le_of_ne ht₁_Icc.2 fun h ↦ by
    have : M = 0 := by dsimp only [M]; rw [h, hub]
    linarith⟩
  have hu₁_t₁ : u₁ t₁ = 0 := (hu_deriv_Ioo t₁ ht₁_Ioo).2 ▸
    (ht₁_max.isLocalMax (Icc_mem_nhds ht₁_Ioo.1 ht₁_Ioo.2)).hasDerivAt_eq_zero
      ((hu_deriv_Ioo t₁ ht₁_Ioo).2 ▸ (hu_deriv_Ioo t₁ ht₁_Ioo).1)
  have hςp := continuous_periodicWeightExp hp_cont
  have hςm := continuous_periodicWeightExp hp_cont.neg
  let lp : ℝ → ℝ := fun r ↦ max (l r) 0 * periodicWeightExp p r
  have hlp_cont : Continuous lp := (hl_cont.max continuous_const).mul hςp
  have hlp_nn : ∀ r : ℝ, 0 ≤ lp r := fun r ↦
    mul_nonneg (le_max_right _ _) (periodicWeightExp_pos p r).le
  have hψ_deriv : ∀ r ∈ Ioo a b, HasDerivAt (fun s ↦ periodicWeightExp p s * u₁ s)
      (periodicWeightExp p r * (u₂ r + p r * u₁ r)) r := fun r hr ↦
    ((hasDerivAt_periodicWeightExp hp_cont r).mul (hu₁_deriv_Ioo r hr).1).congr_deriv (by ring)
  have hψ'_cont : ContinuousOn (fun r ↦ periodicWeightExp p r * (u₂ r + p r * u₁ r)) (Icc a b) :=
    hςp.continuousOn.mul (hu₂_cont.add (hp_cont.continuousOn.mul hu₁_cont))
  have hψ_ineq : ∀ r ∈ Ioo a b,
      -(M * lp r) ≤ periodicWeightExp p r * (u₂ r + p r * u₁ r) := fun r hr ↦ by
    have hode := hu_ode r hr
    rw [← (hu_deriv_Ioo r hr).2, ← (hu₁_deriv_Ioo r hr).2] at hode
    have hlu : l r * u r ≤ max (l r) 0 * M :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hu_pos r hr).le).trans
        (mul_le_mul_of_nonneg_left (ht₁_max (Ioo_subset_Icc_self hr)) (le_max_right _ _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (by linarith : -(M * max (l r) 0) ≤ u₂ r + p r * u₁ r) (periodicWeightExp_pos p r).le)
    dsimp only [lp]; ring_nf; exact le_rfl
  let A₁ : ℝ := ∫ s in a..t₁, periodicWeightExp (-p) s
  let B₁ : ℝ := ∫ r in a..t₁, lp r
  have hA₁B₁ : 1 < A₁ * B₁ := by
    let φ₁ : ℝ → ℝ := fun s ↦ ∫ r in s..t₁, lp r
    have hφ₁_cont : Continuous φ₁ := by
      have heq : φ₁ = fun s ↦ (∫ r in a..t₁, lp r) - ∫ r in a..s, lp r := funext fun s ↦ by
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hlp_cont.intervalIntegrable (μ := volume) a s) (hlp_cont.intervalIntegrable s t₁)
        dsimp only [φ₁]; linarith
      rw [heq]
      exact continuous_const.sub
        (intervalIntegral.continuous_primitive (fun x y ↦ hlp_cont.intervalIntegrable x y) a)
    refine lyapunov_half_gt_one hp_cont ht₁_Ioo.1 hM_pos
      (hu₁_cont.mono (Icc_subset_Icc_right ht₁_Ioo.2.le)) hφ₁_cont
      (by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁_Ioo.1.le
        (hu_cont.mono (Icc_subset_Icc_right ht₁_Ioo.2.le))
        (fun s hs ↦ (hu_deriv_Ioo s ⟨hs.1, hs.2.trans ht₁_Ioo.2⟩).1)
        ((hu₁_cont.mono (Icc_subset_Icc_right ht₁_Ioo.2.le)).intervalIntegrable_of_Icc
          ht₁_Ioo.1.le), hua, sub_zero])
      (fun s hs ↦ ?_)
      (fun s hs ↦ intervalIntegral.integral_nonneg hs.2 fun r _ ↦ hlp_nn r)
      (fun s hs ↦ intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
        (Filter.Eventually.of_forall hlp_nn) (hlp_cont.intervalIntegrable a t₁))
      ⟨ht₁_Ioo.1.le, le_rfl⟩ (by simp [φ₁])
    have hsub : Icc s t₁ ⊆ Icc a b := Icc_subset_Icc hs.1.le ht₁_Ioo.2.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ by
        rw [uIcc_of_le hs.2.le] at hr
        exact hψ_deriv r ⟨lt_of_lt_of_le hs.1 hr.1, lt_of_le_of_lt hr.2 ht₁_Ioo.2⟩)
      ((hψ'_cont.mono hsub).intervalIntegrable_of_Icc hs.2.le)
    have hneg_int : -(M * φ₁ s) = ∫ r in s..t₁, -(M * lp r) := by
      dsimp only [φ₁]; rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    have hmono : -(M * φ₁ s) ≤ ∫ r in s..t₁, periodicWeightExp p r * (u₂ r + p r * u₁ r) := by
      rw [hneg_int]
      exact intervalIntegral.integral_mono_on hs.2.le
        ((continuous_const.mul hlp_cont).neg.intervalIntegrable s t₁)
        ((hψ'_cont.mono hsub).intervalIntegrable_of_Icc hs.2.le) fun r hr ↦
        hψ_ineq r ⟨lt_of_lt_of_le hs.1 hr.1, lt_of_le_of_lt hr.2 ht₁_Ioo.2⟩
    rw [hftc, hu₁_t₁, mul_zero, zero_sub] at hmono
    have hmul := mul_le_mul_of_nonneg_left (by linarith : periodicWeightExp p s * u₁ s ≤ M * φ₁ s)
      (periodicWeightExp_pos (-p) s).le
    rw [← mul_assoc, periodicWeightExp_neg_mul_self, one_mul] at hmul
    linarith
  let A₂ : ℝ := ∫ s in t₁..b, periodicWeightExp (-p) s
  let B₂ : ℝ := ∫ r in t₁..b, lp r
  have hA₂B₂ : 1 < A₂ * B₂ := by
    let φ₂ : ℝ → ℝ := fun s ↦ ∫ r in t₁..s, lp r
    refine lyapunov_half_gt_one hp_cont ht₁_Ioo.2 hM_pos
      (hu₁_cont.neg.mono (Icc_subset_Icc_left ht₁_Ioo.1.le))
      (intervalIntegral.continuous_primitive (fun x y ↦ hlp_cont.intervalIntegrable x y) t₁)
      (by simp only [Pi.neg_apply]; rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁_Ioo.2.le
          (hu_cont.mono (Icc_subset_Icc_left ht₁_Ioo.1.le))
          (fun s hs ↦ (hu_deriv_Ioo s ⟨ht₁_Ioo.1.trans hs.1, hs.2⟩).1)
          ((hu₁_cont.mono (Icc_subset_Icc_left ht₁_Ioo.1.le)).intervalIntegrable_of_Icc
            ht₁_Ioo.2.le), hub, zero_sub, neg_neg])
      (fun s hs ↦ ?_)
      (fun s hs ↦ intervalIntegral.integral_nonneg hs.1 fun r _ ↦ hlp_nn r)
      (fun s hs ↦ intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Filter.Eventually.of_forall hlp_nn) (hlp_cont.intervalIntegrable t₁ b))
      ⟨le_rfl, ht₁_Ioo.2.le⟩ intervalIntegral.integral_same
    have hsub : Icc t₁ s ⊆ Icc a b := Icc_subset_Icc ht₁_Ioo.1.le hs.2.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ by
        rw [uIcc_of_le hs.1.le] at hr
        exact hψ_deriv r ⟨lt_of_lt_of_le ht₁_Ioo.1 hr.1, lt_of_le_of_lt hr.2 hs.2⟩)
      ((hψ'_cont.mono hsub).intervalIntegrable_of_Icc hs.1.le)
    have hneg_int : -(M * φ₂ s) = ∫ r in t₁..s, -(M * lp r) := by
      dsimp only [φ₂]; rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    have hmono : -(M * φ₂ s) ≤ ∫ r in t₁..s, periodicWeightExp p r * (u₂ r + p r * u₁ r) := by
      rw [hneg_int]
      exact intervalIntegral.integral_mono_on hs.1.le
        ((continuous_const.mul hlp_cont).neg.intervalIntegrable t₁ s)
        ((hψ'_cont.mono hsub).intervalIntegrable_of_Icc hs.1.le) fun r hr ↦
        hψ_ineq r ⟨lt_of_lt_of_le ht₁_Ioo.1 hr.1, lt_of_le_of_lt hr.2 hs.2⟩
    rw [hftc, hu₁_t₁, mul_zero, sub_zero] at hmono
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : periodicWeightExp p s * (-u₁ s) ≤ M * φ₂ s)
      (periodicWeightExp_pos (-p) s).le
    rw [← mul_assoc, periodicWeightExp_neg_mul_self, one_mul] at hmul
    change -u₁ s ≤ M * (periodicWeightExp (-p) s * φ₂ s)
    linarith
  have hA₁_pos : 0 < A₁ := intervalIntegral.intervalIntegral_pos_of_pos
    (hςm.intervalIntegrable a t₁) (periodicWeightExp_pos (-p)) ht₁_Ioo.1
  have hA₂_pos : 0 < A₂ := intervalIntegral.intervalIntegral_pos_of_pos
    (hςm.intervalIntegrable t₁ b) (periodicWeightExp_pos (-p)) ht₁_Ioo.2
  have hB₁_pos : 0 < B₁ := lt_of_mul_lt_mul_left (by linarith : A₁ * 0 < A₁ * B₁) hA₁_pos.le
  have hB₂_pos : 0 < B₂ := lt_of_mul_lt_mul_left (by linarith : A₂ * 0 < A₂ * B₂) hA₂_pos.le
  have hprod_gt : 4 < (A₁ + A₂) * (B₁ + B₂) := by
    have hmul : 1 < (A₁ * B₁) * (A₂ * B₂) := by nlinarith
    have hsq : 4 < (A₁ * B₂ + A₂ * B₁) ^ 2 := by nlinarith [sq_nonneg (A₁ * B₂ - A₂ * B₁)]
    have hnn : 0 ≤ A₁ * B₂ + A₂ * B₁ := by positivity
    nlinarith [show 2 < A₁ * B₂ + A₂ * B₁ by nlinarith]
  have hA_le : A₁ + A₂ ≤ ∫ s in a..(a + ω), periodicWeightExp (-p) s := by
    rw [show A₁ + A₂ = ∫ s in a..b, periodicWeightExp (-p) s from
      intervalIntegral.integral_add_adjacent_intervals
        (hςm.intervalIntegrable a t₁) (hςm.intervalIntegrable t₁ b)]
    exact intervalIntegral.integral_mono_interval le_rfl hab.le (by linarith)
      (Filter.Eventually.of_forall fun s ↦ (periodicWeightExp_pos (-p) s).le)
      (hςm.intervalIntegrable a (a + ω))
  have hB_le : B₁ + B₂ ≤ ∫ s in a..(a + ω), lp s := by
    rw [show B₁ + B₂ = ∫ s in a..b, lp s from
      intervalIntegral.integral_add_adjacent_intervals
        (hlp_cont.intervalIntegrable a t₁) (hlp_cont.intervalIntegrable t₁ b)]
    exact intervalIntegral.integral_mono_interval le_rfl hab.le (by linarith)
      (Filter.Eventually.of_forall hlp_nn) (hlp_cont.intervalIntegrable a (a + ω))
  exact hprod_gt.trans_le (mul_le_mul hA_le hB_le (by positivity)
    (intervalIntegral.integral_nonneg (by linarith : a ≤ a + ω) fun s _ ↦
      (periodicWeightExp_pos (-p) s).le))

private lemma periodic_lyapunov_prod_le_four {ω : ℝ} {p l : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_per : Function.Periodic l ω)
    (hlyap : ∀ t ∈ Icc 0 ω, (∫ s in t..(t + ω), periodicWeightExp (-p) s) *
      (∫ s in t..(t + ω), max (l s) 0 * periodicWeightExp p s) ≤ 4) (a : ℝ) :
    (∫ s in a..(a + ω), periodicWeightExp (-p) s) *
      (∫ s in a..(a + ω), max (l s) 0 * periodicWeightExp p s) ≤ 4 := by
  let F : ℝ → ℝ := fun t ↦ (∫ s in t..(t + ω), periodicWeightExp (-p) s) *
    (∫ s in t..(t + ω), max (l s) 0 * periodicWeightExp p s)
  have hp_neg_per : Function.Periodic (-p) ω := fun x ↦ by simp [hp_per x]
  have hF_per : Function.Periodic F ω := fun t ↦ by
    dsimp only [F]
    have h1 : (∫ s in (t + ω)..(t + ω + ω), periodicWeightExp (-p) s) =
        periodicWeightExp (-p) ω * ∫ s in t..(t + ω), periodicWeightExp (-p) s := by
      rw [← intervalIntegral.integral_comp_add_right (periodicWeightExp (-p)) ω (a := t)
        (b := t + ω), ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦
        periodicWeightExp_add_period hp_cont.neg hp_neg_per x
    have h2 : (∫ s in (t + ω)..(t + ω + ω), max (l s) 0 * periodicWeightExp p s) =
        periodicWeightExp p ω * ∫ s in t..(t + ω), max (l s) 0 * periodicWeightExp p s := by
      rw [← intervalIntegral.integral_comp_add_right
        (fun s ↦ max (l s) 0 * periodicWeightExp p s) ω (a := t) (b := t + ω),
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [hl_per x, periodicWeightExp_add_period hp_cont hp_per x]; ring
    rw [h1, h2, show (periodicWeightExp (-p) ω * ∫ s in t..(t + ω), periodicWeightExp (-p) s) *
        (periodicWeightExp p ω * ∫ s in t..(t + ω), max (l s) 0 * periodicWeightExp p s) =
      (periodicWeightExp (-p) ω * periodicWeightExp p ω) *
        ((∫ s in t..(t + ω), periodicWeightExp (-p) s) *
          ∫ s in t..(t + ω), max (l s) 0 * periodicWeightExp p s) by ring,
      periodicWeightExp_neg_mul_self, one_mul]
  obtain ⟨y, hy, hyeq⟩ := hF_per.exists_mem_Ico₀ hω a
  exact (hyeq : F a = F y).trans_le (hlyap y (Ico_subset_Icc_self hy))

private lemma chuFanTorres_const_of_ne_zero {ω : ℝ} {p l u : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l)
    (hint_nn : 0 ≤ ∫ s in (0 : ℝ)..ω, l s * periodicWeightExp p s * periodicWeightWindow ω (-p) s)
    (hu_c2 : ContDiff ℝ 2 u) (hu_per : Function.Periodic u ω) (hu_ne : ∀ t, u t ≠ 0)
    (hdiv_le : ∀ t, (iteratedDeriv 2 u t + p t * deriv u t + l t * u t) / u t ≤ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t, u t = c := by
  let v : ℝ → ℝ := fun t ↦ Real.log (u t)
  have hv_c2 : ContDiff ℝ 2 v := contDiff_iff_contDiffAt.mpr fun t ↦
    (Real.contDiffAt_log.mpr (hu_ne t)).comp t hu_c2.contDiffAt
  have hv_per : Function.Periodic v ω := fun t ↦ by dsimp only [v]; rw [hu_per t]
  have hdu_c1 : ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := 1)).mp hu_c2).2.2
  have hv_d1 : ∀ t, deriv v t = deriv u t / u t := fun t ↦
    ((hu_c2.differentiable (by decide) t).hasDerivAt.log (hu_ne t)).deriv
  have hv_ode : ∀ t, iteratedDeriv 2 v t + p t * deriv v t + (deriv v t) ^ 2 + l t =
      (iteratedDeriv 2 u t + p t * deriv u t + l t * u t) / u t := fun t ↦ by
    have hd_u : HasDerivAt u (deriv u t) t := (hu_c2.differentiable (by decide) t).hasDerivAt
    have hd_du : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hdu_c1.differentiable one_ne_zero t).hasDerivAt
    have hd_dv : HasDerivAt (deriv v)
        ((iteratedDeriv 2 u t * u t - deriv u t * deriv u t) / (u t) ^ 2) t := by
      rw [show deriv v = fun s ↦ deriv u s / u s from funext hv_d1]; exact hd_du.div hd_u (hu_ne t)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_dv.deriv, hv_d1 t]
    have hu_t : u t ≠ 0 := hu_ne t
    field_simp [hu_t]; ring
  let φ : ℝ → ℝ := fun s ↦ periodicWeightExp p s * periodicWeightWindow ω (-p) s
  have hp_neg_per : Function.Periodic (-p) ω := fun x ↦ by simp [hp_per x]
  have hφ_pos : ∀ s, 0 < φ s := fun s ↦
    mul_pos (periodicWeightExp_pos p s) (periodicWeightWindow_pos hω hp_cont.neg hp_neg_per s)
  have hφ_cont : Continuous φ :=
    (continuous_periodicWeightExp hp_cont).mul (continuous_periodicWeightWindow hp_cont.neg)
  have hdv_cont : Continuous (deriv v) := hv_c2.continuous_deriv (by decide)
  have hdv2_cont : Continuous (iteratedDeriv 2 v) := by
    have h2 : iteratedDeriv 2 v = deriv (deriv v) := funext fun _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    exact ((contDiff_succ_iff_deriv (n := 1)).mp hv_c2).2.2.continuous_deriv le_rfl
  have hint_le : (∫ s in (0 : ℝ)..ω, ((deriv v s) ^ 2 + l s) * φ s) ≤ 0 := by
    have h1_nn : 0 ≤ ∫ s in (0 : ℝ)..ω,
        -((iteratedDeriv 2 v s + p s * deriv v s + (deriv v s) ^ 2 + l s) * φ s) :=
      intervalIntegral.integral_nonneg hω.le fun s _ ↦ by
        rw [hv_ode s, neg_nonneg]; exact mul_nonpos_of_nonpos_of_nonneg (hdiv_le s) (hφ_pos s).le
    rw [intervalIntegral.integral_neg, neg_nonneg] at h1_nn
    have hadd : (∫ s in (0 : ℝ)..ω,
          (iteratedDeriv 2 v s + p s * deriv v s) * φ s + ((deriv v s) ^ 2 + l s) * φ s) =
        (∫ s in (0 : ℝ)..ω, (iteratedDeriv 2 v s + p s * deriv v s) * φ s) +
          ∫ s in (0 : ℝ)..ω, ((deriv v s) ^ 2 + l s) * φ s :=
      intervalIntegral.integral_add
        (((hdv2_cont.add (hp_cont.mul hdv_cont)).mul hφ_cont).intervalIntegrable 0 ω)
        ((((hdv_cont.pow 2).add hl_cont).mul hφ_cont).intervalIntegrable 0 ω)
    have h0 := integral_add_mul_periodicWeightExp_eq_zero hp_cont hp_per hv_c2 hv_per
    have hsplit : (∫ s in (0 : ℝ)..ω, ((iteratedDeriv 2 v s + p s * deriv v s +
          (deriv v s) ^ 2 + l s) * φ s)) =
        (∫ s in (0 : ℝ)..ω, (iteratedDeriv 2 v s + p s * deriv v s) * φ s) +
          ∫ s in (0 : ℝ)..ω, ((deriv v s) ^ 2 + l s) * φ s :=
      (intervalIntegral.integral_congr fun s _ ↦ by ring).trans hadd
    rw [hsplit] at h1_nn
    simp_rw [φ, ← mul_assoc] at h1_nn ⊢
    linarith [h0, h1_nn]
  have hdv_sq_int : (∫ s in (0 : ℝ)..ω, (deriv v s) ^ 2 * φ s) ≤ 0 := by
    have hadd : (∫ s in (0 : ℝ)..ω, (deriv v s) ^ 2 * φ s + l s * φ s) =
        (∫ s in (0 : ℝ)..ω, (deriv v s) ^ 2 * φ s) + ∫ s in (0 : ℝ)..ω, l s * φ s :=
      intervalIntegral.integral_add
        (((hdv_cont.pow 2).mul hφ_cont).intervalIntegrable 0 ω)
        ((hl_cont.mul hφ_cont).intervalIntegrable 0 ω)
    have hsplit : (∫ s in (0 : ℝ)..ω, ((deriv v s) ^ 2 + l s) * φ s) =
        (∫ s in (0 : ℝ)..ω, (deriv v s) ^ 2 * φ s) + ∫ s in (0 : ℝ)..ω, l s * φ s :=
      (intervalIntegral.integral_congr fun s _ ↦ by ring).trans hadd
    have hl_nn : 0 ≤ ∫ s in (0 : ℝ)..ω, l s * φ s := by simpa only [φ, mul_assoc] using hint_nn
    linarith [hint_le, hsplit, hl_nn]
  have hdv_zero : ∀ t : ℝ, deriv v t = 0 := fun t ↦ by
    obtain ⟨y, hy, hyeq⟩ := hv_per.deriv.exists_mem_Ico₀ hω t
    rw [hyeq]; by_contra hne
    have hpos : 0 < ∫ r in (0 : ℝ)..ω, (deriv v r) ^ 2 * φ r :=
      intervalIntegral.integral_pos hω ((hdv_cont.pow 2).mul hφ_cont).continuousOn
        (fun r _ ↦ mul_nonneg (sq_nonneg _) (hφ_pos r).le)
        ⟨y, Ico_subset_Icc_self hy, mul_pos (sq_pos_of_ne_zero hne) (hφ_pos y)⟩
    linarith
  have hv_const : ∀ t : ℝ, v t = v 0 := fun t ↦
    is_const_of_deriv_eq_zero (hv_c2.differentiable (by decide)) hdv_zero t 0
  refine ⟨u 0, hu_ne 0, fun t ↦ ?_⟩
  have hsign : (0 < u t ∧ 0 < u 0) ∨ (u t < 0 ∧ u 0 < 0) := by
    by_contra hnot
    rcases lt_or_gt_of_ne (hu_ne t) with ht | ht <;> rcases lt_or_gt_of_ne (hu_ne 0) with h0 | h0
    · exact hnot (Or.inr ⟨ht, h0⟩)
    · obtain ⟨z, _, hz⟩ := intermediate_value_uIcc hu_c2.continuous.continuousOn (a := t) (b := 0)
        (by rw [Set.mem_uIcc]; exact Or.inl ⟨ht.le, h0.le⟩)
      exact hu_ne z hz
    · obtain ⟨z, _, hz⟩ := intermediate_value_uIcc hu_c2.continuous.continuousOn (a := 0) (b := t)
        (by rw [Set.mem_uIcc]; exact Or.inl ⟨h0.le, ht.le⟩)
      exact hu_ne z hz
    · exact hnot (Or.inl ⟨ht, h0⟩)
  have hv_eq := hv_const t
  dsimp only [v] at hv_eq
  rcases hsign with ⟨ht, h0⟩ | ⟨ht, h0⟩
  · exact Real.log_injOn_pos ht h0 hv_eq
  · rw [← Real.log_neg_eq_log (u t), ← Real.log_neg_eq_log (u 0)] at hv_eq
    linarith [Real.log_injOn_pos (neg_pos.mpr ht) (neg_pos.mpr h0) hv_eq]

private lemma chuFanTorres_antimax_aux {ω : ℝ} {p l u h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω) (hl_ne : ∃ t, l t ≠ 0)
    (hint_nn : 0 ≤ ∫ s in (0 : ℝ)..ω, l s * periodicWeightExp p s * periodicWeightWindow ω (-p) s)
    (hlyap : ∀ t ∈ Icc 0 ω, (∫ s in t..(t + ω), periodicWeightExp (-p) s) *
      (∫ s in t..(t + ω), max (l s) 0 * periodicWeightExp p s) ≤ 4)
    (hu_c2 : ContDiff ℝ 2 u) (hu_per : Function.Periodic u ω)
    (hh_nn : ∀ t, 0 ≤ h t)
    (hu_ode : ∀ t, iteratedDeriv 2 u t + p t * deriv u t + l t * u t = h t)
    (hu_ne : ∃ t, u t ≠ 0) : ∀ t : ℝ, 0 < u t := by
  have hp_neg_per : Function.Periodic (-p) ω := fun x ↦ by simp [hp_per x]
  have hno_zero : ∀ t₀ : ℝ, u t₀ ≠ 0 := by
    intro t₀ hu0
    by_cases hpos_ex : ∃ s : ℝ, 0 < u s
    · obtain ⟨s, hs⟩ := hpos_ex
      have hu_shift_per : Function.Periodic (fun t ↦ u (t + t₀)) ω := fun t ↦ by
        dsimp only; rw [show t + ω + t₀ = t + t₀ + ω by ring]; exact hu_per (t + t₀)
      obtain ⟨y, hy, hyeq⟩ := hu_shift_per.exists_mem_Ico₀ hω (s - t₀)
      have hy_pos : 0 < u (y + t₀) := by
        change u (s - t₀ + t₀) = u (y + t₀) at hyeq
        rw [sub_add_cancel] at hyeq; linarith
      let t₁ : ℝ := y + t₀
      have ht₁_pos : t₀ < t₁ := lt_of_le_of_ne (by linarith [hy.1]) fun h ↦ by
        have : u t₁ = 0 := by rw [← h, hu0]
        linarith
      have ht₁_lt : t₁ < t₀ + ω := by linarith [hy.2]
      let S₁ : Set ℝ := {t ∈ Icc t₀ t₁ | u t = 0}
      let S₂ : Set ℝ := {t ∈ Icc t₁ (t₀ + ω) | u t = 0}
      have hS₁_comp : IsCompact S₁ := isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.inter (isClosed_eq hu_c2.continuous continuous_const)) fun _ ht ↦ ht.1
      have hS₂_comp : IsCompact S₂ := isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.inter (isClosed_eq hu_c2.continuous continuous_const)) fun _ ht ↦ ht.1
      obtain ⟨haS, ha_max⟩ := hS₁_comp.sSup_mem ⟨t₀, ⟨le_rfl, ht₁_pos.le⟩, hu0⟩
      obtain ⟨hbS, hb_min⟩ := hS₂_comp.sInf_mem
        ⟨t₀ + ω, ⟨ht₁_lt.le, le_rfl⟩, (hu_per t₀).trans hu0⟩
      set a : ℝ := sSup S₁
      set b : ℝ := sInf S₂
      have ha_lt : a < t₁ := lt_of_le_of_ne haS.2 fun h ↦ by linarith [h ▸ ha_max]
      have hb_gt : t₁ < b := lt_of_le_of_ne hbS.1 fun h ↦ by linarith [h.symm ▸ hb_min]
      have hu_pos_Ioo : ∀ t ∈ Ioo a b, 0 < u t := fun t ht ↦ by
        by_contra hle; rw [not_lt] at hle
        rcases le_total t t₁ with htt₁ | ht₁t
        · obtain ⟨z, hz, hzu⟩ := intermediate_value_Icc htt₁ hu_c2.continuous.continuousOn
            ⟨hle, hy_pos.le⟩
          linarith [ht.1, hz.1, le_csSup hS₁_comp.bddAbove
            (⟨⟨haS.1.trans (ht.1.le.trans hz.1), hz.2⟩, hzu⟩ : z ∈ S₁)]
        · obtain ⟨z, hz, hzu⟩ := intermediate_value_Icc' ht₁t hu_c2.continuous.continuousOn
            ⟨hle, hy_pos.le⟩
          linarith [ht.2, hz.2, csInf_le hS₂_comp.bddBelow
            (⟨⟨hz.1, (hz.2.trans ht.2.le).trans hbS.2⟩, hzu⟩ : z ∈ S₂)]
      have hgt4 := lyapunov_strict_gt_four hp_cont hl_cont (ha_lt.trans hb_gt)
        (by linarith [haS.1, hbS.2] : b - a ≤ ω) hu_c2.contDiffOn ha_max hb_min hu_pos_Ioo
        fun t _ ↦ by
          have hode := hu_ode t; rw [iteratedDeriv_succ, iteratedDeriv_one] at hode
          linarith [hh_nn t]
      linarith [periodic_lyapunov_prod_le_four hω hp_cont hp_per hl_per hlyap a]
    · push Not at hpos_ex
      have hw0 := eq_zero_of_nonneg_of_eq_zero_of_ode_le (t₀ := t₀) (c := fun t ↦ max (-l t) 0)
        hω hp_cont (hl_cont.neg.max continuous_const) hu_c2.neg
        (fun t ↦ by simp [hu_per t])
        (fun t ↦ neg_nonneg.mpr (hpos_ex t)) (by simp [hu0]) fun t ↦ by
          have hd1 : deriv (fun s ↦ -u s) t = -deriv u t := deriv.neg
          have hd2 : iteratedDeriv 2 (fun s ↦ -u s) t = -iteratedDeriv 2 u t := by
            rw [iteratedDeriv_succ, iteratedDeriv_one,
              show deriv (fun s ↦ -u s) = -deriv u from funext fun _ ↦ deriv.neg, deriv.neg,
              iteratedDeriv_succ, iteratedDeriv_one]
          rw [hd1, hd2]
          have hsplit : l t + max (-l t) 0 = max (l t) 0 := by
            rcases le_total (l t) 0 with hlt | hgt <;> simp [‹_›]
          have hcalc : -iteratedDeriv 2 u t + p t * -deriv u t - max (-l t) 0 * -u t =
              -(iteratedDeriv 2 u t + p t * deriv u t + l t * u t) + max (l t) 0 * u t := by
            linear_combination (u t) * hsplit
          rw [hcalc, hu_ode t]; nlinarith [hh_nn t, hpos_ex t, le_max_right (l t) 0]
      obtain ⟨t, ht⟩ := hu_ne
      exact ht (neg_eq_zero.mp (congrFun hw0 t))
  by_contra hnot; push Not at hnot; obtain ⟨t₀, ht₀⟩ := hnot
  have hlt0 : ∀ t, u t < 0 := fun t ↦ by
    rcases lt_or_gt_of_ne (hno_zero t) with ht | ht
    · exact ht
    · rcases lt_or_gt_of_ne (hno_zero t₀) with ht₀' | ht₀'
      · obtain ⟨z, _, hz⟩ := intermediate_value_uIcc hu_c2.continuous.continuousOn
            (a := t₀) (b := t) (by rw [Set.mem_uIcc]; exact Or.inl ⟨ht₀'.le, ht.le⟩)
        exact absurd hz (hno_zero z)
      · linarith
  obtain ⟨c, _, huc⟩ := chuFanTorres_const_of_ne_zero hω hp_cont hp_per hl_cont hint_nn
    hu_c2 hu_per hno_zero fun t ↦ by
      rw [hu_ode t]; exact div_nonpos_of_nonneg_of_nonpos (hh_nn t) (hlt0 t).le
  have hc_neg : c < 0 := by linarith [hlt0 0, huc 0]
  have hl_nonpos : ∀ t : ℝ, l t ≤ 0 := fun t ↦ by
    have hode := hu_ode t
    rw [show iteratedDeriv 2 u t = 0 by
        rw [show u = fun _ ↦ c from funext huc, iteratedDeriv_succ, iteratedDeriv_one]; simp,
      show deriv u t = 0 by rw [show u = fun _ ↦ c from funext huc]; simp, huc t] at hode
    nlinarith [hh_nn t]
  obtain ⟨t_ne, ht_ne⟩ := hl_ne
  obtain ⟨y, hy, hyeq⟩ := hl_per.exists_mem_Ico₀ hω t_ne
  have hneg_int : 0 < ∫ s in (0 : ℝ)..ω,
      -(l s * periodicWeightExp p s * periodicWeightWindow ω (-p) s) :=
    intervalIntegral.integral_pos hω
      (((hl_cont.mul (continuous_periodicWeightExp hp_cont)).mul
        (continuous_periodicWeightWindow hp_cont.neg)).neg.continuousOn)
      (fun s _ ↦ neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hl_nonpos s) (periodicWeightExp_pos p s).le)
        (periodicWeightWindow_pos hω hp_cont.neg hp_neg_per s).le))
      ⟨y, Ico_subset_Icc_self hy, neg_pos.mpr (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (lt_of_le_of_ne (hl_nonpos y) (hyeq ▸ ht_ne))
          (periodicWeightExp_pos p y))
        (periodicWeightWindow_pos hω hp_cont.neg hp_neg_per y))⟩
  rw [intervalIntegral.integral_neg] at hneg_int
  linarith

/-- Periodic nonresonance under the Chu–Fan–Torres positivity conditions. -/
theorem isPeriodicNonresonant_of_chuFanTorres {ω : ℝ} {p l : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω) (hl_ne : ∃ t, l t ≠ 0)
    (hint_nn : 0 ≤ ∫ s in (0 : ℝ)..ω, l s * periodicWeightExp p s * periodicWeightWindow ω (-p) s)
    (hlyap : ∀ t ∈ Icc 0 ω, (∫ s in t..(t + ω), periodicWeightExp (-p) s) *
      (∫ s in t..(t + ω), max (l s) 0 * periodicWeightExp p s) ≤ 4) :
    IsPeriodicNonresonant ω p l := by
  rw [isPeriodicNonresonant_iff_forall_eq_zero hω hp_cont hp_per hl_cont hl_per]
  intro u hu_c2 hu_per hu_ode
  by_contra hne
  have hu_pos := chuFanTorres_antimax_aux hω hp_cont hp_per hl_cont hl_per hl_ne hint_nn hlyap
    hu_c2 hu_per (h := 0) (fun _ ↦ le_rfl) hu_ode (by
      by_contra hall; push Not at hall; exact hne (funext hall))
  obtain ⟨c, hc_ne, huc⟩ := chuFanTorres_const_of_ne_zero hω hp_cont hp_per hl_cont hint_nn
    hu_c2 hu_per (fun t ↦ (hu_pos t).ne') fun t ↦ by rw [hu_ode t, zero_div]
  obtain ⟨t, ht⟩ := hl_ne
  have hode := hu_ode t
  rw [show iteratedDeriv 2 u t = 0 by
      rw [show u = fun _ ↦ c from funext huc, iteratedDeriv_succ, iteratedDeriv_one]; simp,
    show deriv u t = 0 by rw [show u = fun _ ↦ c from funext huc]; simp, huc t] at hode
  exact mul_ne_zero ht hc_ne (by linarith)

/-- Anti-maximum principle for `ODE.periodicSol`: under the Chu–Fan–Torres conditions, any
nonnegative nonzero continuous `ω`-periodic forcing `h` produces a strictly positive solution. -/
theorem periodicSol_pos_of_chuFanTorres {ω : ℝ} {p l h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω) (hl_ne : ∃ t, l t ≠ 0)
    (hint_nn : 0 ≤ ∫ s in (0 : ℝ)..ω, l s * periodicWeightExp p s * periodicWeightWindow ω (-p) s)
    (hlyap : ∀ t ∈ Icc 0 ω, (∫ s in t..(t + ω), periodicWeightExp (-p) s) *
      (∫ s in t..(t + ω), max (l s) 0 * periodicWeightExp p s) ≤ 4)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hh_nn : ∀ t, 0 ≤ h t) (hh_ne : ∃ t, h t ≠ 0) (t : ℝ) :
    0 < periodicSol ω p l h t := by
  have hres := isPeriodicNonresonant_of_chuFanTorres hω hp_cont hp_per hl_cont hl_per hl_ne
    hint_nn hlyap
  let u := periodicSol ω p l h
  have hu_ode := iteratedDeriv_two_periodicSol hω hp_cont hp_per hl_cont hl_per hh_cont hh_per hres
  refine chuFanTorres_antimax_aux hω hp_cont hp_per hl_cont hl_per hl_ne hint_nn hlyap
    (contDiff_periodicSol hω hp_cont hp_per hl_cont hl_per hh_cont hh_per hres)
    u.periodic hh_nn hu_ode ?_ t
  by_contra hall; push Not at hall; obtain ⟨s, hs⟩ := hh_ne
  have hode := hu_ode s
  rw [show (u : ℝ → ℝ) = 0 from funext hall, iteratedDeriv_succ, iteratedDeriv_one] at hode
  simp only [deriv_zero, Pi.zero_apply, mul_zero, add_zero] at hode; exact hs hode.symm

/-- Nonnegativity of `ODE.periodicGreen` on `[0, ω]^2` under the Chu–Fan–Torres conditions. -/
theorem periodicGreen_nonneg_of_chuFanTorres {ω : ℝ} {p l : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω) (hl_ne : ∃ t, l t ≠ 0)
    (hint_nn : 0 ≤ ∫ s in (0 : ℝ)..ω, l s * periodicWeightExp p s * periodicWeightWindow ω (-p) s)
    (hlyap : ∀ t ∈ Icc 0 ω, (∫ s in t..(t + ω), periodicWeightExp (-p) s) *
      (∫ s in t..(t + ω), max (l s) 0 * periodicWeightExp p s) ≤ 4)
    {t s : ℝ} (ht : t ∈ Icc 0 ω) (hs : s ∈ Icc 0 ω) :
    0 ≤ periodicGreen ω p l t s := by
  have hres := isPeriodicNonresonant_of_chuFanTorres hω hp_cont hp_per hl_cont hl_per hl_ne
    hint_nn hlyap
  have hG_cont : Continuous fun r ↦ periodicGreen ω p l t r :=
    (continuous_periodicGreen hp_cont hl_cont hres).comp (continuous_const.prodMk continuous_id)
  refine nonneg_on_Icc_of_forall_periodic_integral_nonneg hω hG_cont.continuousOn
    (fun h hh_cont hh_per hh_nn ↦ ?_) s hs
  rw [← periodicSol_apply_eq_integral hω hp_cont hp_per hl_cont hl_per hh_cont hh_per hres ht]
  by_cases hh0 : ∃ r, h r ≠ 0
  · exact (periodicSol_pos_of_chuFanTorres hω hp_cont hp_per hl_cont hl_per hl_ne hint_nn hlyap
      hh_cont hh_per hh_nn hh0 t).le
  · push Not at hh0
    rw [show h = 0 from funext hh0, periodicSol_zero hω hp_cont hp_per hl_cont hl_per hres]; rfl

/-- **Chu–Fan–Torres Positivity Criterion**: if `0 < ω`, `p, l ∈ C_ω(ℝ, ℝ)` with `l ≢ 0`,
`0 ≤ ∫₀^ω l ς(p) ς₁(-p)`, and `(∫_t^{t+ω} ς(-p)) (∫_t^{t+ω} l⁺ ς(p)) ≤ 4` for all `t ∈ [0, ω]`,
then the periodic problem is nonresonant and `0 < periodicGreen ω p l t s` on `[0, ω]^2`. -/
theorem isPositivePeriodicGreen_of_chuFanTorres {ω : ℝ} {p l : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω) (hl_ne : ∃ t, l t ≠ 0)
    (hint_nn : 0 ≤ ∫ s in (0 : ℝ)..ω, l s * periodicWeightExp p s * periodicWeightWindow ω (-p) s)
    (hlyap : ∀ t ∈ Icc 0 ω, (∫ s in t..(t + ω), periodicWeightExp (-p) s) *
      (∫ s in t..(t + ω), max (l s) 0 * periodicWeightExp p s) ≤ 4) :
    IsPositivePeriodicGreen ω p l := by
  have hres := isPeriodicNonresonant_of_chuFanTorres hω hp_cont hp_per hl_cont hl_per hl_ne
    hint_nn hlyap
  have hG_nn : ∀ t ∈ Icc 0 ω, ∀ s ∈ Icc 0 ω, 0 ≤ periodicGreen ω p l t s :=
    fun _ ht _ hs ↦ periodicGreen_nonneg_of_chuFanTorres hω hp_cont hp_per hl_cont hl_per hl_ne
      hint_nn hlyap ht hs
  let M := secondOrderCompanionCLM p l
  have hM_cont : Continuous M := continuous_secondOrderCompanionCLM hp_cont hl_cont
  have hM_per : Function.Periodic M ω := periodic_secondOrderCompanionCLM hp_per hl_per
  let A := Ring.inverse (1 - TauCeti.dysonSeriesLeft M ω)
  have hs_lt : ∀ s₀ ∈ Ico 0 ω, ∀ t ∈ Icc 0 ω, 0 < periodicGreen ω p l t s₀ := by
    intro s₀ hs₀
    let x : ℝ × ℝ := A (TauCeti.linearPropagator M 0 s₀ (0, 1))
    let w : ℝ → ℝ × ℝ := fun t ↦ TauCeti.linearPropagator M t 0 x
    let g : ℝ → ℝ := fun t ↦ (w t).1
    have hw_deriv : ∀ t, HasDerivAt w (M t (w t)) t :=
      TauCeti.hasDerivAt_linearPropagator_apply hM_cont 0 x
    have hg_deriv : ∀ t, HasDerivAt g ((w t).2) t := fun t ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hw_deriv t)
    have hg'_deriv : ∀ t, HasDerivAt (fun τ ↦ (w τ).2) (-p t * (w t).2 - l t * g t) t := fun t ↦
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hw_deriv t)).congr_deriv
        (by simp [M, w, g, secondOrderCompanionCLM_def])
    have hdg_eq : deriv g = fun t ↦ (w t).2 := funext fun t ↦ (hg_deriv t).deriv
    have hg_c2 : ContDiff ℝ 2 g := (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun t ↦ (hg_deriv t).differentiableAt, by simp, by
        rw [hdg_eq]; exact contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hg'_deriv t).differentiableAt, by
          rw [funext fun t ↦ (hg'_deriv t).deriv]
          exact (hp_cont.neg.mul (continuous_iff_continuousAt.mpr fun t ↦
            (hg'_deriv t).continuousAt)).sub (hl_cont.mul
              (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt))⟩⟩
    have hg_ode : ∀ t, deriv (deriv g) t + p t * deriv g t + l t * g t = 0 := fun t ↦ by
      rw [hdg_eq, (hg'_deriv t).deriv]; ring
    have hw_shift : ∀ r, w (r + ω) =
        TauCeti.linearPropagator M r 0 (A (TauCeti.linearPropagator M ω s₀ (0, 1))) := fun r ↦ by
      rcases hres with ⟨u, hu⟩
      have hA : A = ↑u⁻¹ := by
        change Ring.inverse (1 - TauCeti.dysonSeriesLeft M ω) = ↑u⁻¹; rw [← hu, Ring.inverse_unit]
      set y := TauCeti.linearPropagator M 0 s₀ (0, 1)
      have hu' : (↑u : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = 1 - TauCeti.dysonSeriesLeft M ω := hu
      have h1 : (↑u : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (TauCeti.dysonSeriesLeft M ω ((↑u⁻¹ : _ →L[ℝ] _) y)) =
          TauCeti.dysonSeriesLeft M ω y := by
        rw [hu']
        calc (1 - TauCeti.dysonSeriesLeft M ω) (TauCeti.dysonSeriesLeft M ω ((↑u⁻¹ : _ →L[ℝ] _) y))
            = TauCeti.dysonSeriesLeft M ω
                ((1 - TauCeti.dysonSeriesLeft M ω) ((↑u⁻¹ : _ →L[ℝ] _) y)) := by
              simp only [sub_apply, one_apply_eq_self, map_sub]
          _ = TauCeti.dysonSeriesLeft M ω y := by
              rw [← hu', ← mul_apply_eq_comp, ← mul_apply_eq_comp, mul_assoc, Units.mul_inv,
                mul_one]
      have hcomm : TauCeti.dysonSeriesLeft M ω (A y) =
          A (TauCeti.linearPropagator M ω s₀ (0, 1)) := by
        have h1' := congrArg (↑u⁻¹ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) h1
        rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] at h1'
        rw [← TauCeti.linearPropagator_mul_linearPropagator hM_cont ω 0 s₀,
          TauCeti.linearPropagator_zero_right, mul_apply_eq_comp, hA, h1']
      dsimp only [w, x]
      rw [TauCeti.linearPropagator_zero_right, TauCeti.dysonSeriesLeft_add_of_periodic hM_cont
        hM_per r, mul_apply_eq_comp, hcomm, ← TauCeti.linearPropagator_zero_right]
    have hg_low : ∀ t, g t = periodicGreenLower p l ω t s₀ := fun _ ↦ rfl
    have hg_up : ∀ r, g (r + ω) = periodicGreenUpper p l ω r s₀ := fun r ↦
      congrArg Prod.fst (hw_shift r)
    have hg_nn : ∀ t ∈ Icc s₀ (s₀ + ω), 0 ≤ g t := fun t ht ↦ by
      by_cases htω : t ≤ ω
      · rw [hg_low t, ← periodicGreen_of_le ht.1]
        exact hG_nn t ⟨hs₀.1.trans ht.1, htω⟩ s₀ (Ico_subset_Icc_self hs₀)
      · push Not at htω
        rw [show t = (t - ω) + ω from (sub_add_cancel t ω).symm, hg_up (t - ω)]
        rcases eq_or_lt_of_le (by linarith [ht.2] : t - ω ≤ s₀) with heq | hlt
        · rw [heq, ← periodicGreenLower_diag_eq_periodicGreenUpper hp_cont hl_cont hres s₀,
            ← periodicGreen_of_le le_rfl]
          exact hG_nn s₀ (Ico_subset_Icc_self hs₀) s₀ (Ico_subset_Icc_self hs₀)
        · rw [← periodicGreen_of_lt hlt]
          exact hG_nn (t - ω) ⟨by linarith, by linarith [hs₀.2, ht.2]⟩ s₀ (Ico_subset_Icc_self hs₀)
    have hg_end : g s₀ = g (s₀ + ω) :=
      (periodicGreenLower_diag_eq_periodicGreenUpper hp_cont hl_cont hres s₀).trans (hg_up s₀).symm
    have hg_jump : (w s₀).2 - (w (s₀ + ω)).2 = 1 := by
      rw [show (w s₀).2 = periodicGreenDtLower p l ω s₀ s₀ from rfl,
        show (w (s₀ + ω)).2 = periodicGreenDtUpper p l ω s₀ s₀ from congrArg Prod.snd (hw_shift s₀)]
      exact periodicGreenDtLower_sub_periodicGreenDtUpper_diag hp_cont hl_cont hres s₀
    have hg_pos_Ioo : ∀ t ∈ Ioo s₀ (s₀ + ω), 0 < g t := fun t ht ↦ by
      refine lt_of_le_of_ne (hg_nn t (Ioo_subset_Icc_self ht)) fun hzero ↦ ?_
      have hmin : IsLocalMin g t := Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2)
        fun r hr ↦ hzero ▸ hg_nn r hr
      have hwt0 : w t = 0 := Prod.ext hzero.symm (hmin.hasDerivAt_eq_zero (hg_deriv t))
      have hw_all : ∀ τ, w τ = 0 := fun τ ↦ by
        rw [TauCeti.eq_linearPropagator_apply hM_cont hw_deriv τ t, hwt0, map_zero]
      have hjump := hg_jump
      rw [show (w s₀).2 = 0 from congrArg Prod.snd (hw_all s₀),
        show (w (s₀ + ω)).2 = 0 from congrArg Prod.snd (hw_all (s₀ + ω))] at hjump
      norm_num at hjump
    have hg_pos_s₀ : 0 < g s₀ := by
      refine lt_of_le_of_ne (hg_nn s₀ ⟨le_rfl, by linarith⟩) fun hzero ↦ ?_
      have hgt4 := lyapunov_strict_gt_four hp_cont hl_cont (by linarith : s₀ < s₀ + ω)
        (by linarith : s₀ + ω - s₀ ≤ ω) hg_c2.contDiffOn hzero.symm (hg_end ▸ hzero.symm) hg_pos_Ioo
        fun t _ ↦ (hg_ode t).ge
      linarith [periodic_lyapunov_prod_le_four hω hp_cont hp_per hl_per hlyap s₀]
    intro t ht
    rcases le_or_gt s₀ t with hst | hts
    · rw [periodicGreen_of_le hst, ← hg_low t]
      rcases eq_or_lt_of_le hst with rfl | hlt
      · exact hg_pos_s₀
      · rcases eq_or_lt_of_le (by linarith [ht.2, hs₀.1] : t ≤ s₀ + ω) with heqt | hltt
        · rw [heqt, ← hg_end]; exact hg_pos_s₀
        · exact hg_pos_Ioo t ⟨hlt, hltt⟩
    · rw [periodicGreen_of_lt hts, ← hg_up t]
      exact hg_pos_Ioo (t + ω) ⟨by linarith [ht.1, hs₀.2], by linarith⟩
  refine ⟨hres, fun t ht s hs ↦ ?_⟩
  rcases hs.2.eq_or_lt with hsw | hslt
  · rw [hsw]
    have hGω0 : EqOn (fun r ↦ periodicGreen ω p l r ω) (fun r ↦ periodicGreen ω p l r 0)
        (Icc 0 ω) := by
      rw [← closure_Ico hω.ne]
      refine EqOn.closure (fun r hr ↦ ?_)
        ((continuous_periodicGreen hp_cont hl_cont hres).comp
          (continuous_id.prodMk continuous_const))
        ((continuous_periodicGreen hp_cont hl_cont hres).comp
          (continuous_id.prodMk continuous_const))
      rw [periodicGreen_of_lt hr.2, periodicGreen_of_le hr.1, periodicGreenUpper_def,
        periodicGreenLower_def, TauCeti.linearPropagator_self hM_cont ω,
        TauCeti.linearPropagator_self hM_cont 0]
    have ht_eq : periodicGreen ω p l t ω = periodicGreen ω p l t 0 := hGω0 ht
    rw [ht_eq]
    exact hs_lt 0 ⟨le_rfl, hω⟩ t ht
  · exact hs_lt s ⟨hs.1, hslt⟩ t ht

end ChuFanTorres

/-! ### 3. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete factorization positivity witness: for every `0 < ω`, the constant-coefficient damped
operator `u'' + 2 u' + u` (`p ≡ 2`, `l ≡ 1`, factored with `a₁ ≡ 1`, `a₂ ≡ 1`) is periodically
nonresonant and has strictly positive `ω`-periodic Green's kernel on `[0, ω]^2`. -/
theorem isPositivePeriodicGreen_factorization_const_two_one {ω : ℝ} (hω : 0 < ω) :
    IsPositivePeriodicGreen ω (fun _ ↦ 2) (fun _ ↦ 1) := by
  refine isPositivePeriodicGreen_of_factorization (a₁ := fun _ ↦ 1) (a₂ := fun _ ↦ 1)
    hω continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl)
    (fun _ ↦ rfl) continuous_const (fun t ↦ by simpa using hasDerivAt_const t (1 : ℝ))
    (fun _ ↦ by norm_num) ?_ ?_ <;>
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]; exact hω

end Witness

end ODE
