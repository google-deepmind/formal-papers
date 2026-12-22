module

public import PaperLib.Analysis.ODE.RobinSturmLiouville.Eigenpair
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Prüfer Phase Shooting for Regular Robin Sturm–Liouville Problems

This module constructs the normalized strictly positive principal eigenpair `(λ₀, φ₀)` of a
regular two-sided Robin Sturm–Liouville boundary value problem on `[a, b]` (`a < b`) via
global linear-propagator shooting (`TauCeti.linearPropagator` with clamped `TauCeti.extendIcc`
outside `[a, b]` when coefficients are only locally regular) and continuous Prüfer phase
comparison (`ODE.IsPruferSolOn`).

All results hold under standard Lean axioms.

## Main declarations

* `ODE.existsUnique_robinPrincipal_global`: existence and uniqueness of the eigenvalue `λ₀` and
  normalized positive eigenfunction `u` for `(p u')' + (r - λ w) u = 0` on `[a, b]` with Robin
  conditions `p(a) u'(a) + κa u(a) = 0`, `p(b) u'(b) - κb u(b) = 0`, together with global
  `C²(ℝ)` and `C³(ℝ)` regularity when the coefficients are globally smooth on `ℝ`.

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Matrix.Norms.Operator Topology

namespace ODE

/-! ### 1. Coefficient Extensions, Matrix Propagator, and Raw Shooting State -/

section PruferShooting

private lemma integral_pos_of_nonneg_continuousOn {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_nn : ∀ x ∈ Icc a b, 0 ≤ g x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) (hx₀_pos : 0 < g x₀) :
    0 < ∫ x in a..b, g x := by
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1
      ((hg_cont x₀ hx₀).eventually (Ioi_mem_nhds (half_lt_self hx₀_pos))))
  let c : ℝ := max a (x₀ - ε / 2)
  let d : ℝ := min b (x₀ + ε / 2)
  have hcd : c < d :=
    max_lt (lt_min hab (by linarith [hx₀.1])) (lt_min (by linarith [hx₀.2]) (by linarith))
  have hc_ge : a ≤ c := le_max_left _ _
  have hd_le : d ≤ b := min_le_left _ _
  have hsub_ge : ∀ s ∈ Icc c d, g x₀ / 2 ≤ g s := fun s hs ↦ by
    have hdist : dist s x₀ < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, le_max_right a (x₀ - ε / 2)],
        by linarith [hs.2, min_le_right b (x₀ + ε / 2)]⟩
    exact (hε hdist ⟨hc_ge.trans hs.1, hs.2.trans hd_le⟩).le
  have hi1 : IntervalIntegrable g volume a c :=
    (hg_cont.mono (Icc_subset_Icc_right (hcd.le.trans hd_le))).intervalIntegrable_of_Icc hc_ge
  have hi2 : IntervalIntegrable g volume c d :=
    (hg_cont.mono (Icc_subset_Icc hc_ge hd_le)).intervalIntegrable_of_Icc hcd.le
  have hi3 : IntervalIntegrable g volume d b :=
    (hg_cont.mono (Icc_subset_Icc_left (hc_ge.trans hcd.le))).intervalIntegrable_of_Icc hd_le
  have hpos_cd : 0 < ∫ s in c..d, g s := by
    have hle := intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const hi2 hsub_ge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact (mul_pos (sub_pos.2 hcd) (half_pos hx₀_pos)).trans_le hle
  have hnn1 : 0 ≤ ∫ s in a..c, g s :=
    intervalIntegral.integral_nonneg hc_ge fun s hs ↦
      hg_nn s ⟨hs.1, hs.2.trans (hcd.le.trans hd_le)⟩
  have hnn3 : 0 ≤ ∫ s in d..b, g s :=
    intervalIntegral.integral_nonneg hd_le fun s hs ↦
      hg_nn s ⟨(hc_ge.trans hcd.le).trans hs.1, hs.2⟩
  have hsum : (∫ s in a..c, g s) + (∫ s in c..d, g s) + ∫ s in d..b, g s = ∫ s in a..b, g s := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  linarith

/-- Global extension of `p`: uses `p` unclamped when `p` is globally continuous and positive on
`ℝ`, and `TauCeti.extendIcc` otherwise (identical to `p` on `[a, b]`). -/
private noncomputable def robinPExt (p : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) : ℝ → ℝ := by
  classical
  exact if Continuous p ∧ ∀ x : ℝ, 0 < p x then p else TauCeti.extendIcc a b hab p

/-- Global extension of `r` (or `w`): uses `f` unclamped when globally continuous on `ℝ`, and
`TauCeti.extendIcc` otherwise (identical to `f` on `[a, b]`). -/
private noncomputable def robinCExt (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) : ℝ → ℝ := by
  classical
  exact if Continuous f then f else TauCeti.extendIcc a b hab f

private lemma robinPExt_eq_on_Icc (p : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    EqOn (robinPExt p a b hab) p (Icc a b) := fun x hx ↦ by
  classical
  dsimp only [robinPExt]
  split_ifs
  · rfl
  · exact TauCeti.extendIcc_of_mem hab p hx

private lemma robinPExt_of_global (p : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : Continuous p) (hp_pos : ∀ x : ℝ, 0 < p x) :
    robinPExt p a b hab = p := by
  classical
  dsimp only [robinPExt]
  exact ite_eq_left ⟨hp, hp_pos⟩

private lemma continuous_robinPExt (p : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) :
    Continuous (robinPExt p a b hab) := by
  classical
  dsimp only [robinPExt]
  split_ifs with h
  · exact h.1
  · exact TauCeti.continuous_extendIcc_of_continuousOn hab hp

private lemma robinPExt_pos (p : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp_pos : ∀ x ∈ Icc a b, 0 < p x) (x : ℝ) :
    0 < robinPExt p a b hab x := by
  classical
  dsimp only [robinPExt]
  split_ifs with h
  · exact h.2 x
  · rw [TauCeti.extendIcc_apply]
    exact hp_pos _ (Set.projIcc a b hab x).property

private lemma robinCExt_eq_on_Icc (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    EqOn (robinCExt f a b hab) f (Icc a b) := fun x hx ↦ by
  classical
  dsimp only [robinCExt]
  split_ifs
  · rfl
  · exact TauCeti.extendIcc_of_mem hab f hx

private lemma robinCExt_of_global (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) :
    robinCExt f a b hab = f := by
  classical
  dsimp only [robinCExt]
  exact ite_eq_left hf

private lemma continuous_robinCExt (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    Continuous (robinCExt f a b hab) := by
  classical
  dsimp only [robinCExt]
  split_ifs with h
  · exact h
  · exact TauCeti.continuous_extendIcc_of_continuousOn hab hf

/-- Continuous linear entry projection on `2 × 2` real matrices (safe under operator norm). -/
private def matEntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

/-- Generator matrix for `(u, u₁)' = [[0, 1/p], [-(r - λ w), 0]] (u, u₁)` on `[a, b]`. -/
private noncomputable def robinMat (p r w : ℝ → ℝ) (lam x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then (p x)⁻¹
    else if i = 1 ∧ j = 0 then -(r x - lam * w x)
    else 0

private noncomputable def robinMatExt (p r w : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (lam x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  robinMat (robinPExt p a b hab) (robinCExt r a b hab) (robinCExt w a b hab) lam x

private lemma continuousOn_robinMatExt (p r w : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x) :
    ContinuousOn (fun q : ℝ × ℝ ↦ robinMatExt p r w a b hab q.1 q.2) (univ ×ˢ univ) := by
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [robinMatExt, robinMat, Matrix.of_apply]
  · exact continuousOn_const
  · exact ((continuous_robinPExt p hab hp).inv₀ fun x ↦
      (robinPExt_pos p hab hp_pos x).ne').comp continuous_snd |>.continuousOn
  · have hr' : ContinuousOn (fun q : ℝ × ℝ ↦ robinCExt r a b hab q.2) (univ ×ˢ univ) :=
      ((continuous_robinCExt r hab hr).comp continuous_snd).continuousOn
    have hw' : ContinuousOn (fun q : ℝ × ℝ ↦ robinCExt w a b hab q.2) (univ ×ˢ univ) :=
      ((continuous_robinCExt w hab hw).comp continuous_snd).continuousOn
    exact (hr'.sub (continuousOn_fst.mul hw')).neg
  · exact continuousOn_const

private lemma continuous_robinMatExt_single (p r w : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x) (lam : ℝ) :
    Continuous (robinMatExt p r w a b hab lam) := by
  have h : ContinuousOn (fun x : ℝ ↦ robinMatExt p r w a b hab lam x) univ :=
    (continuousOn_robinMatExt p r w hab hp hr hw hp_pos).comp
      ((continuousOn_const (c := lam)).prodMk (continuousOn_id (s := univ)))
      fun _ _ ↦ ⟨trivial, trivial⟩
  rwa [← continuousOn_univ]

/-- Canonical shooting propagator `linearPropagator (robinMatExt p r w a b hab λ) x a`. -/
private noncomputable def robinShootProp (p r w : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (lam x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.linearPropagator (robinMatExt p r w a b hab lam) x a

/-- Raw shooting state `u(x; λ)` starting from `(1, -κa)` at `x = a`. -/
private noncomputable def robinRawU (p r w : ℝ → ℝ) (a b κa : ℝ) (hab : a ≤ b)
    (lam x : ℝ) : ℝ :=
  robinShootProp p r w a b hab lam x 0 0 - κa * robinShootProp p r w a b hab lam x 0 1

/-- Raw shooting quasi-derivative `(p u')(x; λ)` starting from `(1, -κa)` at `x = a`. -/
private noncomputable def robinRawU1 (p r w : ℝ → ℝ) (a b κa : ℝ) (hab : a ≤ b)
    (lam x : ℝ) : ℝ :=
  robinShootProp p r w a b hab lam x 1 0 - κa * robinShootProp p r w a b hab lam x 1 1

private lemma robinRawU_left (p r w : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x) (κa lam : ℝ) :
    robinRawU p r w a b κa hab lam a = 1 := by
  have hc := continuous_robinMatExt_single p r w hab hp hr hw hp_pos lam
  simp [robinRawU, robinShootProp, TauCeti.linearPropagator_self hc]

private lemma robinRawU1_left (p r w : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x) (κa lam : ℝ) :
    robinRawU1 p r w a b κa hab lam a = -κa := by
  have hc := continuous_robinMatExt_single p r w hab hp hr hw hp_pos lam
  simp [robinRawU1, robinShootProp, TauCeti.linearPropagator_self hc]

private lemma hasDerivAt_robinRaw_global (p r w : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (κa lam x : ℝ) :
    HasDerivAt (robinRawU p r w a b κa hab lam)
      (robinRawU1 p r w a b κa hab lam x / robinPExt p a b hab x) x ∧
    HasDerivAt (robinRawU1 p r w a b κa hab lam)
      (-((robinCExt r a b hab x - lam * robinCExt w a b hab x) *
        robinRawU p r w a b κa hab lam x)) x := by
  have hM := continuous_robinMatExt_single p r w hab hp hr hw hp_pos lam
  have hΦ := TauCeti.hasDerivAt_linearPropagator_left hM x a
  have h00 := (matEntryCLM 0 0).hasFDerivAt.comp_hasDerivAt x hΦ
  have h01 := (matEntryCLM 0 1).hasFDerivAt.comp_hasDerivAt x hΦ
  have h10 := (matEntryCLM 1 0).hasFDerivAt.comp_hasDerivAt x hΦ
  have h11 := (matEntryCLM 1 1).hasFDerivAt.comp_hasDerivAt x hΦ
  constructor
  · refine (h00.sub (h01.const_mul κa)).congr_deriv ?_
    change (robinMatExt p r w a b hab lam x * robinShootProp p r w a b hab lam x) 0 0 -
        κa * (robinMatExt p r w a b hab lam x * robinShootProp p r w a b hab lam x) 0 1 =
      (robinShootProp p r w a b hab lam x 1 0 -
        κa * robinShootProp p r w a b hab lam x 1 1) / robinPExt p a b hab x
    simp only [Matrix.mul_apply, Fin.sum_univ_two, robinMatExt, robinMat, Matrix.of_apply,
      div_eq_inv_mul]
    norm_num; ring
  · refine (h10.sub (h11.const_mul κa)).congr_deriv ?_
    change (robinMatExt p r w a b hab lam x * robinShootProp p r w a b hab lam x) 1 0 -
        κa * (robinMatExt p r w a b hab lam x * robinShootProp p r w a b hab lam x) 1 1 =
      -((robinCExt r a b hab x - lam * robinCExt w a b hab x) *
        (robinShootProp p r w a b hab lam x 0 0 -
          κa * robinShootProp p r w a b hab lam x 0 1))
    simp only [Matrix.mul_apply, Fin.sum_univ_two, robinMatExt, robinMat, Matrix.of_apply]
    norm_num; ring

private lemma hasDerivAt_robinRaw (p r w : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (κa lam : ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivAt (robinRawU p r w a b κa hab lam)
      (robinRawU1 p r w a b κa hab lam x / p x) x ∧
    HasDerivAt (robinRawU1 p r w a b κa hab lam)
      (-((r x - lam * w x) * robinRawU p r w a b κa hab lam x)) x := by
  have hd := hasDerivAt_robinRaw_global p r w hab hp hr hw hp_pos κa lam x
  rw [robinPExt_eq_on_Icc p hab hx] at hd
  rw [robinCExt_eq_on_Icc r hab hx, robinCExt_eq_on_Icc w hab hx] at hd
  exact hd

private lemma isSturmLiouvilleSolOn_robinRaw (p r w : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (κa lam : ℝ) :
    IsSturmLiouvilleSolOn p (fun x ↦ r x - lam * w x)
      (robinRawU p r w a b κa hab lam) (robinRawU1 p r w a b κa hab lam) (Icc a b) := by
  rw [isSturmLiouvilleSolOn_iff]
  intro x hx
  have hd := hasDerivAt_robinRaw p r w hab hp hr hw hp_pos κa lam hx
  exact ⟨hp_pos x hx, hd.1.hasDerivWithinAt, hd.2.hasDerivWithinAt⟩

private lemma continuousOn_robinRawU (p r w : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x) (κa : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ robinRawU p r w a b κa hab q.1 q.2) (univ ×ˢ univ) := by
  have hP := TauCeti.continuousOn_parametric_linearPropagator
    (continuousOn_robinMatExt p r w hab hp hr hw hp_pos)
  have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, (q.2, a))) (univ ×ˢ univ) :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
  have hcomp : ContinuousOn
      (fun q : ℝ × ℝ ↦ robinShootProp p r w a b hab q.1 q.2) (univ ×ˢ univ) :=
    hP.comp hmap fun _ _ ↦ ⟨trivial, trivial⟩
  have h00 := (matEntryCLM 0 0).continuous.comp_continuousOn hcomp
  have h01 := (matEntryCLM 0 1).continuous.comp_continuousOn hcomp
  exact h00.sub (continuousOn_const.mul h01)

private lemma continuousOn_robinRawU1 (p r w : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x) (κa : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ robinRawU1 p r w a b κa hab q.1 q.2) (univ ×ˢ univ) := by
  have hP := TauCeti.continuousOn_parametric_linearPropagator
    (continuousOn_robinMatExt p r w hab hp hr hw hp_pos)
  have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, (q.2, a))) (univ ×ˢ univ) :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
  have hcomp : ContinuousOn
      (fun q : ℝ × ℝ ↦ robinShootProp p r w a b hab q.1 q.2) (univ ×ˢ univ) :=
    hP.comp hmap fun _ _ ↦ ⟨trivial, trivial⟩
  have h10 := (matEntryCLM 1 0).continuous.comp_continuousOn hcomp
  have h11 := (matEntryCLM 1 1).continuous.comp_continuousOn hcomp
  exact h10.sub (continuousOn_const.mul h11)

private lemma robinRaw_sq_sum_pos (p r w : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (κa lam : ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    0 < robinRawU p r w a b κa hab lam x ^ 2 + robinRawU1 p r w a b κa hab lam x ^ 2 := by
  by_contra hle
  push Not at hle
  have hu : robinRawU p r w a b κa hab lam x = 0 := by nlinarith
  have hu1 : robinRawU1 p r w a b κa hab lam x = 0 := by nlinarith
  have hsol := isSturmLiouvilleSolOn_robinRaw p r w hab hp hr hw hp_pos κa lam
  have ha := (eq_zero_on_Icc_of_isSturmLiouvilleSolOn hp
    (hr.sub (continuousOn_const.mul hw)) hsol hx hu hu1 a (left_mem_Icc.2 hab)).1
  rw [robinRawU_left p r w hab hp hr hw hp_pos κa lam] at ha
  norm_num at ha

end PruferShooting

/-! ### 2. Prüfer Phase Lifting, Monotonicity, Trapping Barriers, and Existence -/

section PruferPhase

/-- Integrand for the lifted Prüfer phase `robinRawPhase`. -/
private noncomputable def robinRawPhaseIntegrand (p r w : ℝ → ℝ) (a b κa : ℝ) (hab : a ≤ b)
    (lam t : ℝ) : ℝ :=
  (robinRawU1 p r w a b κa hab lam t ^ 2 / p t +
    (r t - lam * w t) * robinRawU p r w a b κa hab lam t ^ 2) /
  (robinRawU p r w a b κa hab lam t ^ 2 + robinRawU1 p r w a b κa hab lam t ^ 2)

/-- Explicit Prüfer phase lifted directly from `(robinRawU, robinRawU1)` on `[a, b]` with initial
value `π / 2 + arctan κa ∈ (0, π)`. -/
private noncomputable def robinRawPhase (p r w : ℝ → ℝ) (a b κa : ℝ) (hab : a ≤ b)
    (lam x : ℝ) : ℝ :=
  (Real.pi / 2 + Real.arctan κa) +
    ∫ t in a..x, robinRawPhaseIntegrand p r w a b κa hab lam t

private noncomputable def robinRawAmp (p r w : ℝ → ℝ) (a b κa : ℝ) (hab : a ≤ b)
    (lam x : ℝ) : ℝ :=
  Real.sqrt (robinRawU p r w a b κa hab lam x ^ 2 + robinRawU1 p r w a b κa hab lam x ^ 2)

private lemma robinRawPhase_left (p r w : ℝ → ℝ) (a b κa : ℝ) (hab : a ≤ b) (lam : ℝ) :
    robinRawPhase p r w a b κa hab lam a = Real.pi / 2 + Real.arctan κa := by
  simp [robinRawPhase]

private lemma robinRawPhase_left_mem_Ioo (p r w : ℝ → ℝ) (a b κa : ℝ) (hab : a ≤ b) (lam : ℝ) :
    robinRawPhase p r w a b κa hab lam a ∈ Ioo 0 Real.pi := by
  rw [robinRawPhase_left]
  have h1 := Real.neg_pi_div_two_lt_arctan κa
  have h2 := Real.arctan_lt_pi_div_two κa
  exact ⟨by linarith, by linarith⟩

private lemma robinRawPhase_integrand_continuousOn
    (p r w : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (κa : ℝ) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ robinRawPhaseIntegrand p r w a b κa hab q.1 q.2)
      (univ ×ˢ Icc a b) := by
  have hu : ContinuousOn (fun q : ℝ × ℝ ↦ robinRawU p r w a b κa hab q.1 q.2)
      (univ ×ˢ Icc a b) :=
    (continuousOn_robinRawU p r w hab hp hr hw hp_pos κa).mono
      (prod_mono subset_rfl (subset_univ (Icc a b)))
  have hu1 : ContinuousOn (fun q : ℝ × ℝ ↦ robinRawU1 p r w a b κa hab q.1 q.2)
      (univ ×ˢ Icc a b) :=
    (continuousOn_robinRawU1 p r w hab hp hr hw hp_pos κa).mono
      (prod_mono subset_rfl (subset_univ (Icc a b)))
  have hp2 : ContinuousOn (fun q : ℝ × ℝ ↦ p q.2) (univ ×ˢ Icc a b) :=
    hp.comp continuousOn_snd fun _ hx ↦ hx.2
  have hr2 : ContinuousOn (fun q : ℝ × ℝ ↦ r q.2) (univ ×ˢ Icc a b) :=
    hr.comp continuousOn_snd fun _ hx ↦ hx.2
  have hw2 : ContinuousOn (fun q : ℝ × ℝ ↦ w q.2) (univ ×ˢ Icc a b) :=
    hw.comp continuousOn_snd fun _ hx ↦ hx.2
  have hnum := ((hu1.pow 2).div hp2 fun q hq ↦ (hp_pos q.2 hq.2).ne').add
    (((hr2.sub (continuousOn_fst.mul hw2))).mul (hu.pow 2))
  have hden := (hu.pow 2).add (hu1.pow 2)
  exact hnum.div hden fun q hq ↦ (robinRaw_sq_sum_pos p r w hab hp hr hw hp_pos κa q.1 hq.2).ne'

private lemma hasDerivWithinAt_const_add_integral
    (F : ℝ → ℝ → ℝ) {a b : ℝ} (_hab : a < b) (c lam : ℝ)
    (hF : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (univ ×ˢ Icc a b)) :
    ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun u ↦ c + ∫ t in a..u, F lam t) (F lam x) (Icc a b) x := by
  have hf_cont : ContinuousOn (F lam) (Icc a b) :=
    hF.comp ((continuous_const.prodMk continuous_id).continuousOn) fun _ hx ↦ ⟨trivial, hx⟩
  intro x hx
  have : Fact (x ∈ Icc a b) := ⟨hx⟩
  have h1 : IntervalIntegrable (F lam) volume a x :=
    (hf_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1
  have hint : HasDerivWithinAt (fun u ↦ ∫ t in a..u, F lam t) (F lam x) (Icc a b) x :=
    intervalIntegral.integral_hasDerivWithinAt_right h1
      (hf_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf_cont x hx)
  exact hint.const_add c

private lemma robinRawPhase_hasDerivWithinAt (p r w : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (κa lam : ℝ) :
    ∀ x ∈ Icc a b, HasDerivWithinAt (robinRawPhase p r w a b κa hab.le lam)
      (robinRawPhaseIntegrand p r w a b κa hab.le lam x) (Icc a b) x :=
  hasDerivWithinAt_const_add_integral (robinRawPhaseIntegrand p r w a b κa hab.le) hab
    (Real.pi / 2 + Real.arctan κa) lam
    (robinRawPhase_integrand_continuousOn p r w hab.le hp hr hw hp_pos κa)

private lemma isPruferSolOn_of_robin_system
    {p r w u u₁ rho ψ : ℝ → ℝ} {a b κa lam : ℝ} (hab : a < b)
    (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hraw : ∀ x ∈ Icc a b,
      HasDerivAt u (u₁ x / p x) x ∧ HasDerivAt u₁ (-((r x - lam * w x) * u x)) x)
    (hua : u a = 1) (hu₁a : u₁ a = -κa)
    (hsq_pos : ∀ x ∈ Icc a b, 0 < u x ^ 2 + u₁ x ^ 2)
    (hrho : rho = fun x ↦ Real.sqrt (u x ^ 2 + u₁ x ^ 2))
    (hψa : ψ a = Real.pi / 2 + Real.arctan κa)
    (hψ_deriv : ∀ x ∈ Icc a b,
      HasDerivWithinAt ψ
        ((u₁ x ^ 2 / p x + (r x - lam * w x) * u x ^ 2) / (u x ^ 2 + u₁ x ^ 2))
        (Icc a b) x) :
    IsPruferSolOn p (fun x ↦ r x - lam * w x) rho ψ (Icc a b) ∧
    (∀ x ∈ Icc a b, u x = rho x * Real.sin (ψ x) ∧ u₁ x = rho x * Real.cos (ψ x)) := by
  let f : ℝ → ℝ := fun t ↦
    (u₁ t ^ 2 / p t + (r t - lam * w t) * u t ^ 2) / (u t ^ 2 + u₁ t ^ 2)
  have hrho_val : ∀ x, rho x = Real.sqrt (u x ^ 2 + u₁ x ^ 2) := fun x ↦ congrFun hrho x
  have hrho_pos : ∀ x ∈ Icc a b, 0 < rho x := fun x hx ↦ by
    rw [hrho_val x]; exact Real.sqrt_pos.2 (hsq_pos x hx)
  have hrho_sq : ∀ x ∈ Icc a b, rho x ^ 2 = u x ^ 2 + u₁ x ^ 2 := fun x hx ↦ by
    rw [hrho_val x, Real.sq_sqrt (hsq_pos x hx).le]
  let X : ℝ → ℝ := fun x ↦ u x / rho x
  let Y : ℝ → ℝ := fun x ↦ u₁ x / rho x
  have hrho_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt rho
      (((p x)⁻¹ - (r x - lam * w x)) * u x * u₁ x / rho x) (Icc a b) x := fun x hx ↦ by
    have hsum_d : HasDerivWithinAt (fun y ↦ u y ^ 2 + u₁ y ^ 2)
        (2 * u x * (u₁ x / p x) + 2 * u₁ x * (-((r x - lam * w x) * u x))) (Icc a b) x :=
      (((hraw x hx).1.hasDerivWithinAt.fun_pow 2).fun_add
        ((hraw x hx).2.hasDerivWithinAt.fun_pow 2)).congr_deriv (by norm_num)
    have hsqrt_d := hsum_d.sqrt (hsq_pos x hx).ne'
    rw [← hrho] at hsqrt_d
    refine hsqrt_d.congr_deriv ?_
    rw [← hrho_val x]
    field_simp [(hrho_pos x hx).ne', (hp_pos x hx).ne']; ring
  have hX_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt X (f x * Y x) (Icc a b) x := fun x hx ↦ by
    have hrx : rho x ≠ 0 := (hrho_pos x hx).ne'
    have hpx : p x ≠ 0 := (hp_pos x hx).ne'
    refine ((hraw x hx).1.hasDerivWithinAt.fun_div (hrho_deriv x hx) hrx).congr_deriv ?_
    dsimp only [f, Y]
    rw [← hrho_sq x hx]
    field_simp [hrx, hpx]
    rw [hrho_sq x hx]; ring
  have hY_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt Y (-(f x * X x)) (Icc a b) x := fun x hx ↦ by
    have hrx : rho x ≠ 0 := (hrho_pos x hx).ne'
    have hpx : p x ≠ 0 := (hp_pos x hx).ne'
    refine ((hraw x hx).2.hasDerivWithinAt.fun_div (hrho_deriv x hx) hrx).congr_deriv ?_
    dsimp only [f, X]
    rw [← hrho_sq x hx]
    field_simp [hrx, hpx]
    rw [hrho_sq x hx]; ring
  let Φ : ℝ → ℝ := fun x ↦ Real.sin (ψ x) * X x + Real.cos (ψ x) * Y x
  have hΦ_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt Φ 0 (Icc a b) x := fun x hx ↦ by
    have hs := (Real.hasDerivAt_sin (ψ x)).comp_hasDerivWithinAt x (hψ_deriv x hx)
    have hc := (Real.hasDerivAt_cos (ψ x)).comp_hasDerivWithinAt x (hψ_deriv x hx)
    refine ((hs.fun_mul (hX_deriv x hx)).fun_add
      (hc.fun_mul (hY_deriv x hx))).congr_deriv ?_
    dsimp only [Function.comp_apply]; ring
  have hΦ_const : ∀ x ∈ Icc a b, Φ x = Φ a := fun x hx ↦ by
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hΦ_deriv
      (C := 0) (fun _ _ ↦ norm_zero.le) (left_mem_Icc.2 hab.le) hx
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  have hΦa : Φ a = 1 := by
    have hrha : rho a = Real.sqrt (1 + κa ^ 2) := by
      rw [hrho_val a, hua, hu₁a]; norm_num
    have hsq_pos_a : 0 < Real.sqrt (1 + κa ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hsin_a : Real.sin (ψ a) = 1 / Real.sqrt (1 + κa ^ 2) := by
      rw [hψa, add_comm, Real.sin_add_pi_div_two, Real.cos_arctan]
    have hcos_a : Real.cos (ψ a) = -κa / Real.sqrt (1 + κa ^ 2) := by
      rw [hψa, add_comm, Real.cos_add_pi_div_two, Real.sin_arctan]; ring
    dsimp only [Φ, X, Y]
    rw [hua, hu₁a, hrha, hsin_a, hcos_a]
    field_simp [hsq_pos_a.ne']
    rw [Real.sq_sqrt (by positivity)]
  have hrecon : ∀ x ∈ Icc a b, u x = rho x * Real.sin (ψ x) ∧ u₁ x = rho x * Real.cos (ψ x) := by
    intro x hx
    have hrx : rho x ≠ 0 := (hrho_pos x hx).ne'
    have hXY_sq : X x ^ 2 + Y x ^ 2 = 1 := by
      dsimp only [X, Y]
      rw [div_pow, div_pow, ← add_div, hrho_sq x hx, div_self (hsq_pos x hx).ne']
    have hΦx : Φ x = 1 := (hΦ_const x hx).trans hΦa
    dsimp only [Φ] at hΦx
    have hcs := Real.sin_sq_add_cos_sq (ψ x)
    have hx_eq : X x = Real.sin (ψ x) := sub_eq_zero.1 <|
      sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg (Y x - Real.cos (ψ x))])
        (sq_nonneg _))
    have hy_eq : Y x = Real.cos (ψ x) := sub_eq_zero.1 <|
      sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg (X x - Real.sin (ψ x))])
        (sq_nonneg _))
    exact ⟨((div_eq_iff hrx).1 hx_eq).trans (mul_comm _ _),
      ((div_eq_iff hrx).1 hy_eq).trans (mul_comm _ _)⟩
  refine ⟨?_, hrecon⟩
  rw [isPruferSolOn_iff]
  intro x hx
  obtain ⟨hux, hu₁x⟩ := hrecon x hx
  refine ⟨hp_pos x hx, hrho_pos x hx, ?_, ?_⟩
  · refine (hψ_deriv x hx).congr_deriv ?_
    rw [hux, hu₁x]
    have hrx : rho x ≠ 0 := (hrho_pos x hx).ne'
    have hcs := Real.sin_sq_add_cos_sq (ψ x)
    have hnum : (rho x * Real.cos (ψ x)) ^ 2 / p x +
        (r x - lam * w x) * (rho x * Real.sin (ψ x)) ^ 2 =
        rho x ^ 2 * (Real.cos (ψ x) ^ 2 / p x + (r x - lam * w x) * Real.sin (ψ x) ^ 2) := by
      ring
    have hden : (rho x * Real.sin (ψ x)) ^ 2 + (rho x * Real.cos (ψ x)) ^ 2 = rho x ^ 2 := by
      linear_combination rho x ^ 2 * hcs
    rw [hnum, hden, mul_div_cancel_left₀ _ (pow_ne_zero 2 hrx)]
  · refine (hrho_deriv x hx).congr_deriv ?_
    rw [hux, hu₁x]
    have hrx : rho x ≠ 0 := (hrho_pos x hx).ne'
    field_simp [hrx]

private lemma robinRaw_isPruferSolOn (p r w : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (κa lam : ℝ) :
    IsPruferSolOn p (fun x ↦ r x - lam * w x)
      (robinRawAmp p r w a b κa hab.le lam) (robinRawPhase p r w a b κa hab.le lam) (Icc a b) ∧
    (∀ x ∈ Icc a b,
      robinRawU p r w a b κa hab.le lam x =
        robinRawAmp p r w a b κa hab.le lam x *
          Real.sin (robinRawPhase p r w a b κa hab.le lam x) ∧
      robinRawU1 p r w a b κa hab.le lam x =
        robinRawAmp p r w a b κa hab.le lam x *
          Real.cos (robinRawPhase p r w a b κa hab.le lam x)) :=
  isPruferSolOn_of_robin_system hab hp_pos
    (fun _ hx ↦ hasDerivAt_robinRaw p r w hab.le hp hr hw hp_pos κa lam hx)
    (robinRawU_left p r w hab.le hp hr hw hp_pos κa lam)
    (robinRawU1_left p r w hab.le hp hr hw hp_pos κa lam)
    (fun _ hx ↦ robinRaw_sq_sum_pos p r w hab.le hp hr hw hp_pos κa lam hx)
    rfl (robinRawPhase_left p r w a b κa hab.le lam)
    (robinRawPhase_hasDerivWithinAt p r w hab hp hr hw hp_pos κa lam)

private lemma continuous_robinRawPhase_terminal
    (p r w : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (κa : ℝ) :
    Continuous (fun lam ↦ robinRawPhase p r w a b κa hab lam b) := by
  have hF_cont : ContinuousOn
      (Function.uncurry (robinRawPhaseIntegrand p r w a b κa hab)) (univ ×ˢ Icc a b) :=
    robinRawPhase_integrand_continuousOn p r w hab hp hr hw hp_pos κa
  let G : ℝ → ℝ → ℝ := fun lam t ↦
    TauCeti.extendIcc a b hab (robinRawPhaseIntegrand p r w a b κa hab lam) t
  have hG_cont : Continuous (Function.uncurry G) := by
    have h1 := TauCeti.continuousOn_extendIcc_prod hab (X := ℝ) (U := univ)
      (M := robinRawPhaseIntegrand p r w a b κa hab) hF_cont
    rw [univ_prod_univ] at h1
    exact continuousOn_univ.1 h1
  have hint_cont : Continuous (fun lam ↦ ∫ t in a..b, G lam t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG_cont continuous_const
  have heq : (fun lam ↦ robinRawPhase p r w a b κa hab lam b) =
      fun lam ↦ (Real.pi / 2 + Real.arctan κa) + ∫ t in a..b, G lam t := by
    ext lam
    dsimp only [robinRawPhase]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    exact (TauCeti.extendIcc_of_mem hab (robinRawPhaseIntegrand p r w a b κa hab lam) ht).symm
  rw [heq]
  exact continuous_const.add hint_cont

private lemma robinRawPhase_antitone
    (p r w : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) (κa : ℝ)
    {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) :
    ∀ x ∈ Icc a b,
      robinRawPhase p r w a b κa hab.le lam₂ x ≤
        robinRawPhase p r w a b κa hab.le lam₁ x := by
  have h1 := (robinRaw_isPruferSolOn p r w hab hp hr hw hp_pos κa lam₁).1
  have h2 := (robinRaw_isPruferSolOn p r w hab hp hr hw hp_pos κa lam₂).1
  have hq : ∀ x ∈ Icc a b, r x - lam₂ * w x ≤ r x - lam₁ * w x := fun x hx ↦ by
    have := mul_le_mul_of_nonneg_right hle (hw_pos x hx).le
    linarith
  have hinit : robinRawPhase p r w a b κa hab.le lam₂ a ≤
      robinRawPhase p r w a b κa hab.le lam₁ a := by
    rw [robinRawPhase_left, robinRawPhase_left]
  exact h2.phase_le hp (hr.sub (continuousOn_const.mul hw)) (fun _ _ ↦ le_rfl) hq h1 hinit

private lemma tendsto_inv_sub_mul_right {ψ : ℝ → ℝ} {a b t₀ d : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (htb : t₀ < b) (hderiv : HasDerivWithinAt ψ d (Icc a b) t₀) :
    Tendsto (fun t ↦ (t - t₀)⁻¹ * (ψ t - ψ t₀)) (𝓝[>] t₀) (𝓝 d) := by
  have hs : Tendsto (fun t ↦ slope ψ t₀ t) (𝓝[>] t₀) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.1 hderiv).mono_left (nhdsWithin_le_iff.2 (by
      filter_upwards [Ioc_mem_nhdsGT htb] with t ht
      exact ⟨⟨ht₀.1.trans ht.1.le, ht.2⟩, ht.1.ne'⟩))
  simpa only [slope_def_module, smul_eq_mul] using hs

private lemma derivWithin_nonneg_of_Ico_le {ψ : ℝ → ℝ} {a b t₀ d : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hat : a < t₀) (hderiv : HasDerivWithinAt ψ d (Icc a b) t₀)
    (hle : ∀ t ∈ Ico a t₀, ψ t ≤ ψ t₀) : 0 ≤ d := by
  have hs : Tendsto (fun t ↦ slope ψ t₀ t) (𝓝[<] t₀) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.1 hderiv).mono_left (nhdsWithin_le_iff.2 (by
      filter_upwards [Ico_mem_nhdsLT hat] with t ht
      exact ⟨⟨ht.1, ht.2.le.trans ht₀.2⟩, ht.2.ne⟩))
  have hslope : Tendsto (fun t ↦ (t - t₀)⁻¹ * (ψ t - ψ t₀)) (𝓝[<] t₀) (𝓝 d) := by
    simpa only [slope_def_module, smul_eq_mul] using hs
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsLT hat] with t ht
  exact mul_nonneg_of_nonpos_of_nonpos (inv_lt_zero.2 (sub_neg.2 ht.2)).le
    (sub_nonpos.2 (hle t ⟨ht.1.le, ht.2⟩))

private lemma derivWithin_nonneg_of_Ioc_ge {ψ : ℝ → ℝ} {a b t₀ d : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (htb : t₀ < b) (hderiv : HasDerivWithinAt ψ d (Icc a b) t₀)
    (hge : ∀ t ∈ Ioc t₀ b, ψ t₀ ≤ ψ t) : 0 ≤ d := by
  refine ge_of_tendsto (tendsto_inv_sub_mul_right ht₀ htb hderiv) ?_
  filter_upwards [Ioo_mem_nhdsGT htb] with t ht
  exact mul_nonneg (inv_pos.2 (sub_pos.2 ht.1)).le (sub_nonneg.2 (hge t ⟨ht.1, ht.2.le⟩))

private lemma robinRawPhase_pos
    (p r w : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (κa lam : ℝ) :
    ∀ x ∈ Icc a b, 0 < robinRawPhase p r w a b κa hab.le lam x := by
  have hpr := (robinRaw_isPruferSolOn p r w hab hp hr hw hp_pos κa lam).1
  set ψ := robinRawPhase p r w a b κa hab.le lam
  have hψ_cont := hpr.continuousOn_phase
  have hψa := robinRawPhase_left_mem_Ioo p r w a b κa hab.le lam
  by_contra hnot
  push Not at hnot
  let Z : Set ℝ := Icc a b ∩ ψ ⁻¹' Iic 0
  have hZ_closed : IsClosed Z :=
    hψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    (isCompact_Icc.of_isClosed_subset hZ_closed inter_subset_left).exists_isLeast hnot
  have ht₀_icc : t₀ ∈ Icc a b := ht₀_mem.1
  have hψt₀_le : ψ t₀ ≤ 0 := ht₀_mem.2
  have ha_lt_t₀ : a < t₀ := lt_of_le_of_ne ht₀_icc.1
    fun heq ↦ by rw [← heq] at hψt₀_le; linarith [hψa.1]
  have hψ_pos_lt : ∀ t ∈ Ico a t₀, 0 < ψ t := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact (ht₀_min ⟨⟨ht.1, ht.2.le.trans ht₀_icc.2⟩, hle⟩).not_gt ht.2
  have hψt₀_ge : 0 ≤ ψ t₀ := by
    have : (𝓝[Ico a t₀] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ico ha_lt_t₀.ne]; exact right_mem_Icc.2 ha_lt_t₀.le
    exact ge_of_tendsto ((hψ_cont t₀ ht₀_icc).mono (Ico_subset_Icc_self.trans
      (Icc_subset_Icc_right ht₀_icc.2))).tendsto
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hψ_pos_lt t ht).le)
  have hψt₀ : ψ t₀ = 0 := le_antisymm hψt₀_le hψt₀_ge
  have hderiv := (hpr.hasDerivWithinAt_phase_of_sin_eq_zero ht₀_icc
    (by rw [hψt₀, Real.sin_zero])).1
  have hle_zero := derivWithin_nonneg_of_Ico_le ht₀_icc ha_lt_t₀ hderiv.neg
    fun t ht ↦ neg_le_neg (by rw [hψt₀]; exact (hψ_pos_lt t ht).le)
  linarith [inv_pos.2 (hp_pos t₀ ht₀_icc)]

private lemma robinRawPhase_mem_Ioo_of_terminal_lt_pi
    (p r w : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (κa lam : ℝ) (hb : robinRawPhase p r w a b κa hab.le lam b < Real.pi) :
    ∀ x ∈ Icc a b, robinRawPhase p r w a b κa hab.le lam x ∈ Ioo 0 Real.pi := by
  have hpr := (robinRaw_isPruferSolOn p r w hab hp hr hw hp_pos κa lam).1
  set ψ := robinRawPhase p r w a b κa hab.le lam
  have hψ_cont := hpr.continuousOn_phase
  intro x hx
  refine ⟨robinRawPhase_pos p r w hab hp hr hw hp_pos κa lam x hx, ?_⟩
  by_contra hge
  push Not at hge
  let W : Set ℝ := Icc a b ∩ ψ ⁻¹' Ici Real.pi
  have hW_closed : IsClosed W :=
    hψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    (isCompact_Icc.of_isClosed_subset hW_closed inter_subset_left).exists_isGreatest ⟨x, hx, hge⟩
  have ht₀_icc : t₀ ∈ Icc a b := ht₀_mem.1
  have hψt₀_ge : Real.pi ≤ ψ t₀ := ht₀_mem.2
  have ht₀_lt_b : t₀ < b := lt_of_le_of_ne ht₀_icc.2
    fun heq ↦ by rw [heq] at hψt₀_ge; linarith
  have hψ_lt_gt : ∀ t ∈ Ioc t₀ b, ψ t < Real.pi := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact (ht₀_max ⟨⟨ht₀_icc.1.trans ht.1.le, ht.2⟩, hle⟩).not_gt ht.1
  have hψt₀_le : ψ t₀ ≤ Real.pi := by
    have : (𝓝[Ioc t₀ b] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioc ht₀_lt_b.ne]; exact left_mem_Icc.2 ht₀_lt_b.le
    exact le_of_tendsto ((hψ_cont t₀ ht₀_icc).mono (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_left ht₀_icc.1))).tendsto
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hψ_lt_gt t ht).le)
  have hψt₀ : ψ t₀ = Real.pi := le_antisymm hψt₀_le hψt₀_ge
  have hderiv := (hpr.hasDerivWithinAt_phase_of_sin_eq_zero ht₀_icc
    (by rw [hψt₀, Real.sin_pi])).1
  have hle_zero := derivWithin_nonneg_of_Ioc_ge ht₀_icc ht₀_lt_b hderiv.neg
    fun t ht ↦ neg_le_neg (by rw [hψt₀]; exact (hψ_lt_gt t ht).le)
  linarith [inv_pos.2 (hp_pos t₀ ht₀_icc)]

private lemma exists_robinRawPhase_gt_pi
    (p r w : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) (κa : ℝ) :
    ∃ lam : ℝ, Real.pi < robinRawPhase p r w a b κa hab.le lam b := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.2 hab.le
  obtain ⟨x_p, hx_p, hxp_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha_mem⟩ hp
  obtain ⟨x_r, hx_r, hxr_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, ha_mem⟩ hr
  obtain ⟨x_w, hx_w, hxw_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, ha_mem⟩ hw
  set pmax : ℝ := p x_p
  set rmin : ℝ := r x_r
  set wmin : ℝ := w x_w
  have hpmax : 0 < pmax := hp_pos x_p hx_p
  have hwmin : 0 < wmin := hw_pos x_w hx_w
  set freq : ℝ := Real.pi / (b - a) + 1
  have hfreq_pos : 0 < freq := by positivity
  set M : ℝ := pmax * freq ^ 2
  have hM_pos : 0 < M := mul_pos hpmax (sq_pos_of_pos hfreq_pos)
  set lam : ℝ := min 0 ((rmin - M) / wmin)
  refine ⟨lam, ?_⟩
  have hlam_nonpos : lam ≤ 0 := min_le_left _ _
  have hlam_le : lam ≤ (rmin - M) / wmin := min_le_right _ _
  have hq_ge : ∀ x ∈ Icc a b, M ≤ r x - lam * w x := fun x hx ↦ by
    have hr_ge : rmin ≤ r x := hxr_min hx
    have hw_ge : wmin ≤ w x := hxw_min hx
    have h1 : M - rmin ≤ (-lam) * wmin := by
      calc M - rmin = -((rmin - M) / wmin) * wmin := by field_simp [hwmin.ne']; ring
        _ ≤ (-lam) * wmin := mul_le_mul_of_nonneg_right (neg_le_neg hlam_le) hwmin.le
    have h2 : (-lam) * wmin ≤ (-lam) * w x :=
      mul_le_mul_of_nonneg_left hw_ge (neg_nonneg.2 hlam_nonpos)
    linarith
  by_contra hle
  push Not at hle
  set ψ := robinRawPhase p r w a b κa hab.le lam
  have hpr := (robinRaw_isPruferSolOn p r w hab hp hr hw hp_pos κa lam).1
  have hψ_deriv := fun x (hx : x ∈ Icc a b) ↦ hpr.hasDerivWithinAt_phase hx
  have hψ_nn : ∀ x ∈ Icc a b,
      0 ≤ Real.cos (ψ x) ^ 2 / p x + (r x - lam * w x) * Real.sin (ψ x) ^ 2 :=
    fun x hx ↦ add_nonneg (div_nonneg (sq_nonneg _) (hp_pos x hx).le)
      (mul_nonneg (hM_pos.le.trans (hq_ge x hx)) (sq_nonneg _))
  have hψ_mono : MonotoneOn ψ (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hpr.continuousOn_phase
      (fun x hx ↦ (hψ_deriv x (interior_subset hx)).mono interior_subset)
      (fun x hx ↦ hψ_nn x (interior_subset hx))
  set c : ℝ := a + Real.pi / freq
  have hac : a < c := by
    dsimp only [c]; linarith [div_pos Real.pi_pos hfreq_pos]
  have hcb : c < b := by
    have hlt1 : Real.pi / freq < b - a := (div_lt_iff₀ hfreq_pos).2 <| by
      calc Real.pi = (Real.pi / (b - a)) * (b - a) := by
            field_simp [(sub_pos.2 hab).ne']
        _ < (b - a) * freq := by
            rw [mul_comm (b - a) freq]
            exact mul_lt_mul_of_pos_right (by dsimp only [freq]; linarith) (sub_pos.2 hab)
    dsimp only [c]; linarith
  let u₀ : ℝ → ℝ := fun x ↦ Real.sin (freq * (x - a))
  let u₀₁ : ℝ → ℝ := fun x ↦ pmax * freq * Real.cos (freq * (x - a))
  have hu₀_sol : IsSturmLiouvilleSolOn (fun _ ↦ pmax) (fun _ ↦ M) u₀ u₀₁ (Icc a c) := by
    rw [isSturmLiouvilleSolOn_iff]
    intro x _
    refine ⟨hpmax, ?_, ?_⟩
    · have hd := (Real.hasDerivAt_sin (freq * (x - a))).comp x
        (((hasDerivAt_id x).sub_const a).const_mul freq)
      refine hd.hasDerivWithinAt.congr_deriv ?_
      dsimp only [u₀₁]; field_simp [hpmax.ne']
    · have hd := (Real.hasDerivAt_cos (freq * (x - a))).comp x
        (((hasDerivAt_id x).sub_const a).const_mul freq)
      refine (hd.const_mul (pmax * freq)).hasDerivWithinAt.congr_deriv ?_
      dsimp only [u₀, M]; ring
  have hv_sol : IsSturmLiouvilleSolOn p (fun x ↦ r x - lam * w x)
      (robinRawU p r w a b κa hab.le lam) (robinRawU1 p r w a b κa hab.le lam) (Icc a c) :=
    (isSturmLiouvilleSolOn_robinRaw p r w hab.le hp hr hw hp_pos κa lam).mono
      (Icc_subset_Icc_right hcb.le)
  have hu₀_a : u₀ a = 0 := by simp [u₀]
  have hu₀_c : u₀ c = 0 := by
    dsimp only [u₀, c]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hfreq_pos.ne', Real.sin_pi]
  have hmid : (a + c) / 2 ∈ Icc a c := ⟨by linarith, by linarith⟩
  have hu₀_mid : u₀ ((a + c) / 2) ≠ 0 := by
    dsimp only [u₀, c]
    have harg : freq * ((a + (a + Real.pi / freq)) / 2 - a) = Real.pi / 2 := by
      field_simp [hfreq_pos.ne']; ring
    rw [harg, Real.sin_pi_div_two]
    norm_num
  have hva : robinRawU p r w a b κa hab.le lam a ≠ 0 := by
    rw [robinRawU_left p r w hab.le hp hr hw hp_pos κa lam]; exact one_ne_zero
  obtain ⟨t₀, ht₀, hut₀⟩ := exists_mem_Ioo_eq_zero_of_ne_zero_endpoint hac continuousOn_const
    continuousOn_const (hp.mono (Icc_subset_Icc_right hcb.le))
    ((hr.sub (continuousOn_const.mul hw)).mono (Icc_subset_Icc_right hcb.le))
    (fun x hx ↦ hxp_max ⟨hx.1, hx.2.trans hcb.le⟩)
    (fun x hx ↦ hq_ge x ⟨hx.1, hx.2.trans hcb.le⟩)
    hu₀_sol hv_sol hu₀_a hu₀_c ⟨(a + c) / 2, hmid, hu₀_mid⟩ (Or.inl hva)
  have ht₀_ab : t₀ ∈ Icc a b := ⟨ht₀.1.le, ht₀.2.le.trans hcb.le⟩
  have ht₀_lt_b : t₀ < b := ht₀.2.trans hcb
  have hrecon := (robinRaw_isPruferSolOn p r w hab hp hr hw hp_pos κa lam).2 t₀ ht₀_ab
  have hsin₀ : Real.sin (ψ t₀) = 0 := by
    have := hrecon.1
    rw [hut₀, zero_eq_mul] at this
    exact this.resolve_left (hpr.ne_zero_radius ht₀_ab)
  have hψt₀_pos : 0 < ψ t₀ := robinRawPhase_pos p r w hab hp hr hw hp_pos κa lam t₀ ht₀_ab
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin₀
  have hk_pos : 1 ≤ k := by
    by_contra hk_le
    push Not at hk_le
    have hk0 : k ≤ 0 := by omega
    have hmul : (k : ℝ) * Real.pi ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk0) Real.pi_pos.le
    linarith [hk]
  have hpi_le_ψt₀ : Real.pi ≤ ψ t₀ := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    calc Real.pi = 1 * Real.pi := (one_mul _).symm
      _ ≤ (k : ℝ) * Real.pi := mul_le_mul_of_nonneg_right hk1 Real.pi_pos.le
      _ = ψ t₀ := hk
  have hderiv := (hpr.hasDerivWithinAt_phase_of_sin_eq_zero ht₀_ab hsin₀).1
  have hpos_d : 0 < (p t₀)⁻¹ := inv_pos.2 (hp_pos t₀ ht₀_ab)
  have hslope := tendsto_inv_sub_mul_right ht₀_ab ht₀_lt_b hderiv
  obtain ⟨t₁, ht₁_pos, ht₁_ioo⟩ :=
    ((hslope.eventually (Ioi_mem_nhds (half_lt_self hpos_d))).and
      (Ioo_mem_nhdsGT ht₀_lt_b)).exists
  have hψt₁_gt : ψ t₀ < ψ t₁ := by
    have hsub_pos : 0 < t₁ - t₀ := sub_pos.2 ht₁_ioo.1
    have hprod := mul_pos hsub_pos (lt_trans (half_pos hpos_d) ht₁_pos)
    rw [mul_inv_cancel_left₀ hsub_pos.ne'] at hprod
    linarith
  have ht₁_icc : t₁ ∈ Icc a b := ⟨ht₀_ab.1.trans ht₁_ioo.1.le, ht₁_ioo.2.le⟩
  have hψb_ge : ψ t₁ ≤ ψ b := hψ_mono ht₁_icc (right_mem_Icc.2 hab.le) ht₁_ioo.2.le
  linarith

private lemma exists_robinRawPhase_lt_target
    (p r w : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) (κa κb : ℝ) :
    ∃ lam : ℝ, robinRawPhase p r w a b κa hab.le lam b < Real.pi / 2 - Real.arctan κb := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.2 hab.le
  obtain ⟨x_p, hx_p, hxp_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, ha_mem⟩ hp
  obtain ⟨x_r, hx_r, hxr_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha_mem⟩ hr
  obtain ⟨x_w, hx_w, hxw_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, ha_mem⟩ hw
  set pmin : ℝ := p x_p
  set rmax : ℝ := r x_r
  set wmin : ℝ := w x_w
  have hpmin : 0 < pmin := hp_pos x_p hx_p
  have hwmin : 0 < wmin := hw_pos x_w hx_w
  set ψ₀ : ℝ := Real.pi / 2 + Real.arctan κa
  set ψtar : ℝ := Real.pi / 2 - Real.arctan κb
  have hψ₀_mem : ψ₀ ∈ Ioo 0 Real.pi := by
    have := Real.neg_pi_div_two_lt_arctan κa
    have := Real.arctan_lt_pi_div_two κa
    dsimp only [ψ₀]
    exact ⟨by linarith, by linarith⟩
  have hψtar_mem : ψtar ∈ Ioo 0 Real.pi := by
    have := Real.neg_pi_div_two_lt_arctan κb
    have := Real.arctan_lt_pi_div_two κb
    dsimp only [ψtar]
    exact ⟨by linarith, by linarith⟩
  set δ : ℝ := ψtar / 2
  set η : ℝ := (Real.pi - ψ₀) / 2
  have hδ_pos : 0 < δ := half_pos hψtar_mem.1
  have hη_pos : 0 < η := half_pos (sub_pos.2 hψ₀_mem.2)
  have hδ_lt : δ < ψtar := half_lt_self hψtar_mem.1
  have hη_lt : η < Real.pi - ψ₀ := half_lt_self (sub_pos.2 hψ₀_mem.2)
  have hπ_pos : 0 < Real.pi := Real.pi_pos
  have hsin_min_ge : ∀ θ ∈ Icc δ (Real.pi - η),
      min (Real.sin δ ^ 2) (Real.sin (Real.pi - η) ^ 2) ≤ Real.sin θ ^ 2 := by
    intro θ hθ
    by_cases hhalf : θ ≤ Real.pi / 2
    · have hmono : Real.sin δ ≤ Real.sin θ :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith, by linarith [hθ.1]⟩ ⟨by linarith [hθ.1], hhalf⟩ hθ.1
      have hδ_pos_s : 0 ≤ Real.sin δ := (Real.sin_pos_of_mem_Ioo
        ⟨hδ_pos, by linarith [hψtar_mem.2]⟩).le
      calc min (Real.sin δ ^ 2) (Real.sin (Real.pi - η) ^ 2)
          ≤ Real.sin δ ^ 2 := min_le_left _ _
        _ ≤ Real.sin θ ^ 2 := by nlinarith
    · have hhalf' : Real.pi / 2 ≤ θ := le_of_not_ge hhalf
      have hanti : Real.sin (Real.pi - η) ≤ Real.sin θ := by
        have h1 : η ≤ Real.pi - θ := by linarith [hθ.2]
        have h2 : -(Real.pi / 2) ≤ η := by linarith
        have h3 : Real.pi - θ ≤ Real.pi / 2 := by linarith
        have hmono := Real.strictMonoOn_sin.monotoneOn
          ⟨h2, by linarith⟩ ⟨by linarith, h3⟩ h1
        simpa only [Real.sin_pi_sub] using hmono
      have hη_pos_s : 0 ≤ Real.sin (Real.pi - η) := (Real.sin_pos_of_mem_Ioo
        ⟨by linarith [hψ₀_mem.1], by linarith⟩).le
      calc min (Real.sin δ ^ 2) (Real.sin (Real.pi - η) ^ 2)
          ≤ Real.sin (Real.pi - η) ^ 2 := min_le_right _ _
        _ ≤ Real.sin θ ^ 2 := by nlinarith
  set s₀ : ℝ := min (Real.sin δ ^ 2) (Real.sin (Real.pi - η) ^ 2)
  have hs₀_pos : 0 < s₀ := lt_min
    (sq_pos_of_pos (Real.sin_pos_of_mem_Ioo ⟨hδ_pos, by linarith [hψtar_mem.2]⟩))
    (sq_pos_of_pos (Real.sin_pos_of_mem_Ioo ⟨by linarith [hψ₀_mem.1], by linarith⟩))
  set K : ℝ := (Real.pi - δ) / (b - a)
  have hK_pos : 0 < K := div_pos (by linarith [hδ_lt, hψtar_mem.2]) (sub_pos.2 hab)
  set Q : ℝ := (pmin⁻¹ + K) / s₀
  have hQ_pos : 0 < Q := div_pos (add_pos (inv_pos.2 hpmin) hK_pos) hs₀_pos
  set lam : ℝ := max 0 ((rmax + Q) / wmin)
  refine ⟨lam, ?_⟩
  have hlam_nonneg : 0 ≤ lam := le_max_left _ _
  have hlam_ge : (rmax + Q) / wmin ≤ lam := le_max_right _ _
  have hq_le : ∀ x ∈ Icc a b, r x - lam * w x ≤ -Q := fun x hx ↦ by
    have hr_le : r x ≤ rmax := hxr_max hx
    have hw_ge : wmin ≤ w x := hxw_min hx
    have h1 : rmax + Q ≤ lam * wmin := by
      have := mul_le_mul_of_nonneg_right hlam_ge hwmin.le
      rwa [div_mul_cancel₀ _ hwmin.ne'] at this
    have h2 : lam * wmin ≤ lam * w x := mul_le_mul_of_nonneg_left hw_ge hlam_nonneg
    linarith
  set ψ := robinRawPhase p r w a b κa hab.le lam
  have hpr := (robinRaw_isPruferSolOn p r w hab hp hr hw hp_pos κa lam).1
  have hψ_cont := hpr.continuousOn_phase
  have hψ_deriv := fun x (hx : x ∈ Icc a b) ↦ hpr.hasDerivWithinAt_phase hx
  have hψa : ψ a = ψ₀ := robinRawPhase_left p r w a b κa hab.le lam
  have hd_bound : ∀ x ∈ Icc a b, ∀ θ ∈ Icc δ (Real.pi - η),
      Real.cos θ ^ 2 / p x + (r x - lam * w x) * Real.sin θ ^ 2 ≤ -K := by
    intro x hx θ hθ
    have hp_ge : pmin ≤ p x := hxp_min hx
    have h1 : Real.cos θ ^ 2 / p x ≤ pmin⁻¹ := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ hpmin hp_ge)
        (sq_nonneg _)).trans (mul_le_of_le_one_left (inv_nonneg.2 hpmin.le)
          (Real.cos_sq_le_one _))
    have h2 : (r x - lam * w x) * Real.sin θ ^ 2 ≤ -Q * s₀ := by
      calc (r x - lam * w x) * Real.sin θ ^ 2
          ≤ (-Q) * Real.sin θ ^ 2 := mul_le_mul_of_nonneg_right (hq_le x hx) (sq_nonneg _)
        _ ≤ (-Q) * s₀ := by
            have := mul_le_mul_of_nonneg_left (hsin_min_ge θ hθ) hQ_pos.le
            linarith
    have hQs : Q * s₀ = pmin⁻¹ + K := by dsimp only [Q]; field_simp [hs₀_pos.ne']
    linarith
  have hψ_lt_cap : ∀ x ∈ Icc a b, ψ x ≤ Real.pi - η := by
    by_contra hnot
    push Not at hnot
    let B : Set ℝ := Icc a b ∩ ψ ⁻¹' Ici (Real.pi - η)
    have hB_closed : IsClosed B :=
      hψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    obtain ⟨x₀, hx₀_icc, hx₀_gt⟩ := hnot
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      (isCompact_Icc.of_isClosed_subset hB_closed inter_subset_left).exists_isLeast
        ⟨x₀, hx₀_icc, hx₀_gt.le⟩
    have ht₀_icc : t₀ ∈ Icc a b := ht₀_mem.1
    have hψt₀_ge : Real.pi - η ≤ ψ t₀ := ht₀_mem.2
    have ha_lt_t₀ : a < t₀ := lt_of_le_of_ne ht₀_icc.1
      fun heq ↦ by rw [← heq, hψa] at hψt₀_ge; linarith
    have hψ_le_lt : ∀ t ∈ Ico a t₀, ψ t < Real.pi - η := fun t ht ↦ by
      by_contra hge; push Not at hge
      exact (ht₀_min ⟨⟨ht.1, ht.2.le.trans ht₀_icc.2⟩, hge⟩).not_gt ht.2
    have hψt₀_le : ψ t₀ ≤ Real.pi - η := by
      have : (𝓝[Ico a t₀] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
        rw [closure_Ico ha_lt_t₀.ne]; exact right_mem_Icc.2 ha_lt_t₀.le
      exact le_of_tendsto ((hψ_cont t₀ ht₀_icc).mono (Ico_subset_Icc_self.trans
        (Icc_subset_Icc_right ht₀_icc.2))).tendsto
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hψ_le_lt t ht).le)
    have hψt₀ : ψ t₀ = Real.pi - η := le_antisymm hψt₀_le hψt₀_ge
    have hψt₀_mem : ψ t₀ ∈ Icc δ (Real.pi - η) := by
      rw [hψt₀]; exact ⟨by dsimp only [δ, η]; linarith [hψ₀_mem.1, hψtar_mem.2], le_rfl⟩
    have hd_neg := hd_bound t₀ ht₀_icc (ψ t₀) hψt₀_mem
    have hge_zero := derivWithin_nonneg_of_Ico_le ht₀_icc ha_lt_t₀ (hψ_deriv t₀ ht₀_icc)
      fun t ht ↦ (hψ_le_lt t ht).le.trans_eq hψt₀.symm
    linarith
  by_contra hb_ge
  push Not at hb_ge
  have hψ_ge_δ : ∀ x ∈ Icc a b, δ ≤ ψ x := by
    by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx₀_icc, hx₀_lt⟩ := hnot
    let Cset : Set ℝ := Icc a b ∩ ψ ⁻¹' Iic δ
    have hC_closed : IsClosed Cset :=
      hψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    obtain ⟨t₁, ht₁_mem, ht₁_max⟩ :=
      (isCompact_Icc.of_isClosed_subset hC_closed inter_subset_left).exists_isGreatest
        ⟨x₀, hx₀_icc, hx₀_lt.le⟩
    have ht₁_icc : t₁ ∈ Icc a b := ht₁_mem.1
    have hψt₁_le : ψ t₁ ≤ δ := ht₁_mem.2
    have ht₁_lt_b : t₁ < b := lt_of_le_of_ne ht₁_icc.2
      fun heq ↦ by rw [heq] at hψt₁_le; linarith [hδ_lt]
    have hψ_gt_δ : ∀ t ∈ Ioc t₁ b, δ < ψ t := fun t ht ↦ by
      by_contra hle; push Not at hle
      exact (ht₁_max ⟨⟨ht₁_icc.1.trans ht.1.le, ht.2⟩, hle⟩).not_gt ht.1
    have hψt₁_ge : δ ≤ ψ t₁ := by
      have : (𝓝[Ioc t₁ b] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
        rw [closure_Ioc ht₁_lt_b.ne]; exact left_mem_Icc.2 ht₁_lt_b.le
      exact ge_of_tendsto ((hψ_cont t₁ ht₁_icc).mono (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc_left ht₁_icc.1))).tendsto
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hψ_gt_δ t ht).le)
    have hψt₁ : ψ t₁ = δ := le_antisymm hψt₁_le hψt₁_ge
    have hψt₁_mem : ψ t₁ ∈ Icc δ (Real.pi - η) := by
      rw [hψt₁]; exact ⟨le_rfl, by dsimp only [δ, η]; linarith [hψ₀_mem.1, hψtar_mem.2]⟩
    have hd_neg := hd_bound t₁ ht₁_icc (ψ t₁) hψt₁_mem
    have hge_zero := derivWithin_nonneg_of_Ioc_ge ht₁_icc ht₁_lt_b (hψ_deriv t₁ ht₁_icc)
      fun t ht ↦ hψt₁.trans_le (hψ_gt_δ t ht).le
    linarith
  have hd_all : ∀ x ∈ Icc a b,
      Real.cos (ψ x) ^ 2 / p x + (r x - lam * w x) * Real.sin (ψ x) ^ 2 ≤ -K :=
    fun x hx ↦ hd_bound x hx (ψ x) ⟨hψ_ge_δ x hx, hψ_lt_cap x hx⟩
  have hanti : AntitoneOn (fun x ↦ ψ x + K * x) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (hψ_cont.add (continuousOn_const.mul continuousOn_id))
      (f' := fun x ↦ (Real.cos (ψ x) ^ 2 / p x +
        (r x - lam * w x) * Real.sin (ψ x) ^ 2) + K * 1) ?_ ?_
    · intro x hx
      have hd := (hψ_deriv x (interior_subset hx)).mono interior_subset
      exact hd.add ((hasDerivWithinAt_id x (interior (Icc a b))).const_mul K)
    · intro x hx
      simpa only [mul_one] using by linarith [hd_all x (interior_subset hx)]
  have hdiff_le := hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le
  have hKb : K * (b - a) = Real.pi - δ := by
    dsimp only [K]; field_simp [(sub_pos.2 hab).ne']
  linarith [hψa, hψ₀_mem.2]

private lemma exists_robinPrincipal_raw
    (p r w : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) (κa κb : ℝ) :
    ∃ lam : ℝ,
      robinRawPhase p r w a b κa hab.le lam b = Real.pi / 2 - Real.arctan κb := by
  obtain ⟨lam₁, hlam₁⟩ := exists_robinRawPhase_gt_pi p r w hab hp hr hw hp_pos hw_pos κa
  obtain ⟨lam₂, hlam₂⟩ := exists_robinRawPhase_lt_target p r w hab hp hr hw hp_pos hw_pos κa κb
  set f : ℝ → ℝ := fun lam ↦ robinRawPhase p r w a b κa hab.le lam b
  set ψtar : ℝ := Real.pi / 2 - Real.arctan κb
  have htar_lt_pi : ψtar < Real.pi := by
    have := Real.neg_pi_div_two_lt_arctan κb
    dsimp only [ψtar]; linarith
  have hlam_lt : lam₁ < lam₂ := by
    by_contra hge
    push Not at hge
    have hle := robinRawPhase_antitone p r w hab hp hr hw hp_pos hw_pos κa hge b
      (right_mem_Icc.2 hab.le)
    linarith
  have hf_cont : ContinuousOn f (Icc lam₁ lam₂) :=
    (continuous_robinRawPhase_terminal p r w hab.le hp hr hw hp_pos κa).continuousOn
  have hmem : ψtar ∈ Icc (f lam₂) (f lam₁) := ⟨hlam₂.le, htar_lt_pi.le.trans hlam₁.le⟩
  obtain ⟨lam₀, _, hlam₀⟩ := intermediate_value_Icc' hlam_lt.le hf_cont hmem
  exact ⟨lam₀, hlam₀⟩

/-- **Existence, uniqueness, and global smoothness of the principal Robin eigenpair.**
Under regular Sturm–Liouville hypotheses `a < b`, `p ∈ C¹([a, b])`, `r, w ∈ C⁰([a, b])`,
`p > 0`, `w > 0` on `[a, b]`, there exists a unique real eigenvalue `lam` admitting a strictly
positive, `L²(w)`-normalized Robin eigenfunction `u : ℝ → ℝ` on `[a, b]`, and `u` enjoys global
`C²(ℝ)` (resp. `C³(ℝ)`) regularity whenever `p > 0` on `ℝ` and `p ∈ C¹(ℝ)` (resp. `p ∈ C²(ℝ)`
and `r, w ∈ C¹(ℝ)`). -/
theorem existsUnique_robinPrincipal_global
    (p r w : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hw_pos : ∀ x ∈ Icc a b, 0 < w x) (κa κb : ℝ) :
    ∃! lam : ℝ, ∃ u : ℝ → ℝ,
      IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam u ∧
      (∀ x ∈ Icc a b, 0 < u x) ∧
      (∫ x in a..b, w x * u x ^ 2 = 1) ∧
      ((ContDiff ℝ 1 p ∧ ∀ x : ℝ, 0 < p x) → ContDiff ℝ 2 u) ∧
      ((ContDiff ℝ 2 p ∧ ContDiff ℝ 1 r ∧ ContDiff ℝ 1 w ∧ ∀ x : ℝ, 0 < p x) →
        ContDiff ℝ 3 u) := by
  obtain ⟨lam₀, hphase⟩ :=
    exists_robinPrincipal_raw p r w hab hp.continuousOn hr hw hp_pos hw_pos κa κb
  have htar_lt_pi : Real.pi / 2 - Real.arctan κb < Real.pi := by
    have := Real.neg_pi_div_two_lt_arctan κb; linarith
  have hψ_mem : ∀ x ∈ Icc a b,
      robinRawPhase p r w a b κa hab.le lam₀ x ∈ Ioo 0 Real.pi :=
    robinRawPhase_mem_Ioo_of_terminal_lt_pi p r w hab hp.continuousOn hr hw hp_pos κa lam₀
      (by rw [hphase]; exact htar_lt_pi)
  have hrecon := robinRaw_isPruferSolOn p r w hab hp.continuousOn hr hw hp_pos κa lam₀
  have hsol_raw :=
    isSturmLiouvilleSolOn_robinRaw p r w hab.le hp.continuousOn hr hw hp_pos κa lam₀
  set u := robinRawU p r w a b κa hab.le lam₀
  set u₁ := robinRawU1 p r w a b κa hab.le lam₀
  have hraw_pos : ∀ x ∈ Icc a b, 0 < u x := fun x hx ↦ by
    rw [(hrecon.2 x hx).1]
    exact mul_pos (hrecon.1.pos_radius hx) (Real.sin_pos_of_mem_Ioo (hψ_mem x hx))
  have hleft_raw : u₁ a + κa * u a = 0 := by
    dsimp only [u, u₁]
    rw [robinRawU_left p r w hab.le hp.continuousOn hr hw hp_pos κa lam₀,
      robinRawU1_left p r w hab.le hp.continuousOn hr hw hp_pos κa lam₀]
    ring
  have hright_raw : u₁ b - κb * u b = 0 := by
    have hb_mem : b ∈ Icc a b := right_mem_Icc.2 hab.le
    rw [(hrecon.2 b hb_mem).1, (hrecon.2 b hb_mem).2, hphase,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
    have hsqrt_pos : 0 < Real.sqrt (1 + κb ^ 2) := Real.sqrt_pos.2 (by positivity)
    field_simp [hsqrt_pos.ne']
    ring
  have heig_raw : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam₀ u :=
    (isRobinSturmLiouvilleEigenpair_iff_isSturmLiouvilleSolOn hab hp hr hw hp_pos).2
      ⟨u₁, hsol_raw, hleft_raw, hright_raw⟩
  set N : ℝ := ∫ x in a..b, w x * u x ^ 2
  have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hN_pos : 0 < N := integral_pos_of_nonneg_continuousOn hab
    (hw.mul (heig_raw.contDiffOn.continuousOn.pow 2))
    (fun x hx ↦ mul_nonneg (hw_pos x hx).le (sq_nonneg _))
    hmid (mul_pos (hw_pos _ hmid) (sq_pos_of_pos (hraw_pos _ hmid)))
  set c : ℝ := (Real.sqrt N)⁻¹
  have hc_pos : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hN_pos)
  set φ₀ : ℝ → ℝ := fun x ↦ c * u x
  have hφ₀_eig : IsRobinSturmLiouvilleEigenpair p r w a b κa κb lam₀ φ₀ :=
    heig_raw.const_mul c
  have hφ₀_pos : ∀ x ∈ Icc a b, 0 < φ₀ x := fun x hx ↦ mul_pos hc_pos (hraw_pos x hx)
  have hφ₀_norm : ∫ x in a..b, w x * φ₀ x ^ 2 = 1 := by
    have heq : (fun x ↦ w x * φ₀ x ^ 2) = fun x ↦ c ^ 2 * (w x * u x ^ 2) := by
      ext x; dsimp only [φ₀]; ring
    rw [heq, intervalIntegral.integral_const_mul]
    change c ^ 2 * N = 1
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hN_pos.le, inv_mul_cancel₀ hN_pos.ne']
  have hglob_c1 : (Continuous p ∧ ∀ x : ℝ, 0 < p x) →
      (∀ x : ℝ, HasDerivAt u (u₁ x / p x) x) ∧ ContDiff ℝ 1 u := by
    rintro ⟨hp_cont, hp_glob_pos⟩
    have hp_ext : robinPExt p a b hab.le = p :=
      robinPExt_of_global p hab.le hp_cont hp_glob_pos
    have hu_deriv : ∀ x : ℝ, HasDerivAt u (u₁ x / p x) x := fun x ↦ by
      have hd :=
        (hasDerivAt_robinRaw_global p r w hab.le hp.continuousOn hr hw hp_pos κa lam₀ x).1
      rwa [hp_ext] at hd
    have hu₁_cont : Continuous u₁ := continuous_iff_continuousAt.2 fun x ↦
      (hasDerivAt_robinRaw_global p r w hab.le hp.continuousOn hr hw hp_pos κa lam₀ x).2
        |>.continuousAt
    refine ⟨hu_deriv, contDiff_one_iff_deriv.2 ⟨fun x ↦ (hu_deriv x).differentiableAt, ?_⟩⟩
    rw [show deriv u = fun x ↦ u₁ x / p x from funext fun x ↦ (hu_deriv x).deriv]
    exact hu₁_cont.div hp_cont fun x ↦ (hp_glob_pos x).ne'
  have hφ₀_c2 : (ContDiff ℝ 1 p ∧ ∀ x : ℝ, 0 < p x) → ContDiff ℝ 2 φ₀ := by
    rintro ⟨hp_c1, hp_glob_pos⟩
    obtain ⟨hu_deriv, hu_c1⟩ := hglob_c1 ⟨hp_c1.continuous, hp_glob_pos⟩
    have hu₁_deriv : ∀ x : ℝ,
        HasDerivAt u₁ (-((robinCExt r a b hab.le x -
          lam₀ * robinCExt w a b hab.le x) * u x)) x := fun x ↦
      (hasDerivAt_robinRaw_global p r w hab.le hp.continuousOn hr hw hp_pos κa lam₀ x).2
    have hu₁_c1 : ContDiff ℝ 1 u₁ := by
      refine contDiff_one_iff_deriv.2 ⟨fun x ↦ (hu₁_deriv x).differentiableAt, ?_⟩
      have hr_cont := continuous_robinCExt r hab.le hr
      have hw_cont := continuous_robinCExt w hab.le hw
      rw [show deriv u₁ = fun x ↦
          -((robinCExt r a b hab.le x - lam₀ * robinCExt w a b hab.le x) * u x) from
        funext fun x ↦ (hu₁_deriv x).deriv]
      exact ((hr_cont.sub (continuous_const.mul hw_cont)).mul hu_c1.continuous).neg
    have hu_c2 : ContDiff ℝ 2 u := by
      refine (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).2
        ⟨hu_c1.differentiable one_ne_zero, fun hc ↦ by simp at hc, ?_⟩
      rw [show deriv u = fun x ↦ u₁ x / p x from funext fun x ↦ (hu_deriv x).deriv]
      exact hu₁_c1.div hp_c1 fun x ↦ (hp_glob_pos x).ne'
    exact contDiff_const.mul hu_c2
  have hφ₀_c3 :
      (ContDiff ℝ 2 p ∧ ContDiff ℝ 1 r ∧ ContDiff ℝ 1 w ∧ ∀ x : ℝ, 0 < p x) →
        ContDiff ℝ 3 φ₀ := by
    rintro ⟨hp_c2, hr_c1, hw_c1, hp_glob_pos⟩
    obtain ⟨hu_deriv, hu_c1⟩ := hglob_c1 ⟨hp_c2.continuous, hp_glob_pos⟩
    have hr_ext : robinCExt r a b hab.le = r := robinCExt_of_global r hab.le hr_c1.continuous
    have hw_ext : robinCExt w a b hab.le = w := robinCExt_of_global w hab.le hw_c1.continuous
    have hu₁_deriv : ∀ x : ℝ, HasDerivAt u₁ (-((r x - lam₀ * w x) * u x)) x := fun x ↦ by
      have hd :=
        (hasDerivAt_robinRaw_global p r w hab.le hp.continuousOn hr hw hp_pos κa lam₀ x).2
      rwa [hr_ext, hw_ext] at hd
    have hu₁_c2 : ContDiff ℝ 2 u₁ := by
      refine (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).2
        ⟨fun x ↦ (hu₁_deriv x).differentiableAt, fun hc ↦ by simp at hc, ?_⟩
      rw [show deriv u₁ = fun x ↦ -((r x - lam₀ * w x) * u x) from
        funext fun x ↦ (hu₁_deriv x).deriv]
      exact ((hr_c1.sub (contDiff_const.mul hw_c1)).mul hu_c1).neg
    have hu_c3 : ContDiff ℝ 3 u := by
      refine (contDiff_succ_iff_deriv (n := (2 : ℕ∞ω))).2
        ⟨hu_c1.differentiable one_ne_zero, fun hc ↦ by simp at hc, ?_⟩
      rw [show deriv u = fun x ↦ u₁ x / p x from funext fun x ↦ (hu_deriv x).deriv]
      exact hu₁_c2.div hp_c2 fun x ↦ (hp_glob_pos x).ne'
    exact contDiff_const.mul hu_c3
  refine ⟨lam₀, ⟨φ₀, hφ₀_eig, hφ₀_pos, hφ₀_norm, hφ₀_c2, hφ₀_c3⟩, ?_⟩
  rintro lam₁ ⟨u₁', hu₁_eig, hu₁_pos, _⟩
  exact robinEigenpair_eq_of_pos_on_Ioo hp hw hw_pos hu₁_eig hφ₀_eig
    (fun x hx ↦ hu₁_pos x (Ioo_subset_Icc_self hx))
    (fun x hx ↦ hφ₀_pos x (Ioo_subset_Icc_self hx))

end PruferPhase

end ODE
