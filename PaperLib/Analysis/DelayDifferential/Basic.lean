/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Foundations for Linear Delay Differential Equations

Core definitions and basic calculus, measurability, uniqueness, and oscillation lemmas for
first-order linear delay differential equations $x'(t) + c(t) x(\tau(t)) = 0$ on half-lines
$[a, \infty)$ with locally integrable coefficient $c$ and Lebesgue-measurable admissible
delay $\tau$.

## Main declarations

* Minimal delayed argument: `ODE.tauMin`, `ODE.tauMin_def`, `ODE.tauMin_apply`,
  `ODE.tauMin_le_apply`, `ODE.tauMin_le_self`, `ODE.le_tauMin`, `ODE.bddBelow_image_Ici_mono`,
  `ODE.tauMin_mono`, `ODE.bddBelow_image_Ici_of_tendsto`, `ODE.tendsto_tauMin_atTop`,
  `ODE.tendsto_tauMin_iterate_atTop`, `ODE.tauMin_iterate_le_self`,
  `ODE.tauMin_le_of_le_of_nonneg`, `ODE.tauMin_id`, `ODE.tauMin_sub_const`.
* Admissible delays & thresholds: `ODE.IsAdmissibleDelay`, `ODE.isAdmissibleDelay_def`,
  `ODE.isAdmissibleDelay_iff`, `ODE.IsAdmissibleDelay.aemeasurable`,
  `ODE.IsAdmissibleDelay.le_self`, `ODE.IsAdmissibleDelay.tendsto`,
  `ODE.isAdmissibleDelay_of_measurable`, `ODE.isAdmissibleDelay_of_nullMeasurable`,
  `ODE.IsAdmissibleDelay.mono_basepoint`, `ODE.HasDelayThreshold`, `ODE.hasDelayThreshold_def`,
  `ODE.hasDelayThreshold_iff`, `ODE.HasDelayThreshold.bddBelow_rho`,
  `ODE.HasDelayThreshold.lt_tauMin_rho`, `ODE.HasDelayThreshold.a_lt_tauMin_rho`,
  `ODE.HasDelayThreshold.a_lt_rho`, `ODE.HasDelayThreshold.mono_rho`,
  `ODE.exists_hasDelayThreshold`, `ODE.setOf_lt_tauMin_zero_eq`,
  `ODE.hasDelayThreshold_zero_iff`.
* Locally absolutely continuous functions on rays: `ODE.IsLocallyACOnIci`,
  `ODE.isLocallyACOnIci_def`, `ODE.isLocallyACOnIci_iff`,
  `ODE.IsLocallyACOnIci.absolutelyContinuousOnInterval`,
  `ODE.IsLocallyACOnIci.continuousOn`, `ODE.IsLocallyACOnIci.mono`, `ODE.isLocallyACOnIci_const`,
  `ODE.isLocallyACOnIci_zero`, `ODE.IsLocallyACOnIci.neg`, `ODE.IsLocallyACOnIci.smul`,
  `ODE.IsLocallyACOnIci.add`, `ODE.IsLocallyACOnIci.sub`, `ODE.IsLocallyACOnIci.mul`,
  `ODE.IsLocallyACOnIci.intervalIntegrable_deriv`, `ODE.IsLocallyACOnIci.integral_deriv_eq_sub`,
  `ODE.IsLocallyACOnIci.ae_differentiableAt`, `ODE.isLocallyACOnIci_of_hasDerivAt_off_countable`,
  `ODE.isLocallyACOnIci_of_hasDerivAt_off_countable_of_intervalIntegrable`,
  `ODE.isLocallyACOnIci_of_contDiffOn`.
* Linear delay differential solutions & uniqueness: `ODE.IsLinearDelaySolOn`,
  `ODE.isLinearDelaySolOn_def`, `ODE.isLinearDelaySolOn_iff`,
  `ODE.isLinearDelaySolOn_iff_ae_deriv_add_eq_zero`, `ODE.isLinearDelaySolOn_zero`,
  `ODE.IsLinearDelaySolOn.neg`, `ODE.IsLinearDelaySolOn.smul`, `ODE.IsLinearDelaySolOn.add`,
  `ODE.IsLinearDelaySolOn.sub`, `ODE.IsLinearDelaySolOn.mono_t₀`,
  `ODE.IsLinearDelaySolOn.intervalIntegrable_mul_comp`, `ODE.IsLinearDelaySolOn.integral_eq_sub`,
  `ODE.IsLinearDelaySolOn.abs_sub_le_integral`, `ODE.eqOn_zero_of_eqOn_zero_Icc`,
  `ODE.eqOn_zero_of_eqOn_zero_Icc_of_nonneg`, `ODE.eqOn_zero_of_eqOn_zero_Icc_of_bddBelow`.
* Oscillation & trichotomy: `ODE.IsOscillatory`, `ODE.isOscillatory_def`, `ODE.isOscillatory_iff`,
  `ODE.isOscillatory_zero`, `ODE.IsOscillatory.neg`, `ODE.isOscillatory_neg_iff`,
  `ODE.IsOscillatory.smul`, `ODE.not_isOscillatory_iff_eventually_pos_or_neg`,
  `ODE.isOscillatory_or_eventually_pos_or_neg`.
* Witnesses: `ODE.isAdmissibleDelay_sub_const`, `ODE.not_isAdmissibleDelay_add_one`,
  `ODE.hasDelayThreshold_id`, `ODE.not_hasDelayThreshold_const_half`,
  `ODE.not_isLocallyACOnIci_indicator`, `ODE.isLinearDelaySolOn_exp_neg`,
  `ODE.isLinearDelaySolOn_sin_half_pi`, `ODE.not_isLinearDelaySolOn_one`,
  `ODE.isOscillatory_sin`, `ODE.not_isOscillatory_one`.

## References

* John Ioannis Stavroulakis, Elena Braverman, *Stability and oscillation of linear delay
  differential equations*, arXiv:2012.10726 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Minimal Delayed Argument `tauMin` -/

section TauMin

/-- Minimal delayed argument $\tau_{\min}(t) = \inf_{v \ge t} \tau(v)$ on $[t, \infty)$
(totalized to `0` in $\mathbb{R}$ when `τ '' Ici t` is not bounded below). -/
noncomputable def tauMin (τ : ℝ → ℝ) (t : ℝ) : ℝ := sInf (τ '' Ici t)

/-- Definitional unfolding of `ODE.tauMin` as a function. -/
theorem tauMin_def (τ : ℝ → ℝ) : tauMin τ = fun t ↦ sInf (τ '' Ici t) := rfl

/-- Pointwise evaluation of `ODE.tauMin`. -/
@[grind =]
theorem tauMin_apply (τ : ℝ → ℝ) (t : ℝ) : tauMin τ t = sInf (τ '' Ici t) := rfl

/-- When `τ '' Ici t` is bounded below, `tauMin τ t` bounds `τ v` from below for all `v ≥ t`. -/
theorem tauMin_le_apply {τ : ℝ → ℝ} {t v : ℝ} (hbdd : BddBelow (τ '' Ici t)) (htv : t ≤ v) :
    tauMin τ t ≤ τ v :=
  csInf_le hbdd ⟨v, htv, rfl⟩

/-- When `τ '' Ici t` is bounded below and `τ t ≤ t`, we have `tauMin τ t ≤ t`. -/
theorem tauMin_le_self {τ : ℝ → ℝ} {t : ℝ} (hbdd : BddBelow (τ '' Ici t)) (ht : τ t ≤ t) :
    tauMin τ t ≤ t :=
  (tauMin_le_apply hbdd le_rfl).trans ht

/-- Any uniform lower bound on `τ` over `Ici t` is a lower bound for `tauMin τ t`. -/
theorem le_tauMin {τ : ℝ → ℝ} {t M : ℝ} (hM : ∀ v ≥ t, M ≤ τ v) : M ≤ tauMin τ t :=
  le_csInf ⟨τ t, t, le_rfl, rfl⟩ fun _ ⟨v, hv, hvt⟩ ↦ hvt ▸ hM v hv

/-- Lower boundedness of `τ '' Ici t` persists to smaller rays `Ici u` for `t ≤ u`. -/
theorem bddBelow_image_Ici_mono {τ : ℝ → ℝ} {t u : ℝ} (htu : t ≤ u)
    (hbdd : BddBelow (τ '' Ici t)) : BddBelow (τ '' Ici u) :=
  hbdd.mono (image_mono (Ici_subset_Ici.mpr htu))

/-- `tauMin τ` is monotone on rays where `τ` is bounded below. -/
theorem tauMin_mono {τ : ℝ → ℝ} {t u : ℝ} (htu : t ≤ u) (hbdd : BddBelow (τ '' Ici t)) :
    tauMin τ t ≤ tauMin τ u :=
  csInf_le_csInf hbdd ⟨τ u, u, le_rfl, rfl⟩ (image_mono (Ici_subset_Ici.mpr htu))

/-- If `τ t → +∞` as `t → +∞`, then `τ '' Ici t` is bounded below for all sufficiently large `t`.
-/
theorem bddBelow_image_Ici_of_tendsto {τ : ℝ → ℝ} (hτ : Tendsto τ atTop atTop) :
    ∃ T : ℝ, ∀ t ≥ T, BddBelow (τ '' Ici t) := by
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp hτ 0
  refine ⟨T, fun t ht ↦ ⟨0, fun y hy ↦ ?_⟩⟩
  rcases hy with ⟨v, hv, rfl⟩
  exact hT v (ht.trans hv)

/-- If `τ t → +∞` as `t → +∞`, then `tauMin τ t → +∞` as `t → +∞`. -/
theorem tendsto_tauMin_atTop {τ : ℝ → ℝ} (hτ : Tendsto τ atTop atTop) :
    Tendsto (tauMin τ) atTop atTop := by
  rw [tendsto_atTop_atTop] at hτ ⊢
  intro M
  obtain ⟨T, hT⟩ := hτ M
  exact ⟨T, fun t ht ↦ le_tauMin fun v hv ↦ hT v (ht.trans hv)⟩

/-- If `τ t → +∞` as `t → +∞`, then every `k`-fold iterate `(tauMin τ)^[k]` tends to `+∞`. -/
theorem tendsto_tauMin_iterate_atTop {τ : ℝ → ℝ} (hτ : Tendsto τ atTop atTop) (k : ℕ) :
    Tendsto (tauMin τ)^[k] atTop atTop := by
  induction k with
  | zero => simpa using tendsto_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact (tendsto_tauMin_atTop hτ).comp ih

/-- Under `τ u ≤ u` on `Ici a` and `BddBelow (τ '' Ici a)`, if all intermediate iterates
`(tauMin τ)^[j] t` (`j < k`) remain in `Ici a`, then `(tauMin τ)^[k] t ≤ t`. -/
theorem tauMin_iterate_le_self {τ : ℝ → ℝ} {a t : ℝ} {k : ℕ} (hτ : ∀ u ≥ a, τ u ≤ u)
    (hbdd : BddBelow (τ '' Ici a)) (hge : ∀ j < k, a ≤ (tauMin τ)^[j] t) :
    (tauMin τ)^[k] t ≤ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hge_k : ∀ j < k, a ≤ (tauMin τ)^[j] t := fun j hj ↦ hge j (Nat.lt_succ_of_lt hj)
    have hak : a ≤ (tauMin τ)^[k] t := hge k (Nat.lt_succ_self k)
    rw [Function.iterate_succ_apply']
    exact (tauMin_le_self (bddBelow_image_Ici_mono hak hbdd) (hτ _ hak)).trans (ih hge_k)

/-- If `t₀ ≤ t₁`, `0 ≤ t₁`, and `τ t₁ ≤ t₁`, then `tauMin τ t₀ ≤ t₁` unconditionally (even when
`τ '' Ici t₀` is not bounded below, since `sInf` of an unbounded-below set defaults to `0`). -/
theorem tauMin_le_of_le_of_nonneg {τ : ℝ → ℝ} {t₀ t₁ : ℝ} (ht₀t₁ : t₀ ≤ t₁) (ht₁ : 0 ≤ t₁)
    (hle : τ t₁ ≤ t₁) : tauMin τ t₀ ≤ t₁ := by
  by_cases hbdd : BddBelow (τ '' Ici t₀)
  · exact (tauMin_le_apply hbdd ht₀t₁).trans hle
  · rw [tauMin_apply, Real.sInf_of_not_bddBelow hbdd]
    exact ht₁

/-- `tauMin` of the identity delay equals `t`. -/
@[simp]
theorem tauMin_id (t : ℝ) : tauMin id t = t := by
  refine le_antisymm ?_ (le_tauMin fun _ hv ↦ hv)
  exact tauMin_le_self ⟨t, fun _ ⟨_, hv, hEq⟩ ↦ hEq ▸ hv⟩ le_rfl

/-- `tauMin` of a constant-lag delay `s ↦ s - r` equals `t - r`. -/
theorem tauMin_sub_const (r t : ℝ) : tauMin (fun s ↦ s - r) t = t - r := by
  refine le_antisymm ?_ (le_tauMin fun v hv ↦ sub_le_sub_right hv r)
  exact tauMin_le_apply ⟨t - r, fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ sub_le_sub_right hv r⟩ le_rfl

end TauMin

/-! ### 2. Admissible Delays and Thresholds -/

section AdmissibleDelay

/-- A delay function $\tau \colon \mathbb{R} \to \mathbb{R}$ is **admissible on $[a, \infty)$**
if it is a.e.-measurable with respect to Lebesgue measure restricted to $[a, \infty)$, satisfies
$\tau(t) \le t$ for all $t \ge a$, and satisfies $\lim_{t \to \infty} \tau(t) = +\infty$. -/
def IsAdmissibleDelay (τ : ℝ → ℝ) (a : ℝ) : Prop :=
  AEMeasurable τ (volume.restrict (Ici a)) ∧ (∀ t ≥ a, τ t ≤ t) ∧ Tendsto τ atTop atTop

/-- Definitional unfolding of `ODE.IsAdmissibleDelay`. -/
theorem isAdmissibleDelay_def (τ : ℝ → ℝ) (a : ℝ) :
    IsAdmissibleDelay τ a =
      (AEMeasurable τ (volume.restrict (Ici a)) ∧
        (∀ t ≥ a, τ t ≤ t) ∧ Tendsto τ atTop atTop) :=
  rfl

/-- Equivalence characterization of `ODE.IsAdmissibleDelay`. -/
@[simp, grind =]
theorem isAdmissibleDelay_iff (τ : ℝ → ℝ) (a : ℝ) :
    IsAdmissibleDelay τ a ↔
      AEMeasurable τ (volume.restrict (Ici a)) ∧ (∀ t ≥ a, τ t ≤ t) ∧ Tendsto τ atTop atTop :=
  Iff.rfl

/-- An admissible delay on `Ici a` is `AEMeasurable` on `volume.restrict (Ici a)`. -/
theorem IsAdmissibleDelay.aemeasurable {τ : ℝ → ℝ} {a : ℝ} (h : IsAdmissibleDelay τ a) :
    AEMeasurable τ (volume.restrict (Ici a)) :=
  h.1

/-- An admissible delay on `Ici a` satisfies `τ t ≤ t` for all `t ≥ a`. -/
theorem IsAdmissibleDelay.le_self {τ : ℝ → ℝ} {a : ℝ} (h : IsAdmissibleDelay τ a) {t : ℝ}
    (ht : a ≤ t) : τ t ≤ t :=
  h.2.1 t ht

/-- An admissible delay satisfies `Tendsto τ atTop atTop`. -/
theorem IsAdmissibleDelay.tendsto {τ : ℝ → ℝ} {a : ℝ} (h : IsAdmissibleDelay τ a) :
    Tendsto τ atTop atTop :=
  h.2.2

/-- A Borel-measurable delay satisfying `τ t ≤ t` on `Ici a` and `τ → +∞` is admissible. -/
theorem isAdmissibleDelay_of_measurable {τ : ℝ → ℝ} {a : ℝ} (hm : Measurable τ)
    (hle : ∀ t ≥ a, τ t ≤ t) (htend : Tendsto τ atTop atTop) : IsAdmissibleDelay τ a :=
  ⟨hm.aemeasurable, hle, htend⟩

/-- A Lebesgue (null) measurable delay satisfying `τ t ≤ t` on `Ici a` and `τ → +∞` is admissible.
-/
theorem isAdmissibleDelay_of_nullMeasurable {τ : ℝ → ℝ} {a : ℝ}
    (hm : NullMeasurable τ (volume.restrict (Ici a))) (hle : ∀ t ≥ a, τ t ≤ t)
    (htend : Tendsto τ atTop atTop) : IsAdmissibleDelay τ a :=
  ⟨hm.aemeasurable, hle, htend⟩

/-- Admissibility of a delay transfers upward to any larger basepoint `b ≥ a`. -/
theorem IsAdmissibleDelay.mono_basepoint {τ : ℝ → ℝ} {a b : ℝ} (h : IsAdmissibleDelay τ a)
    (hab : a ≤ b) : IsAdmissibleDelay τ b :=
  ⟨h.aemeasurable.mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr hab) le_rfl),
    fun _ ht ↦ h.le_self (hab.trans ht), h.tendsto⟩

end AdmissibleDelay

section DelayThreshold

/-- Pair $(t_1, \rho)$ forms a **delay threshold** above $a$ for $\tau$ if $a \le t_1$,
$\tau$ is bounded below on $[t_1, \infty)$ with $a < \tau_{\min}(t_1)$, the threshold set
$\{t > a : \mathrm{BddBelow}(\tau([t, \infty))) \land t_1 < \tau_{\min}(t)\}$ is nonempty, and
its infimum is strictly below $\rho$. (Explicit `Nonempty` and `BddBelow` guards rule out Lean's
totalized `sInf ∅ = 0` default.) -/
def HasDelayThreshold (τ : ℝ → ℝ) (a t₁ ρ : ℝ) : Prop :=
  a ≤ t₁ ∧ BddBelow (τ '' Ici t₁) ∧ a < tauMin τ t₁ ∧
    {t : ℝ | a < t ∧ BddBelow (τ '' Ici t) ∧ t₁ < tauMin τ t}.Nonempty ∧
    sInf {t : ℝ | a < t ∧ BddBelow (τ '' Ici t) ∧ t₁ < tauMin τ t} < ρ

/-- Definitional unfolding of `ODE.HasDelayThreshold`. -/
theorem hasDelayThreshold_def (τ : ℝ → ℝ) (a t₁ ρ : ℝ) :
    HasDelayThreshold τ a t₁ ρ =
      (a ≤ t₁ ∧ BddBelow (τ '' Ici t₁) ∧ a < tauMin τ t₁ ∧
        {t : ℝ | a < t ∧ BddBelow (τ '' Ici t) ∧ t₁ < tauMin τ t}.Nonempty ∧
        sInf {t : ℝ | a < t ∧ BddBelow (τ '' Ici t) ∧ t₁ < tauMin τ t} < ρ) :=
  rfl

/-- Equivalence characterization of `ODE.HasDelayThreshold`. -/
@[simp, grind =]
theorem hasDelayThreshold_iff (τ : ℝ → ℝ) (a t₁ ρ : ℝ) :
    HasDelayThreshold τ a t₁ ρ ↔
      a ≤ t₁ ∧ BddBelow (τ '' Ici t₁) ∧ a < tauMin τ t₁ ∧
        {t : ℝ | a < t ∧ BddBelow (τ '' Ici t) ∧ t₁ < tauMin τ t}.Nonempty ∧
        sInf {t : ℝ | a < t ∧ BddBelow (τ '' Ici t) ∧ t₁ < tauMin τ t} < ρ :=
  Iff.rfl

private lemma bddBelow_delayThresholdSet (τ : ℝ → ℝ) (a t₁ : ℝ) :
    BddBelow {t : ℝ | a < t ∧ BddBelow (τ '' Ici t) ∧ t₁ < tauMin τ t} :=
  ⟨a, fun _ ht ↦ ht.1.le⟩

private lemma exists_mem_delayThresholdSet_lt {τ : ℝ → ℝ} {a t₁ ρ : ℝ}
    (h : HasDelayThreshold τ a t₁ ρ) :
    ∃ t : ℝ, (a < t ∧ BddBelow (τ '' Ici t) ∧ t₁ < tauMin τ t) ∧ t < ρ :=
  (csInf_lt_iff (bddBelow_delayThresholdSet τ a t₁) h.2.2.2.1).mp h.2.2.2.2

/-- Lower-boundedness of `τ '' Ici ρ` from `HasDelayThreshold τ a t₁ ρ`. -/
theorem HasDelayThreshold.bddBelow_rho {τ : ℝ → ℝ} {a t₁ ρ : ℝ}
    (h : HasDelayThreshold τ a t₁ ρ) : BddBelow (τ '' Ici ρ) := by
  obtain ⟨_, ⟨_, hbdd_t, _⟩, htρ⟩ := exists_mem_delayThresholdSet_lt h
  exact bddBelow_image_Ici_mono htρ.le hbdd_t

/-- Strict delay threshold inequality `t₁ < tauMin τ ρ`. -/
theorem HasDelayThreshold.lt_tauMin_rho {τ : ℝ → ℝ} {a t₁ ρ : ℝ}
    (h : HasDelayThreshold τ a t₁ ρ) : t₁ < tauMin τ ρ := by
  obtain ⟨_, ⟨_, hbdd_t, ht₁_lt⟩, htρ⟩ := exists_mem_delayThresholdSet_lt h
  exact ht₁_lt.trans_le (tauMin_mono htρ.le hbdd_t)

/-- Strict lower bound `a < tauMin τ ρ` from `HasDelayThreshold τ a t₁ ρ`. -/
theorem HasDelayThreshold.a_lt_tauMin_rho {τ : ℝ → ℝ} {a t₁ ρ : ℝ}
    (h : HasDelayThreshold τ a t₁ ρ) : a < tauMin τ ρ :=
  h.1.trans_lt h.lt_tauMin_rho

/-- Strict threshold ordering `a < ρ` from `HasDelayThreshold τ a t₁ ρ`. -/
theorem HasDelayThreshold.a_lt_rho {τ : ℝ → ℝ} {a t₁ ρ : ℝ}
    (h : HasDelayThreshold τ a t₁ ρ) : a < ρ := by
  obtain ⟨_, ⟨hat, _, _⟩, htρ⟩ := exists_mem_delayThresholdSet_lt h
  exact hat.trans htρ

/-- Increasing the threshold upper bound `ρ ≤ ρ'` preserves `ODE.HasDelayThreshold`. -/
theorem HasDelayThreshold.mono_rho {τ : ℝ → ℝ} {a t₁ ρ ρ' : ℝ}
    (h : HasDelayThreshold τ a t₁ ρ) (hρ : ρ ≤ ρ') : HasDelayThreshold τ a t₁ ρ' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans_le hρ⟩

/-- Any admissible delay on `Ici a` admits a delay threshold pair `(t₁, ρ)`. -/
theorem exists_hasDelayThreshold {τ : ℝ → ℝ} {a : ℝ} (hτ : IsAdmissibleDelay τ a) :
    ∃ t₁ ρ : ℝ, HasDelayThreshold τ a t₁ ρ := by
  obtain ⟨T₀, hT₀⟩ := bddBelow_image_Ici_of_tendsto hτ.tendsto
  obtain ⟨T₁, hT₁⟩ := tendsto_atTop_atTop.mp (tendsto_tauMin_atTop hτ.tendsto) (a + 1)
  let t₁ : ℝ := max a (max T₀ T₁)
  have hat₁ : a ≤ t₁ := le_max_left a _
  have hbdd₁ : BddBelow (τ '' Ici t₁) := hT₀ t₁ ((le_max_left T₀ T₁).trans (le_max_right a _))
  have ha_lt₁ : a < tauMin τ t₁ := by
    have hle : a + 1 ≤ tauMin τ t₁ := hT₁ t₁ ((le_max_right T₀ T₁).trans (le_max_right a _))
    linarith
  obtain ⟨T₂, hT₂⟩ := tendsto_atTop_atTop.mp (tendsto_tauMin_atTop hτ.tendsto) (t₁ + 1)
  let t₂ : ℝ := max (a + 1) (max T₀ T₂)
  have ht₂_mem : t₂ ∈ {t : ℝ | a < t ∧ BddBelow (τ '' Ici t) ∧ t₁ < tauMin τ t} := by
    refine ⟨by linarith [le_max_left (a + 1) (max T₀ T₂)],
      hT₀ t₂ ((le_max_left T₀ T₂).trans (le_max_right (a + 1) _)), ?_⟩
    have hle : t₁ + 1 ≤ tauMin τ t₂ := hT₂ t₂ ((le_max_right T₀ T₂).trans (le_max_right (a + 1) _))
    linarith
  let S := {t : ℝ | a < t ∧ BddBelow (τ '' Ici t) ∧ t₁ < tauMin τ t}
  refine ⟨t₁, sInf S + 1, hat₁, hbdd₁, ha_lt₁, ⟨t₂, ht₂_mem⟩, by linarith⟩

/-- At basepoint `a = 0` with `0 ≤ t₁`, the `BddBelow` guard inside the threshold set is redundant
because `t₁ < tauMin τ t` forces `0 < sInf (τ '' Ici t)` and hence `BddBelow (τ '' Ici t)`. -/
theorem setOf_lt_tauMin_zero_eq {τ : ℝ → ℝ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    {t : ℝ | 0 < t ∧ BddBelow (τ '' Ici t) ∧ t₁ < tauMin τ t} =
      {t : ℝ | 0 < t ∧ t₁ < tauMin τ t} := by
  ext t
  refine ⟨fun ⟨ht, _, hlt⟩ ↦ ⟨ht, hlt⟩, fun ⟨ht, hlt⟩ ↦ ⟨ht, ?_, hlt⟩⟩
  by_contra hnot
  have hzero : tauMin τ t = 0 := by rw [tauMin_apply, Real.sInf_of_not_bddBelow hnot]
  linarith

/-- Simplified characterization of `ODE.HasDelayThreshold` at basepoint `a = 0`. -/
theorem hasDelayThreshold_zero_iff {τ : ℝ → ℝ} {t₁ ρ : ℝ} :
    HasDelayThreshold τ 0 t₁ ρ ↔
      0 ≤ t₁ ∧ 0 < tauMin τ t₁ ∧
        {t : ℝ | 0 < t ∧ t₁ < tauMin τ t}.Nonempty ∧
        sInf {t : ℝ | 0 < t ∧ t₁ < tauMin τ t} < ρ := by
  constructor
  · intro ⟨ht₁, _, hlt₁, hne, hsInf⟩
    rw [setOf_lt_tauMin_zero_eq ht₁] at hne hsInf
    exact ⟨ht₁, hlt₁, hne, hsInf⟩
  · intro ⟨ht₁, hlt₁, hne, hsInf⟩
    have hbdd₁ : BddBelow (τ '' Ici t₁) := by
      by_contra hnot
      have hzero : tauMin τ t₁ = 0 := by rw [tauMin_apply, Real.sInf_of_not_bddBelow hnot]
      linarith
    rw [← setOf_lt_tauMin_zero_eq ht₁] at hne hsInf
    exact ⟨ht₁, hbdd₁, hlt₁, hne, hsInf⟩

end DelayThreshold

/-! ### 3. Locally Absolutely Continuous Functions on `[b, ∞)` -/

section LocallyAC

/-- A function $x \colon \mathbb{R} \to \mathbb{R}$ is **locally absolutely continuous on
$[b, \infty)$** if it is absolutely continuous on every compact subinterval $[u, v]$ with
$b \le u \le v$. -/
def IsLocallyACOnIci (x : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ ⦃u v : ℝ⦄, b ≤ u → u ≤ v → AbsolutelyContinuousOnInterval x u v

/-- Definitional unfolding of `ODE.IsLocallyACOnIci`. -/
theorem isLocallyACOnIci_def (x : ℝ → ℝ) (b : ℝ) :
    IsLocallyACOnIci x b =
      (∀ ⦃u v : ℝ⦄, b ≤ u → u ≤ v → AbsolutelyContinuousOnInterval x u v) :=
  rfl

/-- Equivalence characterization of `ODE.IsLocallyACOnIci`. -/
@[simp, grind =]
theorem isLocallyACOnIci_iff (x : ℝ → ℝ) (b : ℝ) :
    IsLocallyACOnIci x b ↔ ∀ ⦃u v : ℝ⦄, b ≤ u → u ≤ v → AbsolutelyContinuousOnInterval x u v :=
  Iff.rfl

/-- Symmetric interval absolute continuity on `uIcc u v` for any `u, v ≥ b`. -/
theorem IsLocallyACOnIci.absolutelyContinuousOnInterval {x : ℝ → ℝ} {b u v : ℝ}
    (hx : IsLocallyACOnIci x b) (hu : b ≤ u) (hv : b ≤ v) :
    AbsolutelyContinuousOnInterval x u v := by
  rcases le_total u v with huv | hvu
  · exact hx hu huv
  · exact (hx hv hvu).symm

/-- Any function locally absolutely continuous on `Ici b` is continuous on `Ici b`. -/
theorem IsLocallyACOnIci.continuousOn {x : ℝ → ℝ} {b : ℝ} (hx : IsLocallyACOnIci x b) :
    ContinuousOn x (Ici b) := by
  intro t ht
  have hbt : b ≤ t := ht
  have hcont : ContinuousOn x (Icc b (t + 1)) := by
    simpa [uIcc_of_le (by linarith : b ≤ t + 1)] using
      (hx (u := b) (v := t + 1) le_rfl (by linarith)).continuousOn
  have hmem : Icc b (t + 1) ∈ 𝓝[Ici b] t := mem_nhdsWithin.mpr
    ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun _ ⟨hy₁, hy₂⟩ ↦ ⟨hy₂, hy₁.le⟩⟩
  exact (hcont t ⟨hbt, by linarith⟩).mono_left (nhdsWithin_le_iff.mpr hmem)

/-- Local absolute continuity on `Ici b` restricts to `Ici b'` for `b ≤ b'`. -/
theorem IsLocallyACOnIci.mono {x : ℝ → ℝ} {b b' : ℝ} (hx : IsLocallyACOnIci x b) (hbb' : b ≤ b') :
    IsLocallyACOnIci x b' :=
  fun _ _ hu huv ↦ hx (hbb'.trans hu) huv

/-- Constant functions are locally absolutely continuous on `Ici b`. -/
theorem isLocallyACOnIci_const (c b : ℝ) : IsLocallyACOnIci (fun _ ↦ c) b :=
  fun _ _ _ _ ↦ (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

/-- The zero function is locally absolutely continuous on `Ici b`. -/
theorem isLocallyACOnIci_zero (b : ℝ) : IsLocallyACOnIci (0 : ℝ → ℝ) b :=
  isLocallyACOnIci_const 0 b

/-- Negation preserves `ODE.IsLocallyACOnIci`. -/
theorem IsLocallyACOnIci.neg {x : ℝ → ℝ} {b : ℝ} (hx : IsLocallyACOnIci x b) :
    IsLocallyACOnIci (-x) b :=
  fun _ _ hu huv ↦ (hx hu huv).neg

/-- Scalar multiplication preserves `ODE.IsLocallyACOnIci`. -/
theorem IsLocallyACOnIci.smul {x : ℝ → ℝ} {b : ℝ} (c : ℝ) (hx : IsLocallyACOnIci x b) :
    IsLocallyACOnIci (c • x) b :=
  fun _ _ hu huv ↦ (hx hu huv).const_smul c

/-- Addition preserves `ODE.IsLocallyACOnIci`. -/
theorem IsLocallyACOnIci.add {x y : ℝ → ℝ} {b : ℝ} (hx : IsLocallyACOnIci x b)
    (hy : IsLocallyACOnIci y b) : IsLocallyACOnIci (x + y) b :=
  fun _ _ hu huv ↦ (hx hu huv).add (hy hu huv)

/-- Subtraction preserves `ODE.IsLocallyACOnIci`. -/
theorem IsLocallyACOnIci.sub {x y : ℝ → ℝ} {b : ℝ} (hx : IsLocallyACOnIci x b)
    (hy : IsLocallyACOnIci y b) : IsLocallyACOnIci (x - y) b :=
  fun _ _ hu huv ↦ (hx hu huv).sub (hy hu huv)

/-- Pointwise multiplication preserves `ODE.IsLocallyACOnIci`. -/
theorem IsLocallyACOnIci.mul {x y : ℝ → ℝ} {b : ℝ} (hx : IsLocallyACOnIci x b)
    (hy : IsLocallyACOnIci y b) : IsLocallyACOnIci (x * y) b :=
  fun _ _ hu huv ↦ (hx hu huv).mul (hy hu huv)

/-- The classical derivative of a locally AC function on `Ici b` is interval integrable on any
`u..v` with `b ≤ u` and `b ≤ v`. -/
theorem IsLocallyACOnIci.intervalIntegrable_deriv {x : ℝ → ℝ} {b u v : ℝ}
    (hx : IsLocallyACOnIci x b) (hu : b ≤ u) (hv : b ≤ v) :
    IntervalIntegrable (deriv x) volume u v :=
  (hx.absolutelyContinuousOnInterval hu hv).intervalIntegrable_deriv

/-- Fundamental theorem of calculus for `ODE.IsLocallyACOnIci`: `∫ t in u..v, deriv x t = x v - x u`
for all `u, v ≥ b`. -/
theorem IsLocallyACOnIci.integral_deriv_eq_sub {x : ℝ → ℝ} {b u v : ℝ}
    (hx : IsLocallyACOnIci x b) (hu : b ≤ u) (hv : b ≤ v) :
    ∫ t in u..v, deriv x t = x v - x u :=
  (hx.absolutelyContinuousOnInterval hu hv).integral_deriv_eq_sub

/-- Any locally AC function on `Ici b` is differentiable almost everywhere on `Ici b`. -/
theorem IsLocallyACOnIci.ae_differentiableAt {x : ℝ → ℝ} {b : ℝ} (hx : IsLocallyACOnIci x b) :
    ∀ᵐ t ∂volume.restrict (Ici b), DifferentiableAt ℝ x t := by
  rw [ae_restrict_iff' measurableSet_Ici]
  have hpiece : ∀ n : ℕ, ∀ᵐ t, t ∈ uIcc b (b + (n + 1 : ℝ)) → DifferentiableAt ℝ x t :=
    fun n ↦ (hx le_rfl (by linarith : b ≤ b + (n + 1 : ℝ))).ae_differentiableAt
  filter_upwards [ae_all_iff.mpr hpiece] with t ht hbt
  obtain ⟨n, hn⟩ := exists_nat_gt (t - b)
  refine ht n ?_
  rw [uIcc_of_le (by linarith : b ≤ b + (n + 1 : ℝ))]
  exact ⟨hbt, by linarith⟩

/-- A continuous function on `Ici b` having an interval-integrable derivative `x'` off a
countable set `s` is locally absolutely continuous on `Ici b`. -/
theorem isLocallyACOnIci_of_hasDerivAt_off_countable_of_intervalIntegrable
    {x x' : ℝ → ℝ} {b : ℝ} {s : Set ℝ} (hx : ContinuousOn x (Ici b)) (hs : s.Countable)
    (hd : ∀ t ∈ Ioi b \ s, HasDerivAt x (x' t) t)
    (hi : ∀ ⦃u v : ℝ⦄, b ≤ u → u ≤ v → IntervalIntegrable x' volume u v) :
    IsLocallyACOnIci x b := by
  intro u v hu huv
  refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (hx.mono (by rw [uIcc_of_le huv]; exact fun _ hy ↦ hu.trans hy.1)) hs ?_ (hi hu huv)
  intro t ⟨ht_mem, hts⟩
  rw [min_eq_left huv, max_eq_right huv] at ht_mem
  exact hd t ⟨lt_of_le_of_lt hu ht_mem.1, hts⟩

/-- A continuous function on `Ici b` having a locally integrable derivative `x'` on `Ici b` off a
countable set `s` is locally absolutely continuous on `Ici b`. -/
theorem isLocallyACOnIci_of_hasDerivAt_off_countable {x x' : ℝ → ℝ} {b : ℝ} {s : Set ℝ}
    (hx : ContinuousOn x (Ici b)) (hs : s.Countable)
    (hd : ∀ t ∈ Ioi b \ s, HasDerivAt x (x' t) t)
    (hi : LocallyIntegrableOn x' (Ici b) volume) : IsLocallyACOnIci x b :=
  isLocallyACOnIci_of_hasDerivAt_off_countable_of_intervalIntegrable hx hs hd fun _ _ hu huv ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
      (hi.integrableOn_compact_subset (fun _ hy ↦ hu.trans hy.1) isCompact_Icc)

/-- Any `C¹` function on `Ici b` is locally absolutely continuous on `Ici b`. -/
theorem isLocallyACOnIci_of_contDiffOn {x : ℝ → ℝ} {b : ℝ} (hx : ContDiffOn ℝ 1 x (Ici b)) :
    IsLocallyACOnIci x b :=
  fun _ _ hu huv ↦
    ContDiffOn.absolutelyContinuousOnInterval
      (hx.mono (by rw [uIcc_of_le huv]; exact fun _ hy ↦ hu.trans hy.1))

end LocallyAC

/-! ### 4. Linear Delay Differential Solutions and Uniqueness -/

section LinearDelaySol

/-- A function $x \colon \mathbb{R} \to \mathbb{R}$ is a **solution of the linear delay differential
equation** $x'(t) + c(t) x(\tau(t)) = 0$ on $[t_0, \infty)$ if $x$ is locally absolutely continuous
on $[\tau_{\min}(t_0), \infty)$ and satisfies $x'(t) = -c(t) x(\tau(t))$ at almost every
$t \in [t_0, \infty)$. -/
def IsLinearDelaySolOn (c τ : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → ℝ) : Prop :=
  IsLocallyACOnIci x (tauMin τ t₀) ∧
    ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (-c t * x (τ t)) t

/-- Definitional unfolding of `ODE.IsLinearDelaySolOn`. -/
theorem isLinearDelaySolOn_def (c τ : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → ℝ) :
    IsLinearDelaySolOn c τ t₀ x =
      (IsLocallyACOnIci x (tauMin τ t₀) ∧
        ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (-c t * x (τ t)) t) :=
  rfl

/-- Equivalence characterization of `ODE.IsLinearDelaySolOn`. -/
@[simp, grind =]
theorem isLinearDelaySolOn_iff (c τ : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → ℝ) :
    IsLinearDelaySolOn c τ t₀ x ↔
      IsLocallyACOnIci x (tauMin τ t₀) ∧
        ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (-c t * x (τ t)) t :=
  Iff.rfl

/-- Local absolute continuity component of `ODE.IsLinearDelaySolOn`. -/
theorem IsLinearDelaySolOn.locallyAC {c τ : ℝ → ℝ} {t₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsLinearDelaySolOn c τ t₀ x) : IsLocallyACOnIci x (tauMin τ t₀) :=
  hx.1

/-- Almost-everywhere derivative component of `ODE.IsLinearDelaySolOn`. -/
theorem IsLinearDelaySolOn.ae_hasDerivAt {c τ : ℝ → ℝ} {t₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsLinearDelaySolOn c τ t₀ x) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (-c t * x (τ t)) t :=
  hx.2

/-- When `tauMin τ t₀ ≤ t₀`, `IsLinearDelaySolOn c τ t₀ x` is equivalent to local absolute
continuity on `[tauMin τ t₀, ∞)` together with `deriv x t + c t * x (τ t) = 0` a.e. on `[t₀, ∞)`.
-/
theorem isLinearDelaySolOn_iff_ae_deriv_add_eq_zero {c τ : ℝ → ℝ} {t₀ : ℝ} {x : ℝ → ℝ}
    (hτ : tauMin τ t₀ ≤ t₀) :
    IsLinearDelaySolOn c τ t₀ x ↔
      IsLocallyACOnIci x (tauMin τ t₀) ∧
        ∀ᵐ t ∂volume.restrict (Ici t₀), deriv x t + c t * x (τ t) = 0 := by
  constructor
  · intro hx
    refine ⟨hx.locallyAC, ?_⟩
    filter_upwards [hx.ae_hasDerivAt] with t ht
    rw [ht.deriv]
    ring
  · rintro ⟨hx_ac, h_eq⟩
    refine ⟨hx_ac, ?_⟩
    have hdiff : ∀ᵐ t ∂volume.restrict (Ici t₀), DifferentiableAt ℝ x t :=
      hx_ac.ae_differentiableAt.filter_mono
        (ae_mono (Measure.restrict_mono (Ici_subset_Ici.mpr hτ) le_rfl))
    filter_upwards [hdiff, h_eq] with t ht_diff ht_eq
    have hd : deriv x t = -c t * x (τ t) := by
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_left ht_eq
    exact hd ▸ ht_diff.hasDerivAt

/-- The zero function solves every linear delay differential equation. -/
theorem isLinearDelaySolOn_zero (c τ : ℝ → ℝ) (t₀ : ℝ) : IsLinearDelaySolOn c τ t₀ 0 := by
  refine ⟨isLocallyACOnIci_zero _, ae_of_all _ fun t ↦ ?_⟩
  simp

/-- Negation preserves `ODE.IsLinearDelaySolOn`. -/
theorem IsLinearDelaySolOn.neg {c τ : ℝ → ℝ} {t₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsLinearDelaySolOn c τ t₀ x) : IsLinearDelaySolOn c τ t₀ (-x) := by
  refine ⟨hx.locallyAC.neg, ?_⟩
  filter_upwards [hx.ae_hasDerivAt] with t ht
  simpa [mul_neg, neg_mul] using ht.neg

/-- Scalar multiplication preserves `ODE.IsLinearDelaySolOn`. -/
theorem IsLinearDelaySolOn.smul {c τ : ℝ → ℝ} {t₀ : ℝ} {x : ℝ → ℝ} (k : ℝ)
    (hx : IsLinearDelaySolOn c τ t₀ x) : IsLinearDelaySolOn c τ t₀ (k • x) := by
  refine ⟨hx.locallyAC.smul k, ?_⟩
  filter_upwards [hx.ae_hasDerivAt] with t ht
  exact (ht.const_smul k).congr_deriv (by simp [smul_eq_mul]; ring)

/-- Addition preserves `ODE.IsLinearDelaySolOn`. -/
theorem IsLinearDelaySolOn.add {c τ : ℝ → ℝ} {t₀ : ℝ} {x y : ℝ → ℝ}
    (hx : IsLinearDelaySolOn c τ t₀ x) (hy : IsLinearDelaySolOn c τ t₀ y) :
    IsLinearDelaySolOn c τ t₀ (x + y) := by
  refine ⟨hx.locallyAC.add hy.locallyAC, ?_⟩
  filter_upwards [hx.ae_hasDerivAt, hy.ae_hasDerivAt] with t hxt hyt
  simpa [mul_add, neg_add] using hxt.add hyt

/-- Subtraction preserves `ODE.IsLinearDelaySolOn`. -/
theorem IsLinearDelaySolOn.sub {c τ : ℝ → ℝ} {t₀ : ℝ} {x y : ℝ → ℝ}
    (hx : IsLinearDelaySolOn c τ t₀ x) (hy : IsLinearDelaySolOn c τ t₀ y) :
    IsLinearDelaySolOn c τ t₀ (x - y) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

/-- Restricting a linear delay solution to a larger basepoint `t₀' ≥ t₀` when `τ '' Ici t₀` is
bounded below. -/
theorem IsLinearDelaySolOn.mono_t₀ {c τ : ℝ → ℝ} {t₀ t₀' : ℝ} {x : ℝ → ℝ}
    (hx : IsLinearDelaySolOn c τ t₀ x) (hle : t₀ ≤ t₀') (hbdd : BddBelow (τ '' Ici t₀)) :
    IsLinearDelaySolOn c τ t₀' x :=
  ⟨hx.locallyAC.mono (tauMin_mono hle hbdd), hx.ae_hasDerivAt.filter_mono
    (ae_mono (Measure.restrict_mono (Ici_subset_Ici.mpr hle) le_rfl))⟩

private lemma ae_deriv_eq_neg_mul_comp {c τ : ℝ → ℝ} {t₀ u v : ℝ} {x : ℝ → ℝ}
    (hx : IsLinearDelaySolOn c τ t₀ x) (ht₀u : t₀ ≤ u) (ht₀v : t₀ ≤ v) :
    ∀ᵐ t ∂volume.restrict (uIoc u v), deriv x t = -c t * x (τ t) := by
  have hsub : uIoc u v ⊆ Ici t₀ := fun _ ht ↦ (le_min ht₀u ht₀v).trans ht.1.le
  have hle_meas : volume.restrict (uIoc u v) ≤ volume.restrict (Ici t₀) :=
    Measure.restrict_mono hsub le_rfl
  filter_upwards [hx.ae_hasDerivAt.filter_mono (ae_mono hle_meas)] with t ht
  exact ht.deriv

/-- The delayed forcing term `t ↦ c t * x (τ t)` is interval integrable on `u..v` whenever
`u, v ≥ max t₀ (tauMin τ t₀)`. -/
theorem IsLinearDelaySolOn.intervalIntegrable_mul_comp {c τ : ℝ → ℝ} {t₀ u v : ℝ} {x : ℝ → ℝ}
    (hx : IsLinearDelaySolOn c τ t₀ x) (ht₀u : t₀ ≤ u) (ht₀v : t₀ ≤ v)
    (hτu : tauMin τ t₀ ≤ u) (hτv : tauMin τ t₀ ≤ v) :
    IntervalIntegrable (fun t ↦ c t * x (τ t)) volume u v := by
  have hint_neg : IntervalIntegrable (fun t ↦ -deriv x t) volume u v :=
    (hx.locallyAC.intervalIntegrable_deriv hτu hτv).neg
  refine hint_neg.congr_ae ?_
  filter_upwards [ae_deriv_eq_neg_mul_comp hx ht₀u ht₀v] with t ht
  rw [ht]
  ring

/-- Integral formulation of a linear delay differential solution:
`x v - x u = - ∫ t in u..v, c t * x (τ t)` for `u, v ≥ max t₀ (tauMin τ t₀)`. -/
theorem IsLinearDelaySolOn.integral_eq_sub {c τ : ℝ → ℝ} {t₀ u v : ℝ} {x : ℝ → ℝ}
    (hx : IsLinearDelaySolOn c τ t₀ x) (ht₀u : t₀ ≤ u) (ht₀v : t₀ ≤ v)
    (hτu : tauMin τ t₀ ≤ u) (hτv : tauMin τ t₀ ≤ v) :
    x v - x u = - ∫ t in u..v, c t * x (τ t) := by
  rw [← hx.locallyAC.integral_deriv_eq_sub hτu hτv, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  rw [← ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_deriv_eq_neg_mul_comp hx ht₀u ht₀v] with t ht
  rw [ht]
  ring

/-- Integral increment bound `|x v - x u| ≤ ∫ t in u..v, |c t| * |x (τ t)|` for `u ≤ v` with
`t₀ ≤ u` and `tauMin τ t₀ ≤ u`. -/
theorem IsLinearDelaySolOn.abs_sub_le_integral {c τ : ℝ → ℝ} {t₀ u v : ℝ} {x : ℝ → ℝ}
    (hx : IsLinearDelaySolOn c τ t₀ x) (huv : u ≤ v) (ht₀u : t₀ ≤ u)
    (hτu : tauMin τ t₀ ≤ u) :
    |x v - x u| ≤ ∫ t in u..v, |c t| * |x (τ t)| := by
  rw [hx.integral_eq_sub ht₀u (ht₀u.trans huv) hτu (hτu.trans huv), abs_neg]
  simpa only [Real.norm_eq_abs, abs_mul] using
    intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t ↦ c t * x (τ t)) huv

/-- **Tail uniqueness lemma for linear delay differential equations**: if `x` is a solution on
`Ici t₀` with `a, t₀ ≤ t₁`, `tauMin τ t₀ ≤ t₁`, `c` locally integrable on `Ici a`, uniform
bounded-delay bound `t - C ≤ tauMin τ t` for `t ≥ t₁`, and `x = 0` on `[t₁, t₁ + C]`, then
`x = 0` on all of `[t₁, ∞)`. -/
theorem eqOn_zero_of_eqOn_zero_Icc {c τ : ℝ → ℝ} {a t₀ t₁ C : ℝ} {x : ℝ → ℝ}
    (hc : LocallyIntegrableOn c (Ici a) volume) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hat₁ : a ≤ t₁) (ht₀t₁ : t₀ ≤ t₁) (hτ₀ : tauMin τ t₀ ≤ t₁) (hC : 0 < C)
    (hτ : ∀ t ≥ t₁, τ t ≤ t ∧ BddBelow (τ '' Ici t) ∧ t - C ≤ tauMin τ t)
    (hx0 : ∀ t ∈ Icc t₁ (t₁ + C), x t = 0) :
    ∀ t ≥ t₁, x t = 0 := by
  intro T hT₁
  rcases le_or_gt T (t₁ + C) with hle | hlt
  · exact hx0 T ⟨hT₁, hle⟩
  have hx_ac : IsLocallyACOnIci x t₁ := hx.locallyAC.mono hτ₀
  have hx_cont : ContinuousOn x (Ici t₁) := hx_ac.continuousOn
  let S : Set ℝ := {u ∈ Icc (t₁ + C) T | ∀ v ∈ Icc t₁ u, x v = 0}
  have hbase : t₁ + C ∈ S := ⟨⟨le_rfl, hlt.le⟩, hx0⟩
  have hbddS : BddAbove S := ⟨T, fun _ hu ↦ hu.1.2⟩
  let s : ℝ := sSup S
  have hs_ge : t₁ + C ≤ s := le_csSup hbddS hbase
  have hs_le : s ≤ T := csSup_le ⟨t₁ + C, hbase⟩ fun _ hu ↦ hu.1.2
  have hs_zero : ∀ v ∈ Icc t₁ s, x v = 0 := by
    intro v hv
    rcases hv.2.lt_or_eq with hvs | rfl
    · obtain ⟨u, huS, hvu⟩ := (lt_csSup_iff hbddS ⟨t₁ + C, hbase⟩).mp hvs
      exact huS.2 v ⟨hv.1, hvu.le⟩
    · rcases hs_ge.eq_or_lt with hEq | ht₁Cs
      · exact hEq ▸ hx0 (t₁ + C) ⟨by linarith, le_rfl⟩
      · have ht₁s : t₁ < s := by linarith
        have hIco : ∀ w ∈ Ico t₁ s, x w = 0 := fun w hw ↦ by
          obtain ⟨u, huS, hwu⟩ := (lt_csSup_iff hbddS ⟨t₁ + C, hbase⟩).mp hw.2
          exact huS.2 w ⟨hw.1, hwu.le⟩
        have hmem_cl : s ∈ closure (Ico t₁ s) := by
          rw [closure_Ico ht₁s.ne]
          exact ⟨ht₁s.le, le_rfl⟩
        have hne : (𝓝[Ico t₁ s] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
        have hlim₁ : Tendsto x (𝓝[Ico t₁ s] s) (𝓝 (x s)) :=
          (hx_cont s ht₁s.le).mono fun _ hw ↦ hw.1
        have hlim₀ : Tendsto x (𝓝[Ico t₁ s] s) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ (hIco w hw).symm)
        exact tendsto_nhds_unique hlim₁ hlim₀
  by_contra hT_ne
  have hs_lt : s < T := by
    rcases hs_le.eq_or_lt with hs_eq | hs_lt
    · rw [hs_eq] at hs_zero
      exact absurd (hs_zero T ⟨hT₁, le_rfl⟩) hT_ne
    · exact hs_lt
  have hc_abs_int : IntervalIntegrable (fun w ↦ |c w|) volume s T :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs_lt.le).mpr
      (hc.integrableOn_compact_subset (fun _ hw ↦ mem_Ici.mpr (by linarith [hw.1]))
        isCompact_Icc)).abs
  have hF_cont : ContinuousOn (fun u ↦ ∫ w in s..u, |c w|) (Icc s T) := by
    have hAC := hc_abs_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    simpa [uIcc_of_le hs_lt.le] using hAC.continuousOn
  obtain ⟨δ, hδ_pos, hδ_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hF_cont s ⟨le_rfl, hs_lt.le⟩) (1 / 2) (by norm_num)
  let r : ℝ := min T (s + δ / 2)
  have hsr : s < r := lt_min hs_lt (by linarith)
  have hrT : r ≤ T := min_le_left T _
  have hFr : ∫ w in s..r, |c w| ≤ 1 / 2 := by
    have hr_mem : r ∈ Icc s T := ⟨hsr.le, hrT⟩
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_right T (s + δ / 2)]
    have hlt := hδ_bound hr_mem hdist
    dsimp only at hlt
    rw [intervalIntegral.integral_same, Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  have hx_sr : ContinuousOn x (Icc s r) :=
    hx_cont.mono fun _ hw ↦ mem_Ici.mpr (by linarith [hw.1])
  obtain ⟨u₀, hu₀, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hsr.le) hx_sr.abs
  let M : ℝ := |x u₀|
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  have hM_le : M ≤ M / 2 := by
    have hsub_int := hx.abs_sub_le_integral hu₀.1 (by linarith) (by linarith)
    rw [hs_zero s ⟨by linarith, le_rfl⟩, sub_zero] at hsub_int
    have hint_mul : IntervalIntegrable (fun w ↦ |c w| * |x (τ w)|) volume s u₀ := by
      have h1 := (hx.intervalIntegrable_mul_comp (u := s) (v := u₀) (by linarith)
        (by linarith [hu₀.1]) (by linarith) (by linarith [hu₀.1])).abs
      simpa [abs_mul] using h1
    have hint_cM : IntervalIntegrable (fun w ↦ |c w| * M) volume s u₀ :=
      (hc_abs_int.mono_set (by
        rw [uIcc_of_le hu₀.1, uIcc_of_le hs_lt.le]
        exact Icc_subset_Icc_right (hu₀.2.trans hrT))).mul_const M
    have hpt : ∀ w ∈ Ioc s u₀, |c w| * |x (τ w)| ≤ |c w| * M := by
      intro w hw
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hw_ge : t₁ ≤ w := by linarith [hw.1]
      obtain ⟨hτ_le, hbdd_w, hC_le⟩ := hτ w hw_ge
      have hτ_ge_t₁ : t₁ ≤ τ w := by
        have hmin : w - C ≤ tauMin τ w := hC_le
        have hle_τ : tauMin τ w ≤ τ w := tauMin_le_apply hbdd_w le_rfl
        linarith [hw.1]
      have hτ_le_r : τ w ≤ r := hτ_le.trans (hw.2.trans hu₀.2)
      rcases le_or_gt (τ w) s with hτ_s | hs_τ
      · rw [hs_zero (τ w) ⟨hτ_ge_t₁, hτ_s⟩, abs_zero]
        exact hM_nonneg
      · exact hu₀_max ⟨hs_τ.le, hτ_le_r⟩
    have hmono₁ : ∫ w in s..u₀, |c w| * |x (τ w)| ≤ ∫ w in s..u₀, |c w| * M := by
      rw [intervalIntegral.integral_of_le hu₀.1, intervalIntegral.integral_of_le hu₀.1]
      refine setIntegral_mono_on hint_mul.1 hint_cM.1 measurableSet_Ioc hpt
    have hmono₂ : ∫ w in s..u₀, |c w| ≤ ∫ w in s..r, |c w| :=
      intervalIntegral.integral_mono_interval le_rfl hu₀.1 hu₀.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (hc_abs_int.mono_set (by
          rw [uIcc_of_le hsr.le, uIcc_of_le hs_lt.le]; exact Icc_subset_Icc_right hrT))
    calc
      M = |x u₀| := rfl
      _ ≤ ∫ w in s..u₀, |c w| * |x (τ w)| := hsub_int
      _ ≤ ∫ w in s..u₀, |c w| * M := hmono₁
      _ = (∫ w in s..u₀, |c w|) * M := intervalIntegral.integral_mul_const M _
      _ ≤ (∫ w in s..r, |c w|) * M := mul_le_mul_of_nonneg_right hmono₂ hM_nonneg
      _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hFr hM_nonneg
      _ = M / 2 := by ring
  have hM_zero : M = 0 := by linarith
  have hr_mem_S : r ∈ S := by
    refine ⟨⟨by linarith, hrT⟩, fun v hv ↦ ?_⟩
    rcases le_or_gt v s with hvs | hsv
    · exact hs_zero v ⟨hv.1, hvs⟩
    · have hle0 : |x v| ≤ 0 := hM_zero ▸ hu₀_max ⟨hsv.le, hv.2⟩
      exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
  exact hsr.not_ge (le_csSup hbddS hr_mem_S)

/-- Tail uniqueness for linear delay differential equations when `0 ≤ t₁`. -/
theorem eqOn_zero_of_eqOn_zero_Icc_of_nonneg {c τ : ℝ → ℝ} {a t₀ t₁ C : ℝ} {x : ℝ → ℝ}
    (hc : LocallyIntegrableOn c (Ici a) volume) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hat₁ : a ≤ t₁) (ht₀t₁ : t₀ ≤ t₁) (ht₁ : 0 ≤ t₁) (hC : 0 < C)
    (hτ : ∀ t ≥ t₁, τ t ≤ t ∧ BddBelow (τ '' Ici t) ∧ t - C ≤ tauMin τ t)
    (hx0 : ∀ t ∈ Icc t₁ (t₁ + C), x t = 0) :
    ∀ t ≥ t₁, x t = 0 :=
  eqOn_zero_of_eqOn_zero_Icc hc hx hat₁ ht₀t₁
    (tauMin_le_of_le_of_nonneg ht₀t₁ ht₁ (hτ t₁ le_rfl).1) hC hτ hx0

/-- Tail uniqueness for linear delay differential equations when `τ '' Ici t₀` is bounded below.
-/
theorem eqOn_zero_of_eqOn_zero_Icc_of_bddBelow {c τ : ℝ → ℝ} {a t₀ t₁ C : ℝ} {x : ℝ → ℝ}
    (hc : LocallyIntegrableOn c (Ici a) volume) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hat₁ : a ≤ t₁) (ht₀t₁ : t₀ ≤ t₁) (hbdd : BddBelow (τ '' Ici t₀)) (hC : 0 < C)
    (hτ : ∀ t ≥ t₁, τ t ≤ t ∧ BddBelow (τ '' Ici t) ∧ t - C ≤ tauMin τ t)
    (hx0 : ∀ t ∈ Icc t₁ (t₁ + C), x t = 0) :
    ∀ t ≥ t₁, x t = 0 :=
  eqOn_zero_of_eqOn_zero_Icc hc hx hat₁ ht₀t₁
    ((tauMin_le_apply hbdd ht₀t₁).trans (hτ t₁ le_rfl).1) hC hτ hx0

end LinearDelaySol

/-! ### 5. Oscillation and Sign Trichotomy -/

section Oscillation

/-- A function $x \colon \mathbb{R} \to \mathbb{R}$ is **oscillatory** if it has arbitrarily
large zeros: $\forall T \in \mathbb{R},\ \exists t \ge T,\ x(t) = 0$. -/
def IsOscillatory (x : ℝ → ℝ) : Prop := ∀ T : ℝ, ∃ t ≥ T, x t = 0

/-- Definitional unfolding of `ODE.IsOscillatory`. -/
theorem isOscillatory_def (x : ℝ → ℝ) :
    IsOscillatory x = (∀ T : ℝ, ∃ t ≥ T, x t = 0) :=
  rfl

/-- Equivalence characterization of `ODE.IsOscillatory`. -/
@[grind =]
theorem isOscillatory_iff (x : ℝ → ℝ) : IsOscillatory x ↔ ∀ T : ℝ, ∃ t ≥ T, x t = 0 :=
  Iff.rfl

/-- The identically zero function is oscillatory. -/
theorem isOscillatory_zero : IsOscillatory (0 : ℝ → ℝ) :=
  fun T ↦ ⟨T, le_rfl, rfl⟩

/-- Negation preserves `ODE.IsOscillatory`. -/
theorem IsOscillatory.neg {x : ℝ → ℝ} (hx : IsOscillatory x) : IsOscillatory (-x) := fun T ↦ by
  obtain ⟨t, ht, hxt⟩ := hx T
  exact ⟨t, ht, by simp [hxt]⟩

/-- Oscillation is invariant under negation. -/
@[simp]
theorem isOscillatory_neg_iff {x : ℝ → ℝ} : IsOscillatory (-x) ↔ IsOscillatory x :=
  ⟨fun h ↦ by simpa using h.neg, IsOscillatory.neg⟩

/-- Scalar multiplication preserves `ODE.IsOscillatory`. -/
theorem IsOscillatory.smul {x : ℝ → ℝ} (c : ℝ) (hx : IsOscillatory x) :
    IsOscillatory (c • x) := fun T ↦ by
  obtain ⟨t, ht, hxt⟩ := hx T
  exact ⟨t, ht, by simp [hxt]⟩

/-- **Oscillation trichotomy for eventually continuous functions**: if `x` is continuous on
`[b, ∞)`, then `x` is non-oscillatory if and only if it is eventually strictly positive or
eventually strictly negative as `t → +∞`. -/
theorem not_isOscillatory_iff_eventually_pos_or_neg {x : ℝ → ℝ} {b : ℝ}
    (hx : ContinuousOn x (Ici b)) :
    ¬ IsOscillatory x ↔ (∀ᶠ t in atTop, 0 < x t) ∨ (∀ᶠ t in atTop, x t < 0) := by
  constructor
  · intro hnot
    rw [isOscillatory_iff] at hnot
    push Not at hnot
    obtain ⟨T, hT⟩ := hnot
    let T₀ : ℝ := max b T
    have hT₀_ne : ∀ t ≥ T₀, x t ≠ 0 := fun t ht ↦ hT t ((le_max_right b T).trans ht)
    have hcont₀ : ContinuousOn x (Ici T₀) := hx.mono (Ici_subset_Ici.mpr (le_max_left b T))
    rcases lt_trichotomy (x T₀) 0 with hneg | heq | hpos
    · right
      refine eventually_atTop.mpr ⟨T₀, fun t ht ↦ ?_⟩
      by_contra hnot_lt
      have hge0 : 0 < x t := lt_of_le_of_ne (not_lt.mp hnot_lt) (hT₀_ne t ht).symm
      obtain ⟨s, hs, hxs⟩ := intermediate_value_Icc ht
        (hcont₀.mono (Icc_subset_Ici_self)) ⟨hneg.le, hge0.le⟩
      exact hT₀_ne s hs.1 hxs
    · exact absurd heq (hT₀_ne T₀ le_rfl)
    · left
      refine eventually_atTop.mpr ⟨T₀, fun t ht ↦ ?_⟩
      by_contra hnot_gt
      have hlt0 : x t < 0 := lt_of_le_of_ne (not_lt.mp hnot_gt) (hT₀_ne t ht)
      obtain ⟨s, hs, hxs⟩ := intermediate_value_Icc' ht
        (hcont₀.mono (Icc_subset_Ici_self)) ⟨hlt0.le, hpos.le⟩
      exact hT₀_ne s hs.1 hxs
  · rintro (hpos | hneg) hosc
    · obtain ⟨T, hT⟩ := eventually_atTop.mp hpos
      obtain ⟨t, ht, hxt⟩ := hosc T
      exact (hT t ht).ne' hxt
    · obtain ⟨T, hT⟩ := eventually_atTop.mp hneg
      obtain ⟨t, ht, hxt⟩ := hosc T
      exact (hT t ht).ne hxt

/-- Every function continuous on `[b, ∞)` is either oscillatory, eventually strictly positive, or
eventually strictly negative. -/
theorem isOscillatory_or_eventually_pos_or_neg {x : ℝ → ℝ} {b : ℝ} (hx : ContinuousOn x (Ici b)) :
    IsOscillatory x ∨ (∀ᶠ t in atTop, 0 < x t) ∨ (∀ᶠ t in atTop, x t < 0) := by
  by_cases h : IsOscillatory x
  · exact Or.inl h
  · exact Or.inr ((not_isOscillatory_iff_eventually_pos_or_neg hx).mp h)

end Oscillation

/-! ### 6. Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section Witnesses

/-- Positive witness: constant-lag delay `t ↦ t - r` (`0 ≤ r`) is admissible on `Ici a`. -/
theorem isAdmissibleDelay_sub_const {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    IsAdmissibleDelay (fun t ↦ t - r) a :=
  isAdmissibleDelay_of_measurable (measurable_id.sub_const r) (fun _ _ ↦ sub_le_self _ hr)
    (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + r, fun _ ht ↦ by linarith⟩)

/-- Negative witness: advancing argument `t ↦ t + 1` is not an admissible delay on any `Ici a`. -/
theorem not_isAdmissibleDelay_add_one (a : ℝ) : ¬ IsAdmissibleDelay (fun t ↦ t + 1) a := by
  intro h
  have hle := h.le_self le_rfl
  linarith

/-- Positive witness: `(t₁, ρ) = (1, 2)` is a delay threshold above `0` for `τ = id`. -/
theorem hasDelayThreshold_id : HasDelayThreshold id 0 1 2 := by
  rw [hasDelayThreshold_zero_iff]
  refine ⟨by norm_num, by simp, ⟨2, by simp⟩, ?_⟩
  have hset : {t : ℝ | 0 < t ∧ 1 < tauMin id t} = Ioi 1 := by
    ext t
    simp only [mem_ofPred_eq, tauMin_id, mem_Ioi]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩
  rw [hset, csInf_Ioi]
  norm_num

/-- Negative witness: the constant function `1 / 2` has empty threshold set above `0` for `t₁ = 1`,
so `HasDelayThreshold (fun _ ↦ 1 / 2) 0 1 1` fails despite `sInf ∅ = 0 < 1`. -/
theorem not_hasDelayThreshold_const_half :
    ¬ HasDelayThreshold (fun _ ↦ (1 / 2 : ℝ)) 0 1 1 := by
  rw [hasDelayThreshold_zero_iff]
  intro ⟨_, _, ⟨t, _, ht⟩, _⟩
  have hmin : tauMin (fun _ ↦ (1 / 2 : ℝ)) t = 1 / 2 := by
    refine le_antisymm ?_ (le_tauMin fun _ _ ↦ le_rfl)
    exact tauMin_le_apply ⟨1 / 2, fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ le_rfl⟩ le_rfl
  linarith

/-- Negative witness: the indicator of `Ici (b + 1)` is not locally AC on `Ici b`. -/
theorem not_isLocallyACOnIci_indicator (b : ℝ) :
    ¬ IsLocallyACOnIci ((Ici (b + 1)).indicator (fun _ ↦ (1 : ℝ))) b := by
  intro h
  let g : ℝ → ℝ := (Ici (b + 1)).indicator (fun _ ↦ (1 : ℝ))
  have hcont : ContinuousOn g (Ici b) := h.continuousOn
  have hcl : b + 1 ∈ closure (Ioo b (b + 1)) := by
    rw [closure_Ioo (by linarith : b ≠ b + 1)]
    exact ⟨by linarith, le_rfl⟩
  have hne : (𝓝[Ioo b (b + 1)] (b + 1)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hlim₁ : Tendsto g (𝓝[Ioo b (b + 1)] (b + 1)) (𝓝 (g (b + 1))) :=
    (hcont (b + 1) (by linarith : b ≤ b + 1)).mono fun _ ht ↦ ht.1.le
  have hlim₀ : Tendsto g (𝓝[Ioo b (b + 1)] (b + 1)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦
      (indicator_of_notMem (not_le.mpr ht.2) _).symm)
  have hEq : g (b + 1) = 0 := tendsto_nhds_unique hlim₁ hlim₀
  have hg1 : g (b + 1) = 1 := indicator_of_mem (mem_Ici.mpr le_rfl) _
  linarith

/-- Positive witness: `x t = exp (-t)` solves `x'(t) + x(t) = 0` on every `Ici t₀`. -/
theorem isLinearDelaySolOn_exp_neg (t₀ : ℝ) :
    IsLinearDelaySolOn 1 id t₀ (fun t ↦ Real.exp (-t)) := by
  refine ⟨isLocallyACOnIci_of_contDiffOn
    (Real.contDiff_exp.comp contDiff_neg).contDiffOn, ae_of_all _ fun t ↦ ?_⟩
  have hd : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  simpa [mul_comm] using hd

/-- Positive witness: `x t = sin t` solves `x'(t) + x(t - π / 2) = 0` on every `Ici t₀`. -/
theorem isLinearDelaySolOn_sin_half_pi (t₀ : ℝ) :
    IsLinearDelaySolOn 1 (fun t ↦ t - Real.pi / 2) t₀ Real.sin := by
  refine ⟨isLocallyACOnIci_of_contDiffOn Real.contDiff_sin.contDiffOn, ae_of_all _ fun t ↦ ?_⟩
  have heq : -(1 : ℝ → ℝ) t * Real.sin (t - Real.pi / 2) = Real.cos t := by
    simp [Real.sin_sub_pi_div_two]
  rw [heq]
  exact Real.hasDerivAt_sin t

/-- Negative witness: the constant function `1` fails `x'(t) + x(τ(t)) = 0` for any `τ` and `t₀`.
-/
theorem not_isLinearDelaySolOn_one (τ : ℝ → ℝ) (t₀ : ℝ) :
    ¬ IsLinearDelaySolOn 1 τ t₀ 1 := by
  intro h
  have hvol : volume (Ici t₀) ≠ 0 := by simp [Real.volume_Ici]
  have hne : (ae (volume.restrict (Ici t₀))).NeBot := ae_neBot.mpr (by simp)
  obtain ⟨t, ht⟩ := h.ae_hasDerivAt.exists
  have h0 : HasDerivAt (1 : ℝ → ℝ) 0 t := hasDerivAt_const t (1 : ℝ)
  have hEq : (0 : ℝ) = -(1 : ℝ → ℝ) t * (1 : ℝ → ℝ) (τ t) := h0.unique ht
  norm_num at hEq

/-- Positive witness: `Real.sin` is oscillatory. -/
theorem isOscillatory_sin : IsOscillatory Real.sin := fun T ↦ by
  obtain ⟨n, hn⟩ := exists_nat_gt (T / Real.pi)
  refine ⟨n * Real.pi, ?_, Real.sin_nat_mul_pi n⟩
  exact (div_lt_iff₀ Real.pi_pos).mp hn |>.le

/-- Negative witness: the constant function `1` is not oscillatory. -/
theorem not_isOscillatory_one : ¬ IsOscillatory (1 : ℝ → ℝ) := by
  intro h
  obtain ⟨t, _, ht⟩ := h 0
  norm_num at ht

end Witnesses

end ODE
