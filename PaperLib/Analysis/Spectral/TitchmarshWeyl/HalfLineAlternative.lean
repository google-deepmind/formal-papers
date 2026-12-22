/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Spectral.TitchmarshWeyl.HalfLineSchrodinger
public import PaperLib.Analysis.Spectral.TitchmarshWeyl.WeylDisks

import PaperLib.Analysis.Spectral.TitchmarshWeyl.LimitPointCriteria
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Weyl's Alternative and Half-Line ODE Propagator on $(0, \infty)$

Defines the singular-endpoint limit-point predicates `IsLimitPointZero` (at $0^+$) and
`IsLimitPointInfty` (at $+\infty$) on $(0, \infty)$, constructs the truncated-potential half-line
propagator `(halfLineSol, halfLineSolDeriv)` solving $-u'' + V u = \lambda u$ across all of
$(0, \infty)$ for locally integrable $V \in L^1_{\mathrm{loc}}((0, \infty))$, and establishes
Weyl's limit-point / limit-circle alternative at both $0^+$ and $+\infty$.

## Main declarations

* `TitchmarshWeyl.IsLimitPointZero`, `TitchmarshWeyl.isLimitPointZero_def`,
  `TitchmarshWeyl.IsLimitPointInfty`, `TitchmarshWeyl.isLimitPointInfty_def`: endpoint limit-point
  predicates at $0^+$ and $+\infty$.
* `TitchmarshWeyl.halfLineCut`, `TitchmarshWeyl.halfLineCut_def`,
  `TitchmarshWeyl.halfLineCut_of_le`, `TitchmarshWeyl.locallyIntegrable_halfLineCut`: full-line
  cutoff extension $V \cdot \mathbf{1}_{[a, \infty)}$ of a potential locally integrable on
  $(0, \infty)$.
* `TitchmarshWeyl.halfLineSol`, `TitchmarshWeyl.halfLineSolDeriv`,
  `TitchmarshWeyl.isSchrodingerSolOn_halfLineSol`,
  `TitchmarshWeyl.eq_halfLineSol_of_isSchrodingerSolOn`,
  `TitchmarshWeyl.isSchrodingerSolOn_congr_pot`: canonical initial-value propagator on
  $(0, \infty)$ with prescribed Cauchy data at $x_0 > 0$.
* `TitchmarshWeyl.isLimitPointInfty_iff_isLimitPointPos_cutoff`,
  `TitchmarshWeyl.isLimitPointInfty_iff_isLimitPointPos_halfLineCut`,
  `TitchmarshWeyl.isLimitPointInfty_iff_not_both_memLp_Ioi`,
  `TitchmarshWeyl.isLimitPointZero_iff_not_both_memLp_Ioo`: cutoff equivalence and Weyl's
  alternative at $+\infty$ and $0^+$.

## References

* Eugenio Pozzoli, *Quantum confinement in $\alpha$-Grushin planes*, arXiv:2101.04412 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace LinearPMap Topology

namespace TitchmarshWeyl

/-! ### 1. Limit-Point Predicates and Half-Line ODE Propagator -/

section EndpointPredicates

/-- Limit-point condition at the singular endpoint `0⁺` on `(0, ∞)`: there exists `x₁ ∈ (0, 1)`
such that for every `x₀ ∈ (0, x₁)` and every `lam` with `0 < lam.im`, any two Carathéodory
solutions `u₁, u₂` on `(0, x₀]` belonging to `L²((0, x₀])` with `u₁ x₀ = u₂ x₀ = 1` coincide on
`(0, x₀]`. -/
def IsLimitPointZero (V : ℝ → ℝ) : Prop :=
  ∃ x₁ ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ Ioo 0 x₁, ∀ {lam : ℂ}, 0 < lam.im →
    ∀ {u₁ u₂ u₁' u₂' : ℝ → ℂ},
      IsSchrodingerSolOn V lam u₁ u₁' (Ioc 0 x₀) →
      IsSchrodingerSolOn V lam u₂ u₂' (Ioc 0 x₀) →
      u₁ x₀ = 1 → u₂ x₀ = 1 →
      MemLp u₁ 2 (volume.restrict (Ioc 0 x₀)) →
      MemLp u₂ 2 (volume.restrict (Ioc 0 x₀)) →
      EqOn u₁ u₂ (Ioc 0 x₀)

/-- Definitional unfolding of `TitchmarshWeyl.IsLimitPointZero`. -/
theorem isLimitPointZero_def (V : ℝ → ℝ) :
    IsLimitPointZero V =
      (∃ x₁ ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ Ioo 0 x₁, ∀ {lam : ℂ}, 0 < lam.im →
        ∀ {u₁ u₂ u₁' u₂' : ℝ → ℂ},
          IsSchrodingerSolOn V lam u₁ u₁' (Ioc 0 x₀) →
          IsSchrodingerSolOn V lam u₂ u₂' (Ioc 0 x₀) →
          u₁ x₀ = 1 → u₂ x₀ = 1 →
          MemLp u₁ 2 (volume.restrict (Ioc 0 x₀)) →
          MemLp u₂ 2 (volume.restrict (Ioc 0 x₀)) →
          EqOn u₁ u₂ (Ioc 0 x₀)) := by rfl

/-- Limit-point condition at `+∞` on `(0, ∞)`: there exists `x₁ > 0` such that for every `x₀ ≥ x₁`
and every `lam` with `0 < lam.im`, any two Carathéodory solutions `u₁, u₂` on `[x₀, ∞)` belonging
to `L²([x₀, ∞))` with `u₁ x₀ = u₂ x₀ = 1` coincide on `[x₀, ∞)`. -/
def IsLimitPointInfty (V : ℝ → ℝ) : Prop :=
  ∃ x₁ > (0 : ℝ), ∀ x₀ ≥ x₁, ∀ {lam : ℂ}, 0 < lam.im →
    ∀ {u₁ u₂ u₁' u₂' : ℝ → ℂ},
      IsSchrodingerSolOn V lam u₁ u₁' (Ici x₀) →
      IsSchrodingerSolOn V lam u₂ u₂' (Ici x₀) →
      u₁ x₀ = 1 → u₂ x₀ = 1 →
      MemLp u₁ 2 (volume.restrict (Ici x₀)) →
      MemLp u₂ 2 (volume.restrict (Ici x₀)) →
      EqOn u₁ u₂ (Ici x₀)

/-- Definitional unfolding of `TitchmarshWeyl.IsLimitPointInfty`. -/
theorem isLimitPointInfty_def (V : ℝ → ℝ) :
    IsLimitPointInfty V =
      (∃ x₁ > (0 : ℝ), ∀ x₀ ≥ x₁, ∀ {lam : ℂ}, 0 < lam.im →
        ∀ {u₁ u₂ u₁' u₂' : ℝ → ℂ},
          IsSchrodingerSolOn V lam u₁ u₁' (Ici x₀) →
          IsSchrodingerSolOn V lam u₂ u₂' (Ici x₀) →
          u₁ x₀ = 1 → u₂ x₀ = 1 →
          MemLp u₁ 2 (volume.restrict (Ici x₀)) →
          MemLp u₂ 2 (volume.restrict (Ici x₀)) →
          EqOn u₁ u₂ (Ici x₀)) := by rfl

/-- Congruence of `IsSchrodingerSolOn` under agreement of potentials on an order-connected set. -/
theorem isSchrodingerSolOn_congr_pot {V₁ V₂ : ℝ → ℝ} {lam : ℂ} {u u' : ℝ → ℂ} {S : Set ℝ}
    (hS : S.OrdConnected) (hV : EqOn V₁ V₂ S) (hu : IsSchrodingerSolOn V₁ lam u u' S) :
    IsSchrodingerSolOn V₂ lam u u' S := by
  rw [isSchrodingerSolOn_iff] at hu ⊢
  refine ⟨hu.1, hu.2.1, fun a ha b hb hab ↦ ?_⟩
  obtain ⟨hi, heq⟩ := hu.2.2 a ha b hb hab
  have hcongr : EqOn (fun t : ℝ ↦ ((V₁ t : ℂ) - lam) * u t)
      (fun t : ℝ ↦ ((V₂ t : ℂ) - lam) * u t) (uIcc a b) := fun t ht ↦ by
    dsimp only; rw [hV ((uIcc_of_le hab ▸ hS.out ha hb) ht)]
  refine ⟨hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
    (ae_of_all _ fun t ht ↦ hcongr (uIoc_subset_uIcc ht))), ?_⟩
  rw [heq]; exact intervalIntegral.integral_congr hcongr

/-- Truncation of a half-line potential `V` to `[a, ∞)`, extended by zero on `(-∞, a)`. -/
def halfLineCut (V : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if a ≤ x then V x else 0

/-- Definitional unfolding of `TitchmarshWeyl.halfLineCut`. -/
theorem halfLineCut_def (V : ℝ → ℝ) (a x : ℝ) :
    halfLineCut V a x = if a ≤ x then V x else 0 := by rfl

/-- On `[a, ∞)`, `halfLineCut V a` agrees pointwise with `V`. -/
@[simp]
theorem halfLineCut_of_le (V : ℝ → ℝ) {a x : ℝ} (hx : a ≤ x) :
    halfLineCut V a x = V x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- If `V` is locally integrable on `(0, ∞)` and `a > 0`, then `halfLineCut V a` is locally
integrable on all of `ℝ`. -/
theorem locallyIntegrable_halfLineCut {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {a : ℝ} (ha : 0 < a) :
    LocallyIntegrable (halfLineCut V a) volume := fun x ↦ by
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  have hint : IntegrableOn V (Icc (x - 1) (x + 1) ∩ Ici a) volume :=
    hV.integrableOn_compact_subset (fun _ ht ↦ lt_of_lt_of_le ha ht.2)
      (isCompact_Icc.inter_right isClosed_Ici)
  have hind : IntegrableOn ((Ici a).indicator V) (Icc (x - 1) (x + 1)) volume := by
    rwa [IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ici, inter_comm]
  refine hind.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
  by_cases ht : a ≤ t <;> simp [halfLineCut, ht]

private lemma half_min_mem {x x₀ : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) :
    min x x₀ / 2 ∈ Ioc 0 x₀ ∧ min x x₀ / 2 < x :=
  ⟨⟨half_pos (lt_min hx hx₀), (half_le_self (lt_min hx hx₀).le).trans (min_le_right x x₀)⟩,
    (half_lt_self (lt_min hx hx₀)).trans_le (min_le_left x x₀)⟩

private lemma theta_phi_halfLineCut_eq {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {a₁ a₂ x₀ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hx₀₁ : a₁ ≤ x₀) (hx₀₂ : a₂ ≤ x₀) (lam : ℂ) :
    EqOn (thetaSol (halfLineCut V a₁) x₀ lam) (thetaSol (halfLineCut V a₂) x₀ lam)
        (Ici (max a₁ a₂)) ∧
      EqOn (thetaDeriv (halfLineCut V a₁) x₀ lam) (thetaDeriv (halfLineCut V a₂) x₀ lam)
        (Ici (max a₁ a₂)) ∧
      EqOn (phiSol (halfLineCut V a₁) x₀ lam) (phiSol (halfLineCut V a₂) x₀ lam)
        (Ici (max a₁ a₂)) ∧
      EqOn (phiDeriv (halfLineCut V a₁) x₀ lam) (phiDeriv (halfLineCut V a₂) x₀ lam)
        (Ici (max a₁ a₂)) := by
  let c := max a₁ a₂
  have hc_loc := locallyIntegrable_halfLineCut hV (lt_of_lt_of_le ha₁ (le_max_left a₁ a₂))
  have hx₀c : x₀ ∈ Ici c := max_le hx₀₁ hx₀₂
  have haux : ∀ {a : ℝ}, 0 < a → a ≤ c →
      EqOn (thetaSol (halfLineCut V a) x₀ lam) (thetaSol (halfLineCut V c) x₀ lam) (Ici c) ∧
      EqOn (thetaDeriv (halfLineCut V a) x₀ lam) (thetaDeriv (halfLineCut V c) x₀ lam) (Ici c) ∧
      EqOn (phiSol (halfLineCut V a) x₀ lam) (phiSol (halfLineCut V c) x₀ lam) (Ici c) ∧
      EqOn (phiDeriv (halfLineCut V a) x₀ lam) (phiDeriv (halfLineCut V c) x₀ lam) (Ici c) :=
    fun {a} ha hac ↦ by
      have ha_loc := locallyIntegrable_halfLineCut hV ha
      have hVc : EqOn (halfLineCut V a) (halfLineCut V c) (Ici c) := fun y hy ↦ by
        simp [halfLineCut, hac.trans hy, show c ≤ y from hy]
      have hθ := eqOn_of_isSchrodingerSolOn hc_loc ordConnected_Ici
        (isSchrodingerSolOn_congr_pot ordConnected_Ici hVc
          ((isSchrodingerSolOn_thetaSol ha_loc x₀ lam).mono (subset_univ _)))
        ((isSchrodingerSolOn_thetaSol hc_loc x₀ lam).mono (subset_univ _)) hx₀c
        (by simp [thetaSol_self]) (by simp [thetaDeriv_self])
      have hφ := eqOn_of_isSchrodingerSolOn hc_loc ordConnected_Ici
        (isSchrodingerSolOn_congr_pot ordConnected_Ici hVc
          ((isSchrodingerSolOn_phiSol ha_loc x₀ lam).mono (subset_univ _)))
        ((isSchrodingerSolOn_phiSol hc_loc x₀ lam).mono (subset_univ _)) hx₀c
        (by simp [phiSol_self]) (by simp [phiDeriv_self])
      exact ⟨hθ.1, hθ.2, hφ.1, hφ.2⟩
  obtain ⟨hθ1, hθ1', hφ1, hφ1'⟩ := haux ha₁ (le_max_left a₁ a₂)
  obtain ⟨hθ2, hθ2', hφ2, hφ2'⟩ := haux ha₂ (le_max_right a₁ a₂)
  exact ⟨hθ1.trans hθ2.symm, hθ1'.trans hθ2'.symm, hφ1.trans hφ2.symm, hφ1'.trans hφ2'.symm⟩

/-- Canonical solution of `-u'' + V u = lam * u` on `(0, ∞)` with initial data `u x₀ = α` and
`u' x₀ = β`, glued across cutoffs `halfLineCut V a`. -/
def halfLineSol (V : ℝ → ℝ) (x₀ : ℝ) (lam α β : ℂ) (x : ℝ) : ℂ :=
  α * thetaSol (halfLineCut V (min x x₀ / 2)) x₀ lam x +
    β * phiSol (halfLineCut V (min x x₀ / 2)) x₀ lam x

/-- Definitional unfolding of `TitchmarshWeyl.halfLineSol`. -/
theorem halfLineSol_def (V : ℝ → ℝ) (x₀ : ℝ) (lam α β : ℂ) (x : ℝ) :
    halfLineSol V x₀ lam α β x =
      α * thetaSol (halfLineCut V (min x x₀ / 2)) x₀ lam x +
        β * phiSol (halfLineCut V (min x x₀ / 2)) x₀ lam x := by rfl

/-- Canonical quasi-derivative companion to `halfLineSol V x₀ lam α β` on `(0, ∞)`. -/
def halfLineSolDeriv (V : ℝ → ℝ) (x₀ : ℝ) (lam α β : ℂ) (x : ℝ) : ℂ :=
  α * thetaDeriv (halfLineCut V (min x x₀ / 2)) x₀ lam x +
    β * phiDeriv (halfLineCut V (min x x₀ / 2)) x₀ lam x

/-- Definitional unfolding of `TitchmarshWeyl.halfLineSolDeriv`. -/
theorem halfLineSolDeriv_def (V : ℝ → ℝ) (x₀ : ℝ) (lam α β : ℂ) (x : ℝ) :
    halfLineSolDeriv V x₀ lam α β x =
      α * thetaDeriv (halfLineCut V (min x x₀ / 2)) x₀ lam x +
        β * phiDeriv (halfLineCut V (min x x₀ / 2)) x₀ lam x := by rfl

/-- On `[a, ∞)` with `0 < a ≤ x₀`, `halfLineSol` and `halfLineSolDeriv` coincide with the linear
combination `α * thetaSol + β * phiSol` for the fixed cutoff potential `halfLineCut V a`. -/
theorem halfLineSol_eqOn_Ici {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {a x₀ : ℝ}
    (ha : 0 < a) (hax₀ : a ≤ x₀) (lam α β : ℂ) :
    EqOn (halfLineSol V x₀ lam α β)
        (fun x ↦ α * thetaSol (halfLineCut V a) x₀ lam x +
          β * phiSol (halfLineCut V a) x₀ lam x) (Ici a) ∧
      EqOn (halfLineSolDeriv V x₀ lam α β)
        (fun x ↦ α * thetaDeriv (halfLineCut V a) x₀ lam x +
          β * phiDeriv (halfLineCut V a) x₀ lam x) (Ici a) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
  · obtain ⟨⟨hm_pos, hm_le⟩, hm_lt⟩ :=
      half_min_mem (lt_of_lt_of_le ha hx) (lt_of_lt_of_le ha hax₀)
    have hx_mem : x ∈ Ici (max (min x x₀ / 2) a) := max_le hm_lt.le hx
    have heq := theta_phi_halfLineCut_eq hV hm_pos ha hm_le hax₀ lam
    simp only [halfLineSol, halfLineSolDeriv, heq.1 hx_mem, heq.2.1 hx_mem,
      heq.2.2.1 hx_mem, heq.2.2.2 hx_mem]

/-- Value of `halfLineSol` at the basepoint `x₀`. -/
@[simp]
theorem halfLineSol_self (V : ℝ → ℝ) (x₀ : ℝ) (lam α β : ℂ) :
    halfLineSol V x₀ lam α β x₀ = α := by simp [halfLineSol, thetaSol_self, phiSol_self]

/-- Derivative value of `halfLineSolDeriv` at the basepoint `x₀`. -/
@[simp]
theorem halfLineSolDeriv_self (V : ℝ → ℝ) (x₀ : ℝ) (lam α β : ℂ) :
    halfLineSolDeriv V x₀ lam α β x₀ = β := by
  simp [halfLineSolDeriv, thetaDeriv_self, phiDeriv_self]

/-- Superposition formula for `halfLineSol` in terms of the fundamental basis at `x₀`. -/
theorem halfLineSol_linear_comb {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (lam α β : ℂ) {t : ℝ} (ht : 0 < t) :
    halfLineSol V x₀ lam α β t =
      α * halfLineSol V x₀ lam 1 0 t + β * halfLineSol V x₀ lam 0 1 t := by
  obtain ⟨⟨ha0, hax₀⟩, hat⟩ := half_min_mem ht hx₀
  rw [(halfLineSol_eqOn_Ici hV ha0 hax₀ lam α β).1 hat.le,
    (halfLineSol_eqOn_Ici hV ha0 hax₀ lam 1 0).1 hat.le,
    (halfLineSol_eqOn_Ici hV ha0 hax₀ lam 0 1).1 hat.le]
  dsimp only; ring

/-- `(halfLineSol, halfLineSolDeriv)` is a Carathéodory solution of `-u'' + V u = lam * u` on
the entire open positive half-line `(0, ∞)`. -/
theorem isSchrodingerSolOn_halfLineSol {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (lam α β : ℂ) :
    IsSchrodingerSolOn V lam (halfLineSol V x₀ lam α β)
      (halfLineSolDeriv V x₀ lam α β) (Ioi (0 : ℝ)) := by
  rw [isSchrodingerSolOn_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · obtain ⟨⟨ha₀_pos, ha₀_le⟩, ha₀_lt⟩ := half_min_mem hx hx₀
    have ha₀_loc := locallyIntegrable_halfLineCut hV ha₀_pos
    have hcont : Continuous (fun t ↦ α * thetaDeriv (halfLineCut V (min x x₀ / 2)) x₀ lam t +
        β * phiDeriv (halfLineCut V (min x x₀ / 2)) x₀ lam t) :=
      (continuous_const.mul (isSchrodingerSolOn_thetaSol ha₀_loc x₀ lam).continuous_deriv).add
        (continuous_const.mul (isSchrodingerSolOn_phiSol ha₀_loc x₀ lam).continuous_deriv)
    have heq := (halfLineSol_eqOn_Ici hV ha₀_pos ha₀_le lam α β).2
    exact (hcont.continuousAt.congr (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ha₀_lt)
      fun t ht ↦ (heq (le_of_lt ht)).symm)).continuousWithinAt
  · obtain ⟨⟨ha₀_pos, ha₀_le⟩, ha₀_lt⟩ := half_min_mem hx hx₀
    have ha₀_loc := locallyIntegrable_halfLineCut hV ha₀_pos
    have hderiv := ((hasDerivAt_thetaSol ha₀_loc x₀ lam x).const_mul α).add
      ((hasDerivAt_phiSol ha₀_loc x₀ lam x).const_mul β)
    have heq := halfLineSol_eqOn_Ici hV ha₀_pos ha₀_le lam α β
    rw [heq.2 ha₀_lt.le]
    exact (hderiv.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ha₀_lt)
      fun t ht ↦ heq.1 (le_of_lt ht))).hasDerivWithinAt
  · obtain ⟨⟨ha₀_pos, ha₀_le⟩, ha₀_lt⟩ := half_min_mem ha hx₀
    have ha_loc := locallyIntegrable_halfLineCut hV ha₀_pos
    have ha_mem : a ∈ Ici (min a x₀ / 2) := ha₀_lt.le
    have hb_mem : b ∈ Ici (min a x₀ / 2) := le_trans ha_mem hab
    have heq := halfLineSol_eqOn_Ici hV ha₀_pos ha₀_le lam α β
    have hsol := isSchrodingerSolOn_congr_pot (V₁ := halfLineCut V (min a x₀ / 2)) (V₂ := V)
      (S := Ici (min a x₀ / 2)) ordConnected_Ici
      (fun t ht ↦ by simp [halfLineCut, show min a x₀ / 2 ≤ t from ht])
      ((((isSchrodingerSolOn_thetaSol ha_loc x₀ lam).const_mul α).add
        ((isSchrodingerSolOn_phiSol ha_loc x₀ lam).const_mul β)).mono (subset_univ _))
    have hcongr : EqOn (fun t : ℝ ↦ ((V t : ℂ) - lam) *
          (α * thetaSol (halfLineCut V (min a x₀ / 2)) x₀ lam t +
            β * phiSol (halfLineCut V (min a x₀ / 2)) x₀ lam t))
        (fun t : ℝ ↦ ((V t : ℂ) - lam) * halfLineSol V x₀ lam α β t) (uIcc a b) :=
      fun t ht ↦ by dsimp only; rw [heq.1 ((ordConnected_Ici.uIcc_subset ha_mem hb_mem) ht)]
    refine ⟨(hsol.intervalIntegrable_of_le ha_mem hb_mem hab).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr
        (ae_of_all _ fun t ht ↦ hcongr (uIoc_subset_uIcc ht))), ?_⟩
    rw [heq.2 ha_mem, heq.2 hb_mem, hsol.deriv_sub_eq_integral_of_le ha_mem hb_mem hab]
    exact intervalIntegral.integral_congr hcongr

/-- Uniqueness representation of any Carathéodory solution on an order-connected subset
`S ⊆ (0, ∞)` in terms of `halfLineSol` and `halfLineSolDeriv`. -/
theorem eq_halfLineSol_of_isSchrodingerSolOn {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {lam : ℂ} {u u' : ℝ → ℂ} {S : Set ℝ}
    (hS : S.OrdConnected) (hS_pos : S ⊆ Ioi (0 : ℝ)) (hu : IsSchrodingerSolOn V lam u u' S)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ S) (hx : x ∈ S) :
    u x = halfLineSol V x₀ lam (u x₀) (u' x₀) x ∧
      u' x = halfLineSolDeriv V x₀ lam (u x₀) (u' x₀) x := by
  let a := min x x₀ / 2
  have hmin := lt_min (hS_pos hx) (hS_pos hx₀)
  have ha_pos : 0 < a := half_pos hmin
  have hax₀ : a ≤ x₀ := (half_le_self hmin.le).trans (min_le_right _ _)
  have hax : a ≤ x := (half_le_self hmin.le).trans (min_le_left _ _)
  have hu_cut : IsSchrodingerSolOn (halfLineCut V a) lam u u' (uIcc x₀ x) :=
    isSchrodingerSolOn_congr_pot ordConnected_uIcc
      (fun t ht ↦ by
        simp [halfLineCut, show a ≤ t from (ordConnected_Ici.uIcc_subset hax₀ hax) ht])
      (hu.mono (hS.uIcc_subset hx₀ hx))
  have hcomb := eq_linear_comb_theta_phi (locallyIntegrable_halfLineCut hV ha_pos)
    hu_cut (x₀ := x₀) (x := x) Subset.rfl
  have heq := halfLineSol_eqOn_Ici hV ha_pos hax₀ lam (u x₀) (u' x₀)
  exact ⟨hcomb.1.trans (heq.1 hax).symm, hcomb.2.trans (heq.2 hax).symm⟩

/-- Equivalence between `IsLimitPointInfty V` on `(0, ∞)` and `IsLimitPointPos` of the
extended potential `if 1 ≤ x then V x else 0` on `ℝ`. -/
theorem isLimitPointInfty_iff_isLimitPointPos_cutoff (V : ℝ → ℝ) :
    IsLimitPointInfty V ↔ IsLimitPointPos (fun x ↦ if 1 ≤ x then V x else 0) := by
  let W : ℝ → ℝ := fun x ↦ if 1 ≤ x then V x else 0
  have hcongr : ∀ {x₀ : ℝ}, 1 ≤ x₀ → ∀ {lam : ℂ} {u u' : ℝ → ℂ},
      IsSchrodingerSolOn V lam u u' (Ici x₀) ↔ IsSchrodingerSolOn W lam u u' (Ici x₀) :=
    fun hx₀ _ _ _ ↦
      ⟨isSchrodingerSolOn_congr_pot ordConnected_Ici fun t ht ↦ by
        simp [W, show 1 ≤ t from hx₀.trans ht],
      isSchrodingerSolOn_congr_pot ordConnected_Ici fun t ht ↦ by
        simp [W, show 1 ≤ t from hx₀.trans ht]⟩
  rw [isLimitPointInfty_def, isLimitPointPos_def]
  exact ⟨fun ⟨x₁, _, hx₁⟩ ↦ ⟨max x₁ 1, fun x₀ hx₀ {lam} hlam {u₁ u₂ u₁' u₂'} hu₁ hu₂ h1 h2 l1 l2 ↦
      hx₁ x₀ ((le_max_left x₁ 1).trans hx₀) hlam ((hcongr ((le_max_right x₁ 1).trans hx₀)).mpr hu₁)
        ((hcongr ((le_max_right x₁ 1).trans hx₀)).mpr hu₂) h1 h2 l1 l2⟩,
    fun ⟨x₁, hx₁⟩ ↦ ⟨max x₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right x₁ 1),
      fun x₀ hx₀ {lam} hlam {u₁ u₂ u₁' u₂'} hu₁ hu₂ h1 h2 l1 l2 ↦
        hx₁ x₀ ((le_max_left x₁ 1).trans hx₀) hlam ((hcongr ((le_max_right x₁ 1).trans hx₀)).mp hu₁)
          ((hcongr ((le_max_right x₁ 1).trans hx₀)).mp hu₂) h1 h2 l1 l2⟩⟩

/-- Equivalence between `IsLimitPointInfty V` and `IsLimitPointPos (halfLineCut V 1)`. -/
theorem isLimitPointInfty_iff_isLimitPointPos_halfLineCut (V : ℝ → ℝ) :
    IsLimitPointInfty V ↔ IsLimitPointPos (halfLineCut V 1) :=
  isLimitPointInfty_iff_isLimitPointPos_cutoff V

end EndpointPredicates

/-! ### 2. Half-Line $L^2$ Helpers and Weyl's Alternative at Both Endpoints -/

section WeylAlternative

/-- Uniform boundedness of $\int_a^b \|u(t)\|^2\, dt$ for $a \in (0, b)$ implies $u \in L^2((0, b])$
for continuous $u$ on $(0, b]$. -/
theorem memLp_two_Ioc_of_bddAbove_integral {u : ℝ → ℂ} {b C : ℝ} (hb : 0 < b)
    (hu : ContinuousOn u (Ioc 0 b)) (hC : ∀ a ∈ Ioo 0 b, ∫ t in a..b, ‖u t‖ ^ 2 ≤ C) :
    MemLp u 2 (volume.restrict (Ioc 0 b)) := by
  rw [memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable measurableSet_Ioc)]
  have hf_cont : ContinuousOn (fun t : ℝ ↦ ‖u t‖ ^ 2) (Ioc 0 b) :=
    (continuous_norm.pow 2).comp_continuousOn hu
  have hf_meas : AEStronglyMeasurable (fun t : ℝ ↦ ‖u t‖ ^ 2) (volume.restrict (Ioc 0 b)) :=
    hf_cont.aestronglyMeasurable measurableSet_Ioc
  let a : ℕ → ℝ := fun n ↦ b / ((n : ℝ) + 2)
  have ha_mem : ∀ n : ℕ, a n ∈ Ioo 0 b := fun n ↦
    ⟨div_pos hb (by positivity), div_lt_self hb (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have ha_anti : Antitone a := fun _ _ hmn ↦
    div_le_div_of_nonneg_left hb.le (by positivity) (by gcongr)
  let F : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ioc (a n) b).indicator fun t ↦ ENNReal.ofReal (‖u t‖ ^ 2)
  have hF_meas : ∀ n : ℕ, AEMeasurable (F n) (volume.restrict (Ioc 0 b)) := fun n ↦
    ((ENNReal.continuous_ofReal.comp_aestronglyMeasurable hf_meas).aemeasurable).indicator
      measurableSet_Ioc
  have hF_mono : ∀ᵐ t ∂volume.restrict (Ioc 0 b), Monotone fun n ↦ F n t :=
    ae_of_all _ fun t m n hmn ↦ by
      by_cases ht : t ∈ Ioc (a m) b
      · simp [F, ht, (⟨lt_of_le_of_lt (ha_anti hmn) ht.1, ht.2⟩ : t ∈ Ioc (a n) b)]
      · simp [F, ht]
  have hF_iSup : (fun t : ℝ ↦ ENNReal.ofReal (‖u t‖ ^ 2))
      =ᵐ[volume.restrict (Ioc 0 b)] fun t ↦ ⨆ n : ℕ, F n t := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos ht.1 hb)
    have h1 : b / ((N : ℝ) + 1) < t := by
      have h' := mul_lt_mul_of_pos_left hN hb
      rwa [one_div, ← div_eq_mul_inv, mul_div_cancel₀ _ hb.ne'] at h'
    have hNa : a N < t :=
      lt_of_le_of_lt (div_le_div_of_nonneg_left hb.le (by positivity) (by linarith)) h1
    refine le_antisymm (le_iSup_of_le N (by simp [F, show t ∈ Ioc (a N) b from ⟨hNa, ht.2⟩]))
      (iSup_le fun n ↦ by by_cases htn : t ∈ Ioc (a n) b <;> simp [F, htn])
  have hsup_le : ∫⁻ t in Ioc 0 b, ENNReal.ofReal (‖u t‖ ^ 2) ∂volume ≤ ENNReal.ofReal C := by
    rw [lintegral_congr_ae hF_iSup, lintegral_iSup' hF_meas hF_mono]
    refine iSup_le fun n ↦ ?_
    have hint_n : IntegrableOn (fun t : ℝ ↦ ‖u t‖ ^ 2) (Ioc (a n) b) volume :=
      ((hf_cont.mono fun _ (h : _ ∈ Icc (a n) b) ↦
        ⟨lt_of_lt_of_le (ha_mem n).1 h.1, h.2⟩).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left (ha_mem n).1.le),
      ← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← intervalIntegral.integral_of_le (ha_mem n).2.le]
    exact ENNReal.ofReal_le_ofReal (hC (a n) (ha_mem n))
  refine ⟨hf_meas, ?_⟩
  rw [HasFiniteIntegral, show (fun t : ℝ ↦ ‖‖u t‖ ^ 2‖ₑ) = fun t ↦ ENNReal.ofReal (‖u t‖ ^ 2) from
    funext fun t ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]]
  exact hsup_le.trans_lt ENNReal.ofReal_lt_top

/-- Divergence of $\int_a^b \|u(t)\|^2\, dt$ as $a \to 0^+$ when $u \notin L^2((0, b))$. -/
theorem tendsto_integral_norm_sq_Ioc_atTop_of_not_memLp {u : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hu : ContinuousOn u (Ioc 0 b)) (hnot : ¬ MemLp u 2 (volume.restrict (Ioo 0 b))) :
    Tendsto (fun a ↦ ∫ t in a..b, ‖u t‖ ^ 2) (𝓝[>] 0) atTop := by
  have hnot_Ioc : ¬ MemLp u 2 (volume.restrict (Ioc 0 b)) := by
    rwa [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := b))]
  rw [tendsto_atTop]
  intro M
  have hex : ∃ a₀ ∈ Ioo 0 b, M < ∫ t in a₀..b, ‖u t‖ ^ 2 := by
    by_contra! hle
    exact hnot_Ioc (memLp_two_Ioc_of_bddAbove_integral hb hu hle)
  obtain ⟨a₀, ha₀, hM⟩ := hex
  refine Filter.eventually_of_mem (Ioo_mem_nhdsGT ha₀.1) fun a ha ↦ hM.le.trans ?_
  have ha_sub : Icc a b ⊆ Ioc 0 b := fun _ ht ↦ ⟨lt_of_lt_of_le ha.1 ht.1, ht.2⟩
  exact intervalIntegral.integral_mono_interval ha.2.le ha₀.2.le le_rfl
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (((continuous_norm.pow 2).comp_continuousOn
      (hu.mono (uIcc_of_le (ha.2.trans ha₀.2).le ▸ ha_sub))).intervalIntegrable)

/-- Decomposition of $L^2((0, \infty))$ membership into $L^2((0, 1))$ and $L^2((1, \infty))$ for
continuous functions on `(0, ∞)`. -/
theorem memLp_two_Ioi_iff_Ioo_and_Ioi {u : ℝ → ℂ} (hu : ContinuousOn u (Ioi (0 : ℝ))) :
    MemLp u 2 (volume.restrict (Ioi (0 : ℝ))) ↔
      MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        MemLp u 2 (volume.restrict (Ioi (1 : ℝ))) := by
  have h1 : (Ioi (0 : ℝ) : Set ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun ht ↦ (lt_or_ge 1 t).elim Or.inr (fun h ↦ Or.inl ⟨ht, h⟩),
      by rintro (⟨ht, _⟩ | ht) <;> linarith⟩
  rw [memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable measurableSet_Ioi),
    memLp_two_iff_integrable_sq_norm ((hu.mono Ioo_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioo),
    memLp_two_iff_integrable_sq_norm ((hu.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi)]
  change IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioi (0 : ℝ)) volume ↔
    IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioo 0 1) volume ∧
      IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioi 1) volume
  rw [h1, integrableOn_union,
    integrableOn_congr_set_ae (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)).symm]

private lemma memLp_two_Ioc_iff_Ioo_one {u : ℝ → ℂ} (hu : ContinuousOn u (Ioi (0 : ℝ)))
    {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) :
    MemLp u 2 (volume.restrict (Ioc 0 c)) ↔ MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [memLp_two_iff_integrable_sq_norm ((hu.mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc),
    memLp_two_iff_integrable_sq_norm ((hu.mono Ioo_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioo)]
  change IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioc 0 c) volume ↔
    IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioo 0 1) volume
  rw [integrableOn_congr_set_ae (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)),
    ← Set.Ioc_union_Ioc_eq_Ioc hc.1.le hc.2, integrableOn_union]
  have hcpct : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioc c 1) volume :=
    (((continuous_norm.pow 2).comp_continuousOn
      (hu.mono fun _ (ht : _ ∈ Icc c 1) ↦ lt_of_lt_of_le hc.1 ht.1)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
  exact ⟨fun h ↦ ⟨h, hcpct⟩, fun h ↦ h.1⟩

private lemma norm_intervalIntegral_mul_sq_le {w u : ℝ → ℂ} {a b : ℝ}
    (hw : ContinuousOn w (Icc a b)) (hu : ContinuousOn u (Icc a b)) (hab : a ≤ b) :
    ‖∫ s in a..b, w s * u s‖ ^ 2 ≤ (∫ s in a..b, ‖w s‖ ^ 2) * ∫ s in a..b, ‖u s‖ ^ 2 := by
  let W := ∫ s in a..b, ‖w s‖ ^ 2
  let U := ∫ s in a..b, ‖u s‖ ^ 2
  let J := ∫ s in a..b, ‖w s‖ * ‖u s‖
  have hW_nn : 0 ≤ W := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity
  have hi_w : IntervalIntegrable (fun s ↦ ‖w s‖ ^ 2) volume a b :=
    ((continuous_norm.pow 2).comp_continuousOn (uIcc_of_le hab ▸ hw)).intervalIntegrable
  have hi_u : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume a b :=
    ((continuous_norm.pow 2).comp_continuousOn (uIcc_of_le hab ▸ hu)).intervalIntegrable
  have hi_wu : IntervalIntegrable (fun s ↦ ‖w s‖ * ‖u s‖) volume a b :=
    (((continuous_norm.comp_continuousOn hw).mul
      (continuous_norm.comp_continuousOn hu)).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * W - 2 * t * J + U := fun t ↦ by
    have hnn : 0 ≤ ∫ s in a..b, (t * ‖w s‖ - ‖u s‖) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hfun : (fun s ↦ (t * ‖w s‖ - ‖u s‖) ^ 2) =
        fun s ↦ t ^ 2 * ‖w s‖ ^ 2 - 2 * t * (‖w s‖ * ‖u s‖) + ‖u s‖ ^ 2 := funext fun _ ↦ by ring
    rwa [hfun, intervalIntegral.integral_add ((hi_w.const_mul _).sub (hi_wu.const_mul _)) hi_u,
      intervalIntegral.integral_sub (hi_w.const_mul _) (hi_wu.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
  have hnorm : ‖∫ s in a..b, w s * u s‖ ≤ J :=
    (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq
      (intervalIntegral.integral_congr fun _ _ ↦ norm_mul _ _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  change J ^ 2 ≤ W * U
  rcases eq_or_ne W 0 with hW0 | hW0
  · rw [hW0, zero_mul]
    have hJ0 : J ≤ 0 := by
      by_contra! hJ_pos
      have hq := hquad ((U + 1) / (2 * J))
      rw [hW0, mul_zero, zero_sub,
        show 2 * ((U + 1) / (2 * J)) * J = U + 1 by field_simp [hJ_pos.ne']] at hq
      linarith
    rw [le_antisymm hJ0 hJ_nn]; norm_num
  · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    have hq := mul_nonneg hW_pos.le (hquad (J / W))
    have hid : W * ((J / W) ^ 2 * W - 2 * (J / W) * J + U) = W * U - J ^ 2 := by
      field_simp [hW_pos.ne']; ring
    linarith

private lemma memLp_Ioc_of_memLp_basis {V : ℝ → ℝ} {lam₀ : ℂ} {u₁ u₁' u₂ u₂' : ℝ → ℂ}
    (hu₁ : IsSchrodingerSolOn V lam₀ u₁ u₁' (Ioi (0 : ℝ)))
    (hu₂ : IsSchrodingerSolOn V lam₀ u₂ u₂' (Ioi (0 : ℝ)))
    (hW : TauCeti.scalarWronskian u₁ u₁' u₂ u₂' 1 ≠ 0)
    (hLp₁ : MemLp u₁ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hLp₂ : MemLp u₂ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioc (0 : ℝ) 1) {lam : ℂ} {v v' : ℝ → ℂ}
    (hv : IsSchrodingerSolOn V lam v v' (Ioc 0 x₀)) :
    MemLp v 2 (volume.restrict (Ioc 0 x₀)) := by
  let d : ℂ := TauCeti.scalarWronskian u₁ u₁' u₂ u₂' 1
  have hd_ne : d ≠ 0 := hW
  have hW_const : ∀ s ∈ Ioi (0 : ℝ), TauCeti.scalarWronskian u₁ u₁' u₂ u₂' s = d := fun s hs ↦
    scalarWronskian_eq_of_isSchrodingerSolOn_uIcc hu₁ hu₂ (ordConnected_Ioi.uIcc_subset hs one_pos)
  let g : ℝ → ℝ := fun t ↦ ‖u₁ t‖ ^ 2 + ‖u₂ t‖ ^ 2
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) :=
    ((continuous_norm.pow 2).comp_continuousOn hu₁.continuousOn).add
      ((continuous_norm.pow 2).comp_continuousOn hu₂.continuousOn)
  have hg_int : IntegrableOn g (Ioc 0 1) volume := by
    have h1 := (memLp_two_iff_integrable_sq_norm
      ((hu₁.continuousOn.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)).mp hLp₁
    have h2 := (memLp_two_iff_integrable_sq_norm
      ((hu₂.continuousOn.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)).mp hLp₂
    exact IntegrableOn.congr_set_ae (h1.add h2) Ioo_ae_eq_Ioc.symm
  have hlim_tail : Tendsto (fun n : ℕ ↦ ∫ t in Ioc 0 (1 / ((n : ℝ) + 2)), g t) atTop (𝓝 0) := by
    have hlim_ind : Tendsto (fun n : ℕ ↦
        ∫ t in Ioc (0 : ℝ) 1, (Ioc (0 : ℝ) (1 / ((n : ℝ) + 2))).indicator g t) atTop
        (𝓝 (∫ _ in Ioc (0 : ℝ) 1, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖g t‖) (fun n ↦ ?_) hg_int.norm
        (fun n ↦ ae_of_all _ fun t ↦ ?_) ?_
      · exact ((hg_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc).indicator
          measurableSet_Ioc
      · by_cases ht : t ∈ Ioc (0 : ℝ) (1 / ((n : ℝ) + 2))
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ ?_)
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht.1
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
        dsimp only; rw [Set.indicator_of_notMem]; exact fun hm ↦ (hle.trans_lt hN).not_ge hm.2
    simp only [integral_zero] at hlim_ind
    refine hlim_ind.congr fun n ↦ ?_
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right (div_le_self zero_le_one (by linarith)))]
  obtain ⟨N, hN⟩ := (hlim_tail.eventually (gt_mem_nhds
    (by positivity : 0 < (4 * (‖lam - lam₀‖ / ‖d‖ + 1))⁻¹))).exists
  let x₁ : ℝ := min x₀ (1 / ((N : ℝ) + 2))
  have hx₁_pos : 0 < x₁ := lt_min hx₀.1 (by positivity)
  have hx₁_x₀ : x₁ ≤ x₀ := min_le_left _ _
  have hx₁_N : x₁ ≤ 1 / ((N : ℝ) + 2) := min_le_right _ _
  let M : ℝ := ∫ t in Ioc 0 x₁, g t
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by dsimp [g]; positivity
  have hM_le : M ≤ ∫ t in Ioc 0 (1 / ((N : ℝ) + 2)), g t := setIntegral_mono_set
    (hg_int.mono_set (Ioc_subset_Ioc_right (div_le_self zero_le_one (by linarith))))
    (Eventually.of_forall fun _ ↦ by dsimp [g]; positivity)
    (Ioc_subset_Ioc_right hx₁_N).eventuallySubset
  have hsmall : 4 * (‖lam - lam₀‖ / ‖d‖) ^ 2 * M ^ 2 ≤ 1 / 2 := by
    have hpos : 0 < ‖lam - lam₀‖ / ‖d‖ + 1 := by positivity
    have hinv : (‖lam - lam₀‖ / ‖d‖ + 1) * (4 * (‖lam - lam₀‖ / ‖d‖ + 1))⁻¹ = 1 / 4 := by
      field_simp [hpos.ne']
    have h2 : (‖lam - lam₀‖ / ‖d‖) * M ≤ 1 / 4 := by
      nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt hM_le hN) hpos]
    have h3 := pow_le_pow_left₀ (mul_nonneg (by positivity) hM_nn) h2 2
    linarith [show 4 * (‖lam - lam₀‖ / ‖d‖) ^ 2 * M ^ 2 =
      4 * ((‖lam - lam₀‖ / ‖d‖) * M) ^ 2 by ring]
  let c₁ : ℂ := TauCeti.scalarWronskian v v' u₂ u₂' x₁ / d
  let c₂ : ℂ := -TauCeti.scalarWronskian v v' u₁ u₁' x₁ / d
  have hvoc : ∀ x ∈ Ioc 0 x₁, v x = c₁ * u₁ x + c₂ * u₂ x - ((lam - lam₀) / d) *
      ((∫ s in x..x₁, u₂ s * v s) * u₁ x - (∫ s in x..x₁, u₁ s * v s) * u₂ x) := fun x hx ↦ by
    have hIcc_x₀ : uIcc x x₁ ⊆ Ioc 0 x₀ :=
      uIcc_of_le hx.2 ▸ fun _ ht ↦ ⟨lt_of_lt_of_le hx.1 ht.1, ht.2.trans hx₁_x₀⟩
    have hW₂ := scalarWronskian_sub_eq_integral hv (hu₂.mono Ioc_subset_Ioi_self) hIcc_x₀
    have hW₁ := scalarWronskian_sub_eq_integral hv (hu₁.mono Ioc_subset_Ioi_self) hIcc_x₀
    have hdet : u₁ x * u₂' x - u₁' x * u₂ x = d := by
      simpa only [TauCeti.scalarWronskian_apply] using hW_const x hx.1
    rw [intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _] at hW₁ hW₂
    simp only [TauCeti.scalarWronskian_apply] at hW₁ hW₂
    have hcomb : d * v x = (v x₁ * u₂' x₁ - v' x₁ * u₂ x₁) * u₁ x -
        (v x₁ * u₁' x₁ - v' x₁ * u₁ x₁) * u₂ x - (lam - lam₀) *
        ((∫ s in x..x₁, u₂ s * v s) * u₁ x - (∫ s in x..x₁, u₁ s * v s) * u₂ x) := by
      linear_combination -v x * hdet - u₁ x * hW₂ + u₂ x * hW₁
    rw [show v x = (d * v x) / d by field_simp [hd_ne], hcomb]
    simp only [c₁, c₂, TauCeti.scalarWronskian_apply]; field_simp [hd_ne]; ring
  have hv_Lp_x₁ : MemLp v 2 (volume.restrict (Ioc 0 x₁)) := by
    refine memLp_two_Ioc_of_bddAbove_integral hx₁_pos
      (hv.continuousOn.mono (Ioc_subset_Ioc_right hx₁_x₀)) (C := 4 * (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) * M)
      fun a ha ↦ ?_
    have hIcc_Ioc : Icc a x₁ ⊆ Ioc 0 x₁ := fun _ ht ↦ ⟨lt_of_lt_of_le ha.1 ht.1, ht.2⟩
    have hIcc_Ioi : Icc a x₁ ⊆ Ioi (0 : ℝ) := hIcc_Ioc.trans Ioc_subset_Ioi_self
    have haIcc_x₀ : Icc a x₁ ⊆ Ioc 0 x₀ := hIcc_Ioc.trans (Ioc_subset_Ioc_right hx₁_x₀)
    have hg_le : (∫ x in a..x₁, g x) ≤ M := by
      rw [intervalIntegral.integral_of_le ha.2.le]
      exact setIntegral_mono_set
        (hg_int.mono_set
          (Ioc_subset_Ioc_right (hx₁_N.trans (div_le_self zero_le_one (by linarith)))))
        (Eventually.of_forall fun _ ↦ by dsimp [g]; positivity)
        (Ioc_subset_Ioc_left ha.1.le).eventuallySubset
    set I_a : ℝ := ∫ s in a..x₁, ‖v s‖ ^ 2
    have hI_a_nn : 0 ≤ I_a := intervalIntegral.integral_nonneg ha.2.le fun _ _ ↦ sq_nonneg _
    have hpt_bound : ∀ x ∈ Icc a x₁, ‖v x‖ ^ 2 ≤
        (2 * (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) + 4 * (‖lam - lam₀‖ / ‖d‖) ^ 2 * M * I_a) * g x := fun x hx ↦ by
      have hpair : ∀ (a₁ a₂ : ℂ), ‖a₁ * u₁ x + a₂ * u₂ x‖ ^ 2 ≤ (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2) * g x :=
        fun a₁ a₂ ↦ by
          have h1 := (norm_add_le (a₁ * u₁ x) (a₂ * u₂ x)).trans_eq (by rw [norm_mul, norm_mul])
          refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
          dsimp only [g]; nlinarith [sq_nonneg (‖a₁‖ * ‖u₂ x‖ - ‖a₂‖ * ‖u₁ x‖)]
      have hcs_int : ∀ (w : ℝ → ℂ), ContinuousOn w (Ioi (0 : ℝ)) →
          (∀ s ∈ Ioi (0 : ℝ), ‖w s‖ ^ 2 ≤ g s) → ‖∫ s in x..x₁, w s * v s‖ ^ 2 ≤ M * I_a :=
        fun w hw hwg ↦ by
          have hxIcc_Ioi : Icc x x₁ ⊆ Ioi (0 : ℝ) := fun _ ht ↦
            lt_of_lt_of_le (lt_of_lt_of_le ha.1 hx.1) ht.1
          have hW_le : (∫ s in x..x₁, ‖w s‖ ^ 2) ≤ M :=
            ((intervalIntegral.integral_mono_on hx.2
              (((continuous_norm.pow 2).comp_continuousOn
                (hw.mono (uIcc_of_le hx.2 ▸ hxIcc_Ioi))).intervalIntegrable)
              ((hg_cont.mono (uIcc_of_le hx.2 ▸ hxIcc_Ioi)).intervalIntegrable)
              fun s hs ↦ hwg s (hxIcc_Ioi hs)).trans
              (intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
                (Eventually.of_forall fun _ ↦ by dsimp [g]; positivity)
                ((hg_cont.mono (uIcc_of_le ha.2.le ▸ hIcc_Ioi)).intervalIntegrable))).trans hg_le
          have hU_le : (∫ s in x..x₁, ‖v s‖ ^ 2) ≤ I_a :=
            intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (((continuous_norm.pow 2).comp_continuousOn
                (hv.continuousOn.mono (uIcc_of_le ha.2.le ▸ haIcc_x₀))).intervalIntegrable)
          exact (norm_intervalIntegral_mul_sq_le (hw.mono hxIcc_Ioi)
            (hv.continuousOn.mono (fun _ ht ↦ ⟨hxIcc_Ioi ht, ht.2.trans hx₁_x₀⟩)) hx.2).trans
            (mul_le_mul hW_le hU_le (intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _)
              hM_nn)
      have hcs_u₂ := hcs_int u₂ hu₂.continuousOn fun s _ ↦ by dsimp [g]; linarith [sq_nonneg ‖u₁ s‖]
      have hcs_u₁ := hcs_int u₁ hu₁.continuousOn fun s _ ↦ by dsimp [g]; linarith [sq_nonneg ‖u₂ s‖]
      set p₁ : ℂ := ∫ s in x..x₁, u₂ s * v s
      set p₂ : ℂ := ∫ s in x..x₁, u₁ s * v s
      have hp_bound : ‖p₁ * u₁ x - p₂ * u₂ x‖ ^ 2 ≤ 2 * M * I_a * g x := by
        have hp := hpair p₁ (-p₂)
        rw [neg_mul, ← sub_eq_add_neg, norm_neg] at hp
        exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) (by dsimp [g]; positivity))
      set q : ℂ := ((lam - lam₀) / d) * (p₁ * u₁ x - p₂ * u₂ x)
      have hpert : ‖q‖ ^ 2 ≤ 2 * (‖lam - lam₀‖ / ‖d‖) ^ 2 * M * I_a * g x := by
        rw [norm_mul, norm_div, mul_pow]
        exact (mul_le_mul_of_nonneg_left hp_bound (sq_nonneg _)).trans_eq (by ring)
      rw [hvoc x (hIcc_Ioc hx)]
      change ‖(c₁ * u₁ x + c₂ * u₂ x) - q‖ ^ 2 ≤ _
      have hsq : ‖(c₁ * u₁ x + c₂ * u₂ x) - q‖ ^ 2 ≤ (‖c₁ * u₁ x + c₂ * u₂ x‖ + ‖q‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      nlinarith [hpair c₁ c₂, sq_nonneg (‖c₁ * u₁ x + c₂ * u₂ x‖ - ‖q‖)]
    have hint_v := intervalIntegral.integral_mono_on ha.2.le
      (((continuous_norm.pow 2).comp_continuousOn
        (hv.continuousOn.mono (uIcc_of_le ha.2.le ▸ haIcc_x₀))).intervalIntegrable (μ := volume))
      (((hg_cont.mono (uIcc_of_le ha.2.le ▸ hIcc_Ioi)).intervalIntegrable
        (μ := volume)).const_mul _)
      fun x hx ↦ hpt_bound x hx
    rw [intervalIntegral.integral_const_mul] at hint_v
    have hI_le : I_a ≤
        (2 * (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) + 4 * (‖lam - lam₀‖ / ‖d‖) ^ 2 * M * I_a) * M :=
      hint_v.trans (mul_le_mul_of_nonneg_left hg_le (by positivity))
    linarith [mul_le_mul_of_nonneg_right hsmall hI_a_nn]
  rw [memLp_two_iff_integrable_sq_norm (hv.continuousOn.aestronglyMeasurable measurableSet_Ioc)]
  change IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Ioc 0 x₀) volume
  rw [← Set.Ioc_union_Ioc_eq_Ioc hx₁_pos.le hx₁_x₀, integrableOn_union]
  refine ⟨(memLp_two_iff_integrable_sq_norm ((hv.continuousOn.mono
      (Ioc_subset_Ioc_right hx₁_x₀)).aestronglyMeasurable measurableSet_Ioc)).mp hv_Lp_x₁, ?_⟩
  exact (((continuous_norm.pow 2).comp_continuousOn (hv.continuousOn.mono
    fun _ (ht : _ ∈ Icc x₁ x₀) ↦ ⟨lt_of_lt_of_le hx₁_pos ht.1, ht.2⟩)).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- **Weyl's alternative at `∞`**: given a linearly independent pair `(u₁, u₂)` of solutions of
`-u'' + V u = lam₀ u` on `(0, ∞)`, `V` is in the limit-point case at `+∞` iff not both `u₁` and
`u₂` lie in `L²((1, ∞))`. -/
theorem isLimitPointInfty_iff_not_both_memLp_Ioi {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {lam₀ : ℂ} {u₁ u₁' u₂ u₂' : ℝ → ℂ}
    (hu₁ : IsSchrodingerSolOn V lam₀ u₁ u₁' (Ioi (0 : ℝ)))
    (hu₂ : IsSchrodingerSolOn V lam₀ u₂ u₂' (Ioi (0 : ℝ)))
    (hW : TauCeti.scalarWronskian u₁ u₁' u₂ u₂' 1 ≠ 0) :
    IsLimitPointInfty V ↔
      ¬ (MemLp u₁ 2 (volume.restrict (Ioi (1 : ℝ))) ∧
        MemLp u₂ 2 (volume.restrict (Ioi (1 : ℝ)))) := by
  let W : ℝ → ℝ := halfLineCut V 1
  have hW_loc : LocallyIntegrable W volume := locallyIntegrable_halfLineCut hV one_pos
  have hcut1 : EqOn W V (Ici 1) := fun t ht ↦ halfLineCut_of_le V ht
  have hu₁_W : IsSchrodingerSolOn W lam₀ u₁ u₁' (Ici 1) :=
    isSchrodingerSolOn_congr_pot ordConnected_Ici (fun t ht ↦ (hcut1 ht).symm)
      (hu₁.mono (Ici_subset_Ioi.mpr zero_lt_one))
  have hu₂_W : IsSchrodingerSolOn W lam₀ u₂ u₂' (Ici 1) :=
    isSchrodingerSolOn_congr_pot ordConnected_Ici (fun t ht ↦ (hcut1 ht).symm)
      (hu₂.mono (Ici_subset_Ioi.mpr zero_lt_one))
  let θ₀ := thetaSol W 1 lam₀
  let φ₀ := phiSol W 1 lam₀
  have hcomb₁ : ∀ t ∈ Ici (1 : ℝ), u₁ t = u₁ 1 * θ₀ t + u₁' 1 * φ₀ t := fun t ht ↦
    (eq_linear_comb_theta_phi hW_loc hu₁_W (uIcc_of_le ht ▸ Icc_subset_Ici_self)).1
  have hcomb₂ : ∀ t ∈ Ici (1 : ℝ), u₂ t = u₂ 1 * θ₀ t + u₂' 1 * φ₀ t := fun t ht ↦
    (eq_linear_comb_theta_phi hW_loc hu₂_W (uIcc_of_le ht ▸ Icc_subset_Ici_self)).1
  let d : ℂ := TauCeti.scalarWronskian u₁ u₁' u₂ u₂' 1
  have hd_ne : d ≠ 0 := hW
  have hd_eq : u₁ 1 * u₂' 1 - u₁' 1 * u₂ 1 = d := (TauCeti.scalarWronskian_apply _ _ _ _ _).symm
  rw [isLimitPointInfty_iff_isLimitPointPos_cutoff V,
    show (fun x ↦ if 1 ≤ x then V x else 0) = W from rfl,
    Measure.restrict_congr_set Ioi_ae_eq_Ici]
  constructor
  · rintro hlp ⟨h1_Lp, h2_Lp⟩
    have hθ_eq : EqOn (fun t ↦ (u₂' 1 / d) * u₁ t - (u₁' 1 / d) * u₂ t) θ₀ (Ici 1) :=
      fun t ht ↦ by
        dsimp only; rw [hcomb₁ t ht, hcomb₂ t ht]; field_simp [hd_ne]; rw [← hd_eq]; ring
    have hφ_eq : EqOn (fun t ↦ -(u₂ 1 / d) * u₁ t + (u₁ 1 / d) * u₂ t) φ₀ (Ici 1) :=
      fun t ht ↦ by
        dsimp only; rw [hcomb₁ t ht, hcomb₂ t ht]; field_simp [hd_ne]; rw [← hd_eq]; ring
    have hθ_Lp := ((h1_Lp.const_smul (u₂' 1 / d)).sub (h2_Lp.const_smul (u₁' 1 / d))).ae_eq
      ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ hθ_eq))
    have hφ_Lp := ((h1_Lp.const_smul (-(u₂ 1 / d))).add (h2_Lp.const_smul (u₁ 1 / d))).ae_eq
      ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ hφ_eq))
    exact not_memLp_phiSol_of_isLimitPointPos hW_loc hlp (by simp) 1
      (memLp_of_memLp_thetaSol_phiSol hW_loc hθ_Lp hφ_Lp
        (isSchrodingerSolOn_phiSol hW_loc 1 Complex.I))
  · intro hnot
    refine isLimitPointPos_of_exists_not_memLp hW_loc ⟨1, lam₀, fun ⟨hθ_Lp, hφ_Lp⟩ ↦ hnot ⟨?_, ?_⟩⟩
    · exact ((hθ_Lp.const_smul (u₁ 1)).add (hφ_Lp.const_smul (u₁' 1))).ae_eq
        ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun t ht ↦ (hcomb₁ t ht).symm))
    · exact ((hθ_Lp.const_smul (u₂ 1)).add (hφ_Lp.const_smul (u₂' 1))).ae_eq
        ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun t ht ↦ (hcomb₂ t ht).symm))

/-- In the limit-circle case at `0⁺`, every Carathéodory solution on `(0, ∞)` belongs to
`L²((0, 1))`. -/
theorem memLp_Ioo_of_not_isLimitPointZero {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) (hnot_lp : ¬ IsLimitPointZero V)
    {lam : ℂ} {u u' : ℝ → ℂ} (hu : IsSchrodingerSolOn V lam u u' (Ioi (0 : ℝ))) :
    MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [isLimitPointZero_def] at hnot_lp
  push Not at hnot_lp
  obtain ⟨x₀, hx₀, lam₀, _, v₁, v₂, v₁', v₂', hv₁, hv₂, h10, h20, hv₁_Lp, hv₂_Lp, hne⟩ :=
    hnot_lp (1 / 2) ⟨by norm_num, by norm_num⟩
  have hx₀_pos : 0 < x₀ := hx₀.1
  have hx₀_Ioc : x₀ ∈ Ioc (0 : ℝ) 1 := ⟨hx₀_pos, (hx₀.2.trans (by norm_num)).le⟩
  have hderiv_ne : v₁' x₀ ≠ v₂' x₀ := fun hdeq ↦ hne fun t ht ↦ by
    have h1 := (eq_halfLineSol_of_isSchrodingerSolOn hV ordConnected_Ioc Ioc_subset_Ioi_self
      hv₁ (right_mem_Ioc.mpr hx₀_pos) ht).1
    have h2 := (eq_halfLineSol_of_isSchrodingerSolOn hV ordConnected_Ioc Ioc_subset_Ioi_self
      hv₂ (right_mem_Ioc.mpr hx₀_pos) ht).1
    rw [h1, h2, h10, h20, hdeq]
  let θ := halfLineSol V x₀ lam₀ 1 0
  let φ := halfLineSol V x₀ lam₀ 0 1
  have hθ_sol := isSchrodingerSolOn_halfLineSol hV hx₀_pos lam₀ 1 0
  have hφ_sol := isSchrodingerSolOn_halfLineSol hV hx₀_pos lam₀ 0 1
  have hv_comb : ∀ {v v' : ℝ → ℂ}, IsSchrodingerSolOn V lam₀ v v' (Ioc 0 x₀) → v x₀ = 1 →
      EqOn v (fun t ↦ θ t + v' x₀ * φ t) (Ioc 0 x₀) := fun {v v'} hv hv0 t ht ↦ by
    have h1 := (eq_halfLineSol_of_isSchrodingerSolOn hV ordConnected_Ioc Ioc_subset_Ioi_self
      hv (right_mem_Ioc.mpr hx₀_pos) ht).1
    rw [h1, halfLineSol_linear_comb hV hx₀_pos lam₀ (v x₀) (v' x₀) ht.1, hv0, one_mul]
  have hv₁_eq := hv_comb hv₁ h10
  have hv₂_eq := hv_comb hv₂ h20
  have hφ_Lp_x₀ : MemLp φ 2 (volume.restrict (Ioc 0 x₀)) := by
    refine ((hv₁_Lp.sub hv₂_Lp).const_smul (v₁' x₀ - v₂' x₀)⁻¹).ae_eq
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ ?_))
    dsimp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hv₁_eq ht, hv₂_eq ht, show (θ t + v₁' x₀ * φ t) - (θ t + v₂' x₀ * φ t) =
      (v₁' x₀ - v₂' x₀) * φ t by ring, inv_mul_cancel_left₀ (sub_ne_zero.mpr hderiv_ne)]
  have hθ_Lp_x₀ : MemLp θ 2 (volume.restrict (Ioc 0 x₀)) :=
    (hv₁_Lp.sub (hφ_Lp_x₀.const_smul (v₁' x₀))).ae_eq
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ by
        dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [hv₁_eq ht]; ring))
  have hW_θφ : TauCeti.scalarWronskian θ (halfLineSolDeriv V x₀ lam₀ 1 0) φ
      (halfLineSolDeriv V x₀ lam₀ 0 1) 1 ≠ 0 := by
    rw [← scalarWronskian_eq_of_isSchrodingerSolOn_uIcc hθ_sol hφ_sol
      (ordConnected_Ioi.uIcc_subset hx₀_pos one_pos), TauCeti.scalarWronskian_apply]
    simp [halfLineSol_self, halfLineSolDeriv_self]
  have hu_Lp := memLp_Ioc_of_memLp_basis hθ_sol hφ_sol hW_θφ
    ((memLp_two_Ioc_iff_Ioo_one hθ_sol.continuousOn hx₀_Ioc).mp hθ_Lp_x₀)
    ((memLp_two_Ioc_iff_Ioo_one hφ_sol.continuousOn hx₀_Ioc).mp hφ_Lp_x₀)
    (right_mem_Ioc.mpr one_pos) (hu.mono Ioc_subset_Ioi_self)
  exact (memLp_two_Ioc_iff_Ioo_one hu.continuousOn (right_mem_Ioc.mpr one_pos)).mp hu_Lp

/-- **Weyl's alternative at `0⁺`**: given a linearly independent pair `(u₁, u₂)` of solutions of
`-u'' + V u = lam₀ u` on `(0, ∞)`, `V` is in the limit-point case at `0⁺` iff not both `u₁` and
`u₂` lie in `L²((0, 1))`. -/
theorem isLimitPointZero_iff_not_both_memLp_Ioo {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {lam₀ : ℂ} {u₁ u₁' u₂ u₂' : ℝ → ℂ}
    (hu₁ : IsSchrodingerSolOn V lam₀ u₁ u₁' (Ioi (0 : ℝ)))
    (hu₂ : IsSchrodingerSolOn V lam₀ u₂ u₂' (Ioi (0 : ℝ)))
    (hW : TauCeti.scalarWronskian u₁ u₁' u₂ u₂' 1 ≠ 0) :
    IsLimitPointZero V ↔
      ¬ (MemLp u₁ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        MemLp u₂ 2 (volume.restrict (Ioo (0 : ℝ) 1))) := by
  constructor
  · rintro ⟨x₁, hx₁, hx₁_prop⟩ ⟨h1_Lp, h2_Lp⟩
    let x₀ : ℝ := x₁ / 2
    have hx₀_mem : x₀ ∈ Ioo 0 x₁ := ⟨half_pos hx₁.1, half_lt_self hx₁.1⟩
    have hx₀_pos : 0 < x₀ := hx₀_mem.1
    have hx₀_Ioc : x₀ ∈ Ioc (0 : ℝ) 1 := ⟨hx₀_pos, (hx₀_mem.2.trans hx₁.2).le⟩
    have hθ_sol := (isSchrodingerSolOn_halfLineSol hV hx₀_pos Complex.I 1 0).mono
      (fun _ (ht : _ ∈ Ioc 0 x₀) ↦ ht.1)
    have hψ_sol := (isSchrodingerSolOn_halfLineSol hV hx₀_pos Complex.I 1 1).mono
      (fun _ (ht : _ ∈ Ioc 0 x₀) ↦ ht.1)
    have heq := hx₁_prop x₀ hx₀_mem (by simp) hθ_sol hψ_sol
      (halfLineSol_self V x₀ Complex.I 1 0) (halfLineSol_self V x₀ Complex.I 1 1)
      (memLp_Ioc_of_memLp_basis hu₁ hu₂ hW h1_Lp h2_Lp hx₀_Ioc hθ_sol)
      (memLp_Ioc_of_memLp_basis hu₁ hu₂ hW h1_Lp h2_Lp hx₀_Ioc hψ_sol)
      ⟨half_pos hx₀_pos, half_le_self hx₀_pos.le⟩
    have ha_pos : 0 < x₀ / 4 := by positivity
    have hθ_eq := (halfLineSol_eqOn_Ici hV ha_pos (x₀ := x₀) (by linarith) Complex.I 1 0).1
      (show x₀ / 4 ≤ x₀ / 2 by linarith)
    have hψ_eq := (halfLineSol_eqOn_Ici hV ha_pos (x₀ := x₀) (by linarith) Complex.I 1 1).1
      (show x₀ / 4 ≤ x₀ / 2 by linarith)
    rw [hθ_eq, hψ_eq] at heq
    simp only [one_mul, zero_mul, add_zero] at heq
    exact phiSol_ne_zero_of_im_ne_zero (locallyIntegrable_halfLineCut hV ha_pos)
      (by simp : Complex.I.im ≠ 0) (by linarith : x₀ / 2 ≠ x₀) (by linear_combination -heq)
  · intro hnot
    by_contra hnot_lp
    exact hnot ⟨memLp_Ioo_of_not_isLimitPointZero hV hnot_lp hu₁,
      memLp_Ioo_of_not_isLimitPointZero hV hnot_lp hu₂⟩

end WeylAlternative

end TitchmarshWeyl

end
