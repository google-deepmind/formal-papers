module

public import PaperLib.Dynamics.Hamiltonian.LaxOleinik.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Order.Interval.Finite

/-!
# Backward Lax–Oleinik Semigroup, Periodicity, and Discounted Contraction

This module establishes the analytic and dynamical properties of Fathi's backward Lax–Oleinik
action operator (`Dynamics.backwardLaxOleinik`) on piecewise-`C¹` curves, together with its
`ℤ`-periodic and discounted contraction theory on finite-dimensional torus covers `ι → ℝ`:

- Interval-integrability of continuous Lagrangians along `TauCeti.IsPiecewiseC1On` curves,
  nonemptiness and lower boundedness of `Dynamics.laxOleinikActionSet`, uniform lower bounds on
  `Dynamics.backwardLaxOleinik`, monotonicity, additive-constant covariance, supremum-norm
  non-expansiveness, and the dynamic programming semigroup law
  `backwardLaxOleinik L (t + s) u x = backwardLaxOleinik L t (backwardLaxOleinik L s u) x`.
- Coordinatewise `ℤ`-periodicity (`Dynamics.IsZPeriodic`), integer-translation equivariance and
  preservation under `Dynamics.backwardLaxOleinik`, and uniform oscillation bounds for `1 ≤ t`.
- Boundedness (`Memℓp · ∞`), Banach `θ`-contractivity (`ContractingWith`), and unique `ℤ`-periodic
  bounded fixed points of the discounted Lax–Oleinik operator (`Dynamics.discountedLaxOleinikLp`)
  for `0 < θ < 1`.

## Main declarations

- `Dynamics.intervalIntegrable_lagrangian_of_isPiecewiseC1On`,
  `Dynamics.nonempty_laxOleinikActionSet`, `Dynamics.bddBelow_laxOleinikActionSet`,
  `Dynamics.bddBelow_range_backwardLaxOleinik`: action-set integrability, nonemptiness, and lower
  bounds.
- `Dynamics.backwardLaxOleinik_mono`, `Dynamics.backwardLaxOleinik_add_const`,
  `Dynamics.abs_backwardLaxOleinik_sub_le`, `Dynamics.backwardLaxOleinik_add`: order, covariance,
  supremum-norm non-expansiveness, and dynamic programming semigroup law.
- `Dynamics.IsZPeriodic`, `Dynamics.backwardLaxOleinik_comp_add_int`,
  `Dynamics.IsZPeriodic.backwardLaxOleinik`,
  `Dynamics.exists_oscillation_bound_backwardLaxOleinik`: `ℤ`-periodicity, translation
  equivariance, and uniform unit-time oscillation bound.
- `Dynamics.memℓp_discounted_backwardLaxOleinik`, `Dynamics.discountedLaxOleinikLp`,
  `Dynamics.contractingWith_discountedLaxOleinikLp`,
  `Dynamics.existsUnique_bounded_fixedPt_discountedLaxOleinik`: discounted Lax–Oleinik operator on
  `lp (fun _ : ι → ℝ ↦ ℝ) ∞`, Banach contraction, and unique `ℤ`-periodic bounded fixed point.
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Semigroup properties, periodicity, oscillation bounds, and discounted contraction -/

section LaxOleinikSemigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Interval-integrability along piecewise-`C¹` curves.** If `L : E × E → ℝ` is continuous and
`γ : ℝ → E` satisfies `TauCeti.IsPiecewiseC1On γ a b`, then `s ↦ L (γ s, deriv γ s)` is
interval-integrable on `a..b`. -/
theorem intervalIntegrable_lagrangian_of_isPiecewiseC1On {L : E × E → ℝ} {γ : ℝ → E} {a b : ℝ}
    (hL : Continuous L) (hγ : TauCeti.IsPiecewiseC1On γ a b) :
    IntervalIntegrable (fun s ↦ L (γ s, deriv γ s)) volume a b := by
  obtain ⟨p, -, hC1⟩ := hγ.exists_breakpoints
  have hmin_max : IntervalIntegrable (fun s ↦ L (γ s, deriv γ s)) volume (min a b) (max a b) := by
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p) (s := uIcc a b)
      (Q := fun c d ↦ IntervalIntegrable (fun s ↦ L (γ s, deriv γ s)) volume c d)
      (fun c d hcd hsub hdisj ↦ ?_)
      (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (min_le_max (a := a) (b := b))
      (Icc_min_max (a := a) (b := b)).subset
    rcases hcd.eq_or_lt with rfl | hlt
    · exact IntervalIntegrable.refl
    · have hpiece := hC1 c d hsub hdisj
      have hcont : ContinuousOn (fun s ↦ L (γ s, derivWithin γ (Icc c d) s)) (Icc c d) :=
        hL.comp_continuousOn (hpiece.continuousOn.prodMk
          (hpiece.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl))
      have hint : IntervalIntegrable (fun s ↦ L (γ s, derivWithin γ (Icc c d) s)) volume c d :=
        hcont.intervalIntegrable_of_Icc hlt.le
      refine hint.congr_ae ?_
      rw [uIoc_of_le hlt.le]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      have hne_d : ∀ᵐ s ∂volume, s ≠ d := by simp [ae_iff]
      filter_upwards [hne_d] with s hsd hsIoc
      have hsIoo : s ∈ Ioo c d := ⟨hsIoc.1, hsIoc.2.lt_of_ne hsd⟩
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hsIoo.1 hsIoo.2)]
  refine hmin_max.mono_set ?_
  rw [uIcc_of_le min_le_max, Icc_min_max]

/-- For every `L`, `u`, `t`, and `x`, the constant curve at `x` belongs to `laxOleinikActionSet`,
giving `u x + t * L (x, 0) ∈ laxOleinikActionSet L u t x`. -/
lemma const_mem_laxOleinikActionSet (L : E × E → ℝ) (u : E → ℝ) (t : ℝ) (x : E) :
    u x + t * L (x, 0) ∈ laxOleinikActionSet L u t x := by
  refine ⟨fun _ ↦ x, TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const, rfl, ?_⟩
  simp [deriv_const]

/-- The action set `laxOleinikActionSet L u t x` is always nonempty. -/
theorem nonempty_laxOleinikActionSet (L : E × E → ℝ) (u : E → ℝ) (t : ℝ) (x : E) :
    (laxOleinikActionSet L u t x).Nonempty :=
  ⟨u x + t * L (x, 0), const_mem_laxOleinikActionSet L u t x⟩

/-- If `L` is continuous and bounded below by `m₀`, `u` is bounded below, and `0 ≤ t`, then
`laxOleinikActionSet L u t x` is bounded below. -/
theorem bddBelow_laxOleinikActionSet {L : E × E → ℝ} {u : E → ℝ} {t : ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : E, m₀ ≤ L (q, v))
    (hu : BddBelow (Set.range u)) (ht : 0 ≤ t) (x : E) :
    BddBelow (laxOleinikActionSet L u t x) := by
  obtain ⟨m₀, hm₀⟩ := hL_bdd
  obtain ⟨u₀, hu₀⟩ := hu
  refine ⟨u₀ + t * m₀, ?_⟩
  rintro r ⟨γ, hγ, -, rfl⟩
  have hu_le : u₀ ≤ u (γ 0) := hu₀ (Set.mem_range_self _)
  have hint_le : t * m₀ ≤ ∫ s in (0 : ℝ)..t, L (γ s, deriv γ s) := by
    have hconst : ∫ _ in (0 : ℝ)..t, m₀ = t * m₀ := by simp
    rw [← hconst]
    exact intervalIntegral.integral_mono_on ht intervalIntegrable_const
      (intervalIntegrable_lagrangian_of_isPiecewiseC1On hL_cont hγ) fun s _ ↦ hm₀ _ _
  linarith

/-- Testing against the constant curve at `x` bounds `backwardLaxOleinik L t u x` above by
`u x + t * L (x, 0)` whenever `0 ≤ t`. -/
theorem backwardLaxOleinik_le_add_mul_zero {L : E × E → ℝ} {u : E → ℝ} {t : ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : E, m₀ ≤ L (q, v))
    (hu : BddBelow (Set.range u)) (ht : 0 ≤ t) (x : E) :
    backwardLaxOleinik L t u x ≤ u x + t * L (x, 0) := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · rw [backwardLaxOleinik_of_pos hpos]
    exact csInf_le (bddBelow_laxOleinikActionSet hL_cont hL_bdd hu ht x)
      (const_mem_laxOleinikActionSet L u t x)

/-- If `L` is continuous and bounded below and `u` is bounded below, then `backwardLaxOleinik L t u`
is bounded below uniformly in `x : E`. -/
theorem bddBelow_range_backwardLaxOleinik {L : E × E → ℝ} {u : E → ℝ} (t : ℝ)
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : E, m₀ ≤ L (q, v))
    (hu : BddBelow (Set.range u)) :
    BddBelow (Set.range (backwardLaxOleinik L t u)) := by
  by_cases ht : 0 < t
  · obtain ⟨m₀, hm₀⟩ := hL_bdd
    obtain ⟨u₀, hu₀⟩ := hu
    refine ⟨u₀ + t * m₀, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [backwardLaxOleinik_of_pos ht]
    refine le_csInf (nonempty_laxOleinikActionSet L u t x) ?_
    rintro r ⟨γ, hγ, -, rfl⟩
    have hu_le : u₀ ≤ u (γ 0) := hu₀ (Set.mem_range_self _)
    have hint_le : t * m₀ ≤ ∫ s in (0 : ℝ)..t, L (γ s, deriv γ s) := by
      have hconst : ∫ _ in (0 : ℝ)..t, m₀ = t * m₀ := by simp
      rw [← hconst]
      exact intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
        (intervalIntegrable_lagrangian_of_isPiecewiseC1On hL_cont hγ) fun s _ ↦ hm₀ _ _
    linarith
  · rw [not_lt] at ht
    convert hu using 1
    ext r
    simp [backwardLaxOleinik_of_nonpos ht]

/-- **Monotonicity of the backward Lax–Oleinik operator.** If `u ≤ v` pointwise and `u` is bounded
below, then `backwardLaxOleinik L t u x ≤ backwardLaxOleinik L t v x`. -/
theorem backwardLaxOleinik_mono {L : E × E → ℝ} {u v : E → ℝ} (t : ℝ)
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q w : E, m₀ ≤ L (q, w))
    (hu : BddBelow (Set.range u)) (huv : u ≤ v) (x : E) :
    backwardLaxOleinik L t u x ≤ backwardLaxOleinik L t v x := by
  by_cases ht : 0 < t
  · rw [backwardLaxOleinik_of_pos ht, backwardLaxOleinik_of_pos ht]
    refine le_csInf (nonempty_laxOleinikActionSet L v t x) ?_
    rintro r ⟨γ, hγ, hγx, rfl⟩
    have hmem : u (γ 0) + ∫ s in (0 : ℝ)..t, L (γ s, deriv γ s) ∈ laxOleinikActionSet L u t x :=
      ⟨γ, hγ, hγx, rfl⟩
    have hle := csInf_le (bddBelow_laxOleinikActionSet hL_cont hL_bdd hu ht.le x) hmem
    have huv0 : u (γ 0) ≤ v (γ 0) := huv (γ 0)
    linarith
  · rw [not_lt] at ht
    rw [backwardLaxOleinik_of_nonpos ht, backwardLaxOleinik_of_nonpos ht]
    exact huv x

/-- **Additive-constant covariance.** Shifting `u` by a constant `k : ℝ` shifts
`backwardLaxOleinik L t u` by `k`. -/
theorem backwardLaxOleinik_add_const {L : E × E → ℝ} {u : E → ℝ} (t : ℝ)
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q w : E, m₀ ≤ L (q, w))
    (hu : BddBelow (Set.range u)) (k : ℝ) (x : E) :
    backwardLaxOleinik L t (fun y ↦ u y + k) x = backwardLaxOleinik L t u x + k := by
  by_cases ht : 0 < t
  · have huk : BddBelow (Set.range fun y ↦ u y + k) := by
      obtain ⟨u₀, hu₀⟩ := hu
      refine ⟨u₀ + k, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only
      linarith [hu₀ (Set.mem_range_self y)]
    apply le_antisymm
    · rw [backwardLaxOleinik_of_pos ht, backwardLaxOleinik_of_pos ht, ← sub_le_iff_le_add]
      refine le_csInf (nonempty_laxOleinikActionSet L u t x) ?_
      rintro r ⟨γ, hγ, hγx, rfl⟩
      have hmem : (u (γ 0) + k) + ∫ s in (0 : ℝ)..t, L (γ s, deriv γ s) ∈
          laxOleinikActionSet L (fun y ↦ u y + k) t x := ⟨γ, hγ, hγx, rfl⟩
      have hle := csInf_le (bddBelow_laxOleinikActionSet hL_cont hL_bdd huk ht.le x) hmem
      linarith
    · rw [backwardLaxOleinik_of_pos ht, backwardLaxOleinik_of_pos ht]
      refine le_csInf (nonempty_laxOleinikActionSet L (fun y ↦ u y + k) t x) ?_
      rintro r ⟨γ, hγ, hγx, rfl⟩
      have hmem : u (γ 0) + ∫ s in (0 : ℝ)..t, L (γ s, deriv γ s) ∈ laxOleinikActionSet L u t x :=
        ⟨γ, hγ, hγx, rfl⟩
      have hle := csInf_le (bddBelow_laxOleinikActionSet hL_cont hL_bdd hu ht.le x) hmem
      linarith
  · rw [not_lt] at ht
    simp [backwardLaxOleinik_of_nonpos ht]

/-- **Supremum-norm non-expansiveness.** If `|u y - v y| ≤ B` for all `y : E` with `u` bounded
below, then `|backwardLaxOleinik L t u x - backwardLaxOleinik L t v x| ≤ B`. -/
theorem abs_backwardLaxOleinik_sub_le {L : E × E → ℝ} {u v : E → ℝ} {t B : ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q w : E, m₀ ≤ L (q, w))
    (hu : BddBelow (Set.range u)) (huv : ∀ y : E, |u y - v y| ≤ B) (x : E) :
    |backwardLaxOleinik L t u x - backwardLaxOleinik L t v x| ≤ B := by
  have hv : BddBelow (Set.range v) := by
    obtain ⟨m_u, hm_u⟩ := hu
    refine ⟨m_u - B, ?_⟩
    rintro _ ⟨y, rfl⟩
    linarith [(abs_sub_le_iff.mp (huv y)).1, hm_u ⟨y, rfl⟩]
  rw [abs_sub_le_iff]
  constructor
  · have hle : u ≤ fun y ↦ v y + B := fun y ↦ by linarith [(abs_sub_le_iff.mp (huv y)).1]
    have hm := backwardLaxOleinik_mono t hL_cont hL_bdd hu hle x
    rw [backwardLaxOleinik_add_const t hL_cont hL_bdd hv B x] at hm
    linarith
  · have hle : v ≤ fun y ↦ u y + B := fun y ↦ by linarith [(abs_sub_le_iff.mp (huv y)).2]
    have hm := backwardLaxOleinik_mono t hL_cont hL_bdd hv hle x
    rw [backwardLaxOleinik_add_const t hL_cont hL_bdd hu B x] at hm
    linarith

/-- **Dynamic programming semigroup law.** For `0 ≤ s` and `0 ≤ t`,
`backwardLaxOleinik L (t + s) u x = backwardLaxOleinik L t (backwardLaxOleinik L s u) x`. -/
theorem backwardLaxOleinik_add {L : E × E → ℝ} {u : E → ℝ} {t s : ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q w : E, m₀ ≤ L (q, w))
    (hu : BddBelow (Set.range u)) (ht : 0 ≤ t) (hs : 0 ≤ s) (x : E) :
    backwardLaxOleinik L (t + s) u x = backwardLaxOleinik L t (backwardLaxOleinik L s u) x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  rcases hs.eq_or_lt with rfl | hs_pos
  · have hfun : backwardLaxOleinik L 0 u = u := funext fun y ↦ backwardLaxOleinik_zero L u y
    rw [add_zero, hfun]
  have hts_pos : 0 < t + s := add_pos ht_pos hs_pos
  have hws_bdd : BddBelow (Set.range (backwardLaxOleinik L s u)) :=
    bddBelow_range_backwardLaxOleinik s hL_cont hL_bdd hu
  apply le_antisymm
  · rw [backwardLaxOleinik_of_pos ht_pos]
    refine le_csInf (nonempty_laxOleinikActionSet L (backwardLaxOleinik L s u) t x) ?_
    rintro r₂ ⟨γ₂, hγ₂, hγ₂x, rfl⟩
    rw [← sub_le_iff_le_add, backwardLaxOleinik_of_pos hs_pos]
    refine le_csInf (nonempty_laxOleinikActionSet L u s (γ₂ 0)) ?_
    rintro r₁ ⟨γ₁, hγ₁, hγ₁s, rfl⟩
    set δ : ℝ → E := fun τ ↦ γ₂ (τ - s)
    have hδ : TauCeti.IsPiecewiseC1On δ s (t + s) := by
      have hsh := hγ₂.comp_add_const (-s)
      simpa only [δ, sub_eq_add_neg, zero_add, neg_neg, add_comm s t] using hsh
    have hagree : γ₁ s = δ s := by simp [δ, hγ₁s]
    set γ : ℝ → E := fun τ ↦ if τ ≤ s then γ₁ τ else δ τ
    have hγ : TauCeti.IsPiecewiseC1On γ 0 (t + s) :=
      hγ₁.if_le hδ hs_pos.le (by linarith) hagree
    have hγ_end : γ (t + s) = x := by
      have hnot : ¬ (t + s ≤ s) := by linarith
      simp [γ, hnot, δ, hγ₂x]
    have hγ_zero : γ 0 = γ₁ 0 := by simp [γ, hs_pos.le]
    have hs_mem : s ∈ uIcc 0 (t + s) := by
      rw [uIcc_of_le hts_pos.le]
      exact ⟨hs_pos.le, by linarith⟩
    have hint_split : ∫ τ in (0 : ℝ)..(t + s), L (γ τ, deriv γ τ) =
        (∫ τ in (0 : ℝ)..s, L (γ₁ τ, deriv γ₁ τ)) + ∫ τ in (0 : ℝ)..t, L (γ₂ τ, deriv γ₂ τ) := by
      have hint₁ : IntervalIntegrable (fun τ ↦ L (γ τ, deriv γ τ)) volume 0 s :=
        intervalIntegrable_lagrangian_of_isPiecewiseC1On hL_cont
          (hγ.mono (uIcc_subset_uIcc_left hs_mem))
      have hint₂ : IntervalIntegrable (fun τ ↦ L (γ τ, deriv γ τ)) volume s (t + s) :=
        intervalIntegrable_lagrangian_of_isPiecewiseC1On hL_cont
          (hγ.mono (uIcc_subset_uIcc_right hs_mem))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
      congr 1
      · refine intervalIntegral.integral_congr_ae ?_
        have hne_s : ∀ᵐ τ ∂volume, τ ≠ s := by simp [ae_iff]
        filter_upwards [hne_s] with τ hτs hτIoc
        rw [uIoc_of_le hs_pos.le] at hτIoc
        have hlt : τ < s := hτIoc.2.lt_of_ne hτs
        have hev : γ =ᶠ[𝓝 τ] γ₁ := by
          filter_upwards [gt_mem_nhds hlt] with τ' hτ'
          exact ite_eq_left hτ'.le
        rw [hev.self_of_nhds, hev.deriv_eq]
      · have heq₂ : ∫ τ in s..(t + s), L (γ τ, deriv γ τ) =
            ∫ τ in s..(t + s), L (γ₂ (τ - s), deriv γ₂ (τ - s)) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with τ hτIoc
          rw [uIoc_of_le (by linarith : s ≤ t + s)] at hτIoc
          have hgt : s < τ := hτIoc.1
          have hev : γ =ᶠ[𝓝 τ] δ := by
            filter_upwards [lt_mem_nhds hgt] with τ' hτ'
            exact ite_eq_right (not_le.mpr hτ')
          rw [hev.self_of_nhds, hev.deriv_eq]
          simp [δ, deriv_comp_sub_const]
        rw [heq₂, intervalIntegral.integral_comp_sub_right (fun τ ↦ L (γ₂ τ, deriv γ₂ τ)) s]
        simp
    rw [backwardLaxOleinik_of_pos hts_pos]
    have hmem : u (γ 0) + ∫ τ in (0 : ℝ)..(t + s), L (γ τ, deriv γ τ) ∈
        laxOleinikActionSet L u (t + s) x := ⟨γ, hγ, hγ_end, rfl⟩
    have hle := csInf_le (bddBelow_laxOleinikActionSet hL_cont hL_bdd hu hts_pos.le x) hmem
    rw [hγ_zero, hint_split] at hle
    linarith
  · rw [backwardLaxOleinik_of_pos hts_pos]
    refine le_csInf (nonempty_laxOleinikActionSet L u (t + s) x) ?_
    rintro r ⟨γ, hγ, hγx, rfl⟩
    have hs_mem : s ∈ uIcc 0 (t + s) := by
      rw [uIcc_of_le hts_pos.le]
      exact ⟨hs_pos.le, by linarith⟩
    have hγ₁ : TauCeti.IsPiecewiseC1On γ 0 s := hγ.mono (uIcc_subset_uIcc_left hs_mem)
    have hγ_tail : TauCeti.IsPiecewiseC1On γ s (t + s) := hγ.mono (uIcc_subset_uIcc_right hs_mem)
    set γ₂ : ℝ → E := fun τ ↦ γ (τ + s)
    have hγ₂ : TauCeti.IsPiecewiseC1On γ₂ 0 t := by
      simpa only [γ₂, sub_self, add_sub_cancel_right] using hγ_tail.comp_add_const s
    have hγ₂_end : γ₂ t = x := by simp [γ₂, hγx]
    have hs_le : backwardLaxOleinik L s u (γ s) ≤
        u (γ 0) + ∫ τ in (0 : ℝ)..s, L (γ τ, deriv γ τ) := by
      rw [backwardLaxOleinik_of_pos hs_pos]
      exact csInf_le (bddBelow_laxOleinikActionSet hL_cont hL_bdd hu hs_pos.le (γ s))
        ⟨γ, hγ₁, rfl, rfl⟩
    have ht_le : backwardLaxOleinik L t (backwardLaxOleinik L s u) x ≤
        backwardLaxOleinik L s u (γ₂ 0) + ∫ τ in (0 : ℝ)..t, L (γ₂ τ, deriv γ₂ τ) := by
      rw [backwardLaxOleinik_of_pos ht_pos]
      exact csInf_le (bddBelow_laxOleinikActionSet hL_cont hL_bdd hws_bdd ht_pos.le x)
        ⟨γ₂, hγ₂, hγ₂_end, rfl⟩
    have hint₂_eq : ∫ τ in (0 : ℝ)..t, L (γ₂ τ, deriv γ₂ τ) =
        ∫ τ in s..(t + s), L (γ τ, deriv γ τ) := by
      have hderiv : ∀ τ : ℝ, deriv γ₂ τ = deriv γ (τ + s) := fun τ ↦ deriv_comp_add_const γ s τ
      simp_rw [hderiv]
      dsimp only [γ₂]
      rw [intervalIntegral.integral_comp_add_right (fun τ ↦ L (γ τ, deriv γ τ)) s, zero_add,
        add_comm t s]
    have hint_adj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_lagrangian_of_isPiecewiseC1On hL_cont hγ₁)
      (intervalIntegrable_lagrangian_of_isPiecewiseC1On hL_cont hγ_tail)
    have hγ₂0 : γ₂ 0 = γ s := zero_add s ▸ rfl
    rw [hγ₂0, hint₂_eq] at ht_le
    linarith

end LaxOleinikSemigroup

section PeriodicTorus

/-- Coordinatewise `ℤ`-periodicity on `ι → ℝ`: `f (fun i ↦ x i + z i) = f x` for all `x : ι → ℝ`
and `z : ι → ℤ`. -/
def IsZPeriodic {ι α : Type*} (f : (ι → ℝ) → α) : Prop :=
  ∀ (x : ι → ℝ) (z : ι → ℤ), f (fun i ↦ x i + z i) = f x

/-- Definitional equality for `IsZPeriodic`. -/
lemma isZPeriodic_def {ι α : Type*} (f : (ι → ℝ) → α) :
    IsZPeriodic f = ∀ (x : ι → ℝ) (z : ι → ℤ), f (fun i ↦ x i + z i) = f x :=
  rfl

/-- Unfolding characterization of `Dynamics.IsZPeriodic`. -/
@[simp, grind =]
lemma isZPeriodic_iff {ι α : Type*} {f : (ι → ℝ) → α} :
    IsZPeriodic f ↔ ∀ (x : ι → ℝ) (z : ι → ℤ), f (fun i ↦ x i + z i) = f x :=
  Iff.rfl

/-- Positive non-constant witness for `Dynamics.IsZPeriodic`: taking the fractional part of any
coordinate `i : ι` is `ℤ`-periodic on `ι → ℝ`. -/
theorem isZPeriodic_fract_eval {ι : Type*} (i : ι) :
    IsZPeriodic (fun x : ι → ℝ ↦ Int.fract (x i)) := fun x z ↦ by
  dsimp only
  rw [Int.fract, Int.fract, Int.floor_add_intCast]
  push_cast
  ring

/-- Negative witness for `Dynamics.IsZPeriodic`: evaluating any coordinate `i : ι` is not
`ℤ`-periodic on `ι → ℝ`. -/
theorem not_isZPeriodic_eval {ι : Type*} (i : ι) :
    ¬ IsZPeriodic (fun x : ι → ℝ ↦ x i) := by
  intro h
  have h0 := h 0 (fun _ ↦ 1)
  simp at h0

/-- On any nonempty index type `ι` (so `ι → ℝ` is nontrivial), there exist both a non-constant
`ℤ`-periodic function and a continuous function that is not `ℤ`-periodic. -/
theorem exists_isZPeriodic_and_not {ι : Type*} [Nonempty ι] :
    ∃ f₁ f₂ : (ι → ℝ) → ℝ, IsZPeriodic f₁ ∧ ¬ IsZPeriodic f₂ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨fun x ↦ Int.fract (x i), fun x ↦ x i, isZPeriodic_fract_eval i, not_isZPeriodic_eval i⟩

/-- Lower boundedness of `y ↦ θ * w y` for `w : lp (fun _ : α ↦ ℝ) ∞` and `0 ≤ θ`. -/
private lemma bddBelow_range_mul_lp {α : Type*} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (w : lp (fun _ : α ↦ ℝ) ∞) :
    BddBelow (Set.range fun y ↦ θ * w y) := by
  refine ⟨-(θ * ‖w‖), ?_⟩
  rintro _ ⟨y, rfl⟩
  have hy : |w y| ≤ ‖w‖ := by
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero w y
  apply neg_le_of_abs_le
  rw [abs_mul, abs_of_nonneg hθ0]
  exact mul_le_mul_of_nonneg_left hy hθ0

section FintypeTorus

variable {ι : Type*} [Fintype ι]

/-- Translation equivariance of `backwardLaxOleinik` under integer lattice shifts when `L` is
`ℤ`-periodic in the configuration variable. -/
theorem backwardLaxOleinik_comp_add_int {L : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    (hL_per : ∀ v : ι → ℝ, IsZPeriodic (fun q ↦ L (q, v)))
    (u : (ι → ℝ) → ℝ) (t : ℝ) (x : ι → ℝ) (z : ι → ℤ) :
    backwardLaxOleinik L t (fun y ↦ u (fun i ↦ y i + z i)) x =
      backwardLaxOleinik L t u (fun i ↦ x i + z i) := by
  by_cases ht : 0 < t
  · rw [backwardLaxOleinik_of_pos ht, backwardLaxOleinik_of_pos ht]
    congr 1
    ext r
    constructor
    · rintro ⟨γ, hγ, hγx, rfl⟩
      set c : ι → ℝ := fun i ↦ (z i : ℝ)
      set γ' : ℝ → (ι → ℝ) := fun s ↦ γ s + c
      refine ⟨γ', hγ.add (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const), ?_, ?_⟩
      · ext i
        simp [γ', c, hγx]
      · have h0 : u (γ' 0) = u (fun i ↦ γ 0 i + z i) := rfl
        have hL_eq : ∀ s : ℝ, L (γ' s, deriv γ' s) = L (γ s, deriv γ s) := fun s ↦ by
          have hd : deriv γ' s = deriv γ s := deriv_add_const c
          rw [hd]
          exact hL_per (deriv γ s) (γ s) z
        simp_rw [h0, hL_eq]
    · rintro ⟨γ, hγ, hγx, rfl⟩
      set c : ι → ℝ := fun i ↦ (z i : ℝ)
      set γ' : ℝ → (ι → ℝ) := fun s ↦ γ s - c
      refine ⟨γ', hγ.sub (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const), ?_, ?_⟩
      · ext i
        have hi := congr_fun hγx i
        simp only [γ', Pi.sub_apply, c]
        linarith
      · have h0 : (fun i ↦ γ' 0 i + (z i : ℝ)) = γ 0 := by
          ext i
          simp [γ', c]
        have hL_eq : ∀ s : ℝ, L (γ' s, deriv γ' s) = L (γ s, deriv γ s) := fun s ↦ by
          have hd : deriv γ' s = deriv γ s := by
            simpa only [γ', sub_eq_add_neg] using deriv_add_const (-c)
          rw [hd]
          have hsh := hL_per (deriv γ s) (γ' s) z
          have hγ_eq : (fun i ↦ γ' s i + (z i : ℝ)) = γ s := by
            ext i
            simp [γ', c]
          rw [hγ_eq] at hsh
          exact hsh.symm
        simp_rw [h0, hL_eq]
  · rw [not_lt] at ht
    rw [backwardLaxOleinik_of_nonpos ht, backwardLaxOleinik_of_nonpos ht]

/-- If `L` is `ℤ`-periodic in position and `u` is `ℤ`-periodic, then `backwardLaxOleinik L t u` is
`ℤ`-periodic. -/
theorem IsZPeriodic.backwardLaxOleinik {L : ((ι → ℝ) × (ι → ℝ)) → ℝ} {u : (ι → ℝ) → ℝ}
    (hL_per : ∀ v : ι → ℝ, IsZPeriodic (fun q ↦ L (q, v))) (hu : IsZPeriodic u) (t : ℝ) :
    IsZPeriodic (Dynamics.backwardLaxOleinik L t u) := fun x z ↦ by
  rw [← backwardLaxOleinik_comp_add_int hL_per u t x z]
  have hu_eq : (fun y : ι → ℝ ↦ u (fun i ↦ y i + z i)) = u := funext fun y ↦ hu y z
  rw [hu_eq]

/-- On a finite-dimensional torus cover `ι → ℝ`, a continuous position-`ℤ`-periodic Lagrangian is
uniformly bounded above on bounded-velocity strips `‖v‖ ≤ R`. -/
private lemma exists_upper_bound_on_ball_of_isZPeriodic {L : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    (hL_cont : Continuous L) (hL_per : ∀ v : ι → ℝ, IsZPeriodic (fun q ↦ L (q, v)))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ (q v : ι → ℝ), ‖v‖ ≤ R → L (q, v) ≤ M := by
  set Q : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1
  set B : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Icc (-R) R
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hQB_nonempty : (Q ×ˢ B).Nonempty :=
    ⟨(0, 0), fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ ⟨neg_nonpos.mpr hR, hR⟩⟩
  obtain ⟨z₀, -, hz₀⟩ := (hQ_comp.prod hB_comp).exists_isMaxOn hQB_nonempty hL_cont.continuousOn
  refine ⟨L z₀, fun q v hv ↦ ?_⟩
  set z : ι → ℤ := fun i ↦ ⌊q i⌋
  set q₀ : ι → ℝ := fun i ↦ q i - z i
  have hq₀ : q₀ ∈ Q := fun i _ ↦ ⟨sub_nonneg.mpr (Int.floor_le (q i)),
    by linarith [Int.lt_floor_add_one (q i)]⟩
  have hvB : v ∈ B := by
    intro i _
    have hi : ‖v i‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mp hv i
    rw [Real.norm_eq_abs] at hi
    exact abs_le.mp hi
  have hq_eq : q = fun i ↦ q₀ i + z i := by
    ext i
    simp [q₀]
  rw [hq_eq]
  exact (hL_per v q₀ z).trans_le (hz₀ ⟨hq₀, hvB⟩)

/-- **Uniform unit-time oscillation bound.** For a continuous, bounded-below, position-`ℤ`-periodic
Lagrangian `L` on `ι → ℝ`, there exists `C_osc ≥ 0` depending only on `L` such that for every
`ℤ`-periodic bounded-below `u`, every `t ≥ 1`, and all `x, y : ι → ℝ`,
`|backwardLaxOleinik L t u y - backwardLaxOleinik L t u x| ≤ C_osc`. -/
theorem exists_oscillation_bound_backwardLaxOleinik {L : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : ι → ℝ, m₀ ≤ L (q, v))
    (hL_per : ∀ v : ι → ℝ, IsZPeriodic (fun q ↦ L (q, v))) :
    ∃ C_osc : ℝ, 0 ≤ C_osc ∧
      ∀ (u : (ι → ℝ) → ℝ), IsZPeriodic u → BddBelow (Set.range u) →
        ∀ t : ℝ, 1 ≤ t → ∀ x y : ι → ℝ,
          |backwardLaxOleinik L t u y - backwardLaxOleinik L t u x| ≤ C_osc := by
  obtain ⟨M, hM⟩ := exists_upper_bound_on_ball_of_isZPeriodic hL_cont hL_per zero_le_one
  obtain ⟨m₀, hm₀⟩ := hL_bdd
  have hmM : m₀ ≤ M := (hm₀ 0 0).trans (hM 0 0 (by simp))
  refine ⟨M - m₀, sub_nonneg.mpr hmM, fun u hu_per hu_bdd t ht ↦ ?_⟩
  have hstep : ∀ (w : (ι → ℝ) → ℝ), IsZPeriodic w → BddBelow (Set.range w) →
      ∀ x y : ι → ℝ, backwardLaxOleinik L 1 w y - backwardLaxOleinik L 1 w x ≤ M - m₀ := by
    intro w hw_per hw_bdd x y
    rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
    nth_rw 2 [backwardLaxOleinik_of_pos one_pos]
    refine le_csInf (nonempty_laxOleinikActionSet L w 1 x) ?_
    rintro r ⟨γ, hγ, -, rfl⟩
    set z : ι → ℤ := fun i ↦ ⌊y i - γ 0 i⌋
    set q₀ : ι → ℝ := fun i ↦ γ 0 i + z i
    have hnorm : ‖y - q₀‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      simp only [q₀, z]
      exact ⟨by linarith [Int.floor_le (y i - γ 0 i)],
        by linarith [Int.lt_floor_add_one (y i - γ 0 i)]⟩
    set σ : ℝ → (ι → ℝ) := fun s ↦ q₀ + s • (y - q₀)
    have hσ_diff : ContDiff ℝ 1 σ :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hσ_pw : TauCeti.IsPiecewiseC1On σ 0 1 :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn hσ_diff.contDiffOn
    have hσ_end : σ 1 = y := by simp [σ]
    have hσ_zero : w (σ 0) = w (γ 0) := by
      have h0 : σ 0 = q₀ := by simp [σ]
      rw [h0]
      exact hw_per (γ 0) z
    have hσ_deriv : ∀ s : ℝ, deriv σ s = y - q₀ := fun s ↦ by
      have hd : HasDerivAt σ (y - q₀) s := by
        simpa only [σ, id_eq, one_smul] using ((hasDerivAt_id s).smul_const (y - q₀)).const_add q₀
      exact hd.deriv
    have hy_le : backwardLaxOleinik L 1 w y ≤
        w (σ 0) + ∫ s in (0 : ℝ)..1, L (σ s, deriv σ s) := by
      rw [backwardLaxOleinik_of_pos one_pos]
      exact csInf_le (bddBelow_laxOleinikActionSet hL_cont ⟨m₀, hm₀⟩ hw_bdd zero_le_one y)
        ⟨σ, hσ_pw, hσ_end, rfl⟩
    have hint_upper : ∫ s in (0 : ℝ)..1, L (σ s, deriv σ s) ≤ M := by
      have hconst : ∫ _ in (0 : ℝ)..1, M = M := by simp
      rw [← hconst]
      refine intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_lagrangian_of_isPiecewiseC1On hL_cont hσ_pw)
        intervalIntegrable_const fun s _ ↦ ?_
      rw [hσ_deriv s]
      exact hM (σ s) (y - q₀) hnorm
    have hint_lower : m₀ ≤ ∫ s in (0 : ℝ)..1, L (γ s, deriv γ s) := by
      have hconst : ∫ _ in (0 : ℝ)..1, m₀ = m₀ := by simp
      rw [← hconst]
      exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (intervalIntegrable_lagrangian_of_isPiecewiseC1On hL_cont hγ) fun s _ ↦ hm₀ _ _
    linarith
  intro x y
  set w : (ι → ℝ) → ℝ := backwardLaxOleinik L (t - 1) u
  have hts : t = 1 + (t - 1) := by ring
  have ht1 : 0 ≤ t - 1 := by linarith
  have hw_per : IsZPeriodic w := hu_per.backwardLaxOleinik hL_per (t - 1)
  have hw_bdd : BddBelow (Set.range w) :=
    bddBelow_range_backwardLaxOleinik (t - 1) hL_cont ⟨m₀, hm₀⟩ hu_bdd
  have heq_x : backwardLaxOleinik L t u x = backwardLaxOleinik L 1 w x := by
    rw [hts]
    exact backwardLaxOleinik_add hL_cont ⟨m₀, hm₀⟩ hu_bdd zero_le_one ht1 x
  have heq_y : backwardLaxOleinik L t u y = backwardLaxOleinik L 1 w y := by
    rw [hts]
    exact backwardLaxOleinik_add hL_cont ⟨m₀, hm₀⟩ hu_bdd zero_le_one ht1 y
  rw [heq_x, heq_y, abs_sub_le_iff]
  exact ⟨hstep w hw_per hw_bdd x y, hstep w hw_per hw_bdd y x⟩

/-- Boundedness (`Memℓp · ∞`) of the discounted Lax–Oleinik image `backwardLaxOleinik L δ (θ * w)`
for `w ∈ lp (fun _ : ι → ℝ ↦ ℝ) ∞`. -/
theorem memℓp_discounted_backwardLaxOleinik {L : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : ι → ℝ, m₀ ≤ L (q, v))
    (hL_per : ∀ v : ι → ℝ, IsZPeriodic (fun q ↦ L (q, v)))
    (δ θ : ℝ) (w : lp (fun _ : ι → ℝ ↦ ℝ) ∞) :
    Memℓp (backwardLaxOleinik L δ (fun y ↦ θ * w y)) ∞ := by
  rw [memℓp_infty_iff]
  have hw_bound : ∀ y : ι → ℝ, |θ * w y| ≤ |θ| * ‖w‖ := fun y ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero w y)
      (abs_nonneg θ)
  by_cases hδ : 0 < δ
  · obtain ⟨M, hM⟩ := exists_upper_bound_on_ball_of_isZPeriodic hL_cont hL_per (le_refl (0 : ℝ))
    obtain ⟨m₀, hm₀⟩ := hL_bdd
    have hθw_bdd : BddBelow (Set.range fun y ↦ θ * w y) :=
      ⟨-(|θ| * ‖w‖), by rintro _ ⟨y, rfl⟩; exact neg_le_of_abs_le (hw_bound y)⟩
    refine ⟨|θ| * ‖w‖ + δ * max |M| |m₀|, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_le]
    have hup : backwardLaxOleinik L δ (fun y ↦ θ * w y) x ≤
        |θ| * ‖w‖ + δ * max |M| |m₀| := by
      have h1 := backwardLaxOleinik_le_add_mul_zero hL_cont ⟨m₀, hm₀⟩ hθw_bdd hδ.le x
      have hL0 : L (x, 0) ≤ max |M| |m₀| :=
        (hM x 0 (by simp)).trans ((le_abs_self M).trans (le_max_left _ _))
      have hmul : δ * L (x, 0) ≤ δ * max |M| |m₀| := mul_le_mul_of_nonneg_left hL0 hδ.le
      have hwx : θ * w x ≤ |θ| * ‖w‖ := le_of_abs_le (hw_bound x)
      linarith
    have hlow : -(|θ| * ‖w‖ + δ * max |M| |m₀|) ≤
        backwardLaxOleinik L δ (fun y ↦ θ * w y) x := by
      rw [backwardLaxOleinik_of_pos hδ]
      refine le_csInf (nonempty_laxOleinikActionSet L (fun y ↦ θ * w y) δ x) ?_
      rintro r ⟨γ, hγ, -, rfl⟩
      have hw0 : -(|θ| * ‖w‖) ≤ θ * w (γ 0) := neg_le_of_abs_le (hw_bound (γ 0))
      have hint : δ * m₀ ≤ ∫ s in (0 : ℝ)..δ, L (γ s, deriv γ s) := by
        have hconst : ∫ _ in (0 : ℝ)..δ, m₀ = δ * m₀ := by simp
        rw [← hconst]
        exact intervalIntegral.integral_mono_on hδ.le intervalIntegrable_const
          (intervalIntegrable_lagrangian_of_isPiecewiseC1On hL_cont hγ) fun s _ ↦ hm₀ _ _
      have hm₀_ge : -max |M| |m₀| ≤ m₀ := by
        have h1 : -|m₀| ≤ m₀ := neg_abs_le m₀
        have h2 : -max |M| |m₀| ≤ -|m₀| := neg_le_neg (le_max_right |M| |m₀|)
        linarith
      have hmul : -(δ * max |M| |m₀|) ≤ δ * m₀ := by
        have := mul_le_mul_of_nonneg_left hm₀_ge hδ.le
        linarith
      linarith
    exact ⟨hlow, hup⟩
  · rw [not_lt] at hδ
    refine ⟨|θ| * ‖w‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [backwardLaxOleinik_of_nonpos hδ, Real.norm_eq_abs]
    exact hw_bound x

/-- **Discounted backward Lax–Oleinik operator** on the Banach space `lp (fun _ : ι → ℝ ↦ ℝ) ∞`
of bounded real-valued functions on `ι → ℝ`, sending `w` to `backwardLaxOleinik L δ (θ * w)`. -/
noncomputable def discountedLaxOleinikLp {L : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : ι → ℝ, m₀ ≤ L (q, v))
    (hL_per : ∀ v : ι → ℝ, IsZPeriodic (fun q ↦ L (q, v))) (δ θ : ℝ)
    (w : lp (fun _ : ι → ℝ ↦ ℝ) ∞) : lp (fun _ : ι → ℝ ↦ ℝ) ∞ :=
  ⟨backwardLaxOleinik L δ (fun y ↦ θ * w y),
    memℓp_discounted_backwardLaxOleinik hL_cont hL_bdd hL_per δ θ w⟩

/-- Definitional equality for `discountedLaxOleinikLp`. -/
lemma discountedLaxOleinikLp_def {L : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : ι → ℝ, m₀ ≤ L (q, v))
    (hL_per : ∀ v : ι → ℝ, IsZPeriodic (fun q ↦ L (q, v))) (δ θ : ℝ)
    (w : lp (fun _ : ι → ℝ ↦ ℝ) ∞) :
    discountedLaxOleinikLp hL_cont hL_bdd hL_per δ θ w =
      ⟨backwardLaxOleinik L δ (fun y ↦ θ * w y),
        memℓp_discounted_backwardLaxOleinik hL_cont hL_bdd hL_per δ θ w⟩ :=
  rfl

/-- Pointwise evaluation of `Dynamics.discountedLaxOleinikLp`. -/
@[simp, grind =]
lemma discountedLaxOleinikLp_apply {L : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : ι → ℝ, m₀ ≤ L (q, v))
    (hL_per : ∀ v : ι → ℝ, IsZPeriodic (fun q ↦ L (q, v))) (δ θ : ℝ)
    (w : lp (fun _ : ι → ℝ ↦ ℝ) ∞) (x : ι → ℝ) :
    discountedLaxOleinikLp hL_cont hL_bdd hL_per δ θ w x =
      backwardLaxOleinik L δ (fun y ↦ θ * w y) x :=
  rfl

/-- For `0 ≤ θ < 1`, the discounted Lax–Oleinik operator on `lp (fun _ : ι → ℝ ↦ ℝ) ∞` is a
Banach `θ`-contraction (`ContractingWith ⟨θ, hθ0⟩`). -/
theorem contractingWith_discountedLaxOleinikLp {L : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : ι → ℝ, m₀ ≤ L (q, v))
    (hL_per : ∀ v : ι → ℝ, IsZPeriodic (fun q ↦ L (q, v)))
    (δ : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ContractingWith ⟨θ, hθ0⟩ (discountedLaxOleinikLp hL_cont hL_bdd hL_per δ θ) := by
  refine ⟨Nonneg.mk_lt_mk.mpr hθ1, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (mul_nonneg hθ0 (norm_nonneg _)) fun x ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, discountedLaxOleinikLp_apply,
    discountedLaxOleinikLp_apply]
  refine abs_backwardLaxOleinik_sub_le hL_cont hL_bdd
    (bddBelow_range_mul_lp hθ0 w₁) (fun y ↦ ?_) x
  have hy : |w₁ y - w₂ y| ≤ ‖w₁ - w₂‖ := by
    simpa only [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (w₁ - w₂) y
  calc
    |θ * w₁ y - θ * w₂ y| = θ * |w₁ y - w₂ y| := by rw [← mul_sub, abs_mul, abs_of_nonneg hθ0]
    _ ≤ θ * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_left hy hθ0

/-- **Discounted Lax–Oleinik contraction fixed point.** For any step `δ : ℝ` and discount
`0 < θ < 1`, there exists a bounded `ℤ`-periodic function `w : (ι → ℝ) → ℝ` solving
`∀ x, backwardLaxOleinik L δ (fun y ↦ θ * w y) x = w x`, unique among all bounded functions on
`ι → ℝ`. -/
theorem existsUnique_bounded_fixedPt_discountedLaxOleinik {L : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : ι → ℝ, m₀ ≤ L (q, v))
    (hL_per : ∀ v : ι → ℝ, IsZPeriodic (fun q ↦ L (q, v)))
    (δ : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ w : (ι → ℝ) → ℝ,
      (∃ B : ℝ, ∀ x : ι → ℝ, |w x| ≤ B) ∧
        (∀ x : ι → ℝ, backwardLaxOleinik L δ (fun y ↦ θ * w y) x = w x) ∧
        IsZPeriodic w ∧
        ∀ w' : (ι → ℝ) → ℝ, (∃ B : ℝ, ∀ x : ι → ℝ, |w' x| ≤ B) →
          (∀ x : ι → ℝ, backwardLaxOleinik L δ (fun y ↦ θ * w' y) x = w' x) → w' = w := by
  set T := discountedLaxOleinikLp hL_cont hL_bdd hL_per δ θ
  have hcontr := contractingWith_discountedLaxOleinikLp hL_cont hL_bdd hL_per δ hθ0.le hθ1
  set w₀ : lp (fun _ : ι → ℝ ↦ ℝ) ∞ := ContractingWith.fixedPoint T hcontr
  have hw₀_fp : Function.IsFixedPt T w₀ := ContractingWith.fixedPoint_isFixedPt hcontr
  have hw₀_eq : ∀ x : ι → ℝ, backwardLaxOleinik L δ (fun y ↦ θ * w₀ y) x = w₀ x := fun x ↦ by
    simpa only [T, discountedLaxOleinikLp_apply] using congr_arg (fun f : lp _ ∞ ↦ f x) hw₀_fp
  have hw₀_bdd : ∀ x : ι → ℝ, |w₀ x| ≤ ‖w₀‖ := fun x ↦ by
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero w₀ x
  have huniq : ∀ w' : (ι → ℝ) → ℝ, (∃ B : ℝ, ∀ x : ι → ℝ, |w' x| ≤ B) →
      (∀ x : ι → ℝ, backwardLaxOleinik L δ (fun y ↦ θ * w' y) x = w' x) → w' = w₀ := by
    rintro w' ⟨B, hB⟩ hfp'
    have hmem : Memℓp w' ∞ :=
      memℓp_infty ⟨B, by rintro _ ⟨x, rfl⟩; simpa [Real.norm_eq_abs] using hB x⟩
    set wLp : lp (fun _ : ι → ℝ ↦ ℝ) ∞ := ⟨w', hmem⟩
    have hwLp_fp : Function.IsFixedPt T wLp := by
      ext x
      exact hfp' x
    have heq := hcontr.fixedPoint_unique hwLp_fp
    exact congr_arg (fun f : lp _ ∞ ↦ (f : (ι → ℝ) → ℝ)) heq
  have hw₀_per : IsZPeriodic w₀ := fun x z ↦ by
    set wz : (ι → ℝ) → ℝ := fun y ↦ w₀ (fun i ↦ y i + z i)
    have hwz_bdd : ∃ B : ℝ, ∀ y : ι → ℝ, |wz y| ≤ B := ⟨‖w₀‖, fun y ↦ hw₀_bdd _⟩
    have hwz_fp : ∀ y : ι → ℝ, backwardLaxOleinik L δ (fun q ↦ θ * wz q) y = wz y := fun y ↦ by
      have hsh := backwardLaxOleinik_comp_add_int hL_per (fun q ↦ θ * w₀ q) δ y z
      simpa only [wz] using hsh.trans (hw₀_eq _)
    exact congr_fun (huniq wz hwz_bdd hwz_fp) x
  exact ⟨w₀, ⟨‖w₀‖, hw₀_bdd⟩, hw₀_eq, hw₀_per, huniq⟩

end FintypeTorus

end PeriodicTorus

end Dynamics
