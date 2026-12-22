/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.SqrtDissipation
import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Hilbert-Space Absolutely Continuous Curves and Norm-Difference Calculus

This module develops infinite-dimensional Hilbert-space calculus for Bochner-integral absolutely
continuous curves (`ODE.IsAbsolutelyContinuousOn`), without any finite-dimensionality or
separability hypotheses on the target space `E`:

1. **Bochner absolute continuity of Hilbert-valued Lipschitz curves**:
   every `LipschitzOnWith K γ (Set.Icc a b)` (`a ≤ b`) into a real Hilbert space admits an
   interval-integrable velocity `v` with `HasDerivAt γ (v t) t` and `‖v t‖ ≤ K` almost everywhere
   on `Set.Icc a b`, obtained by extracting a weak-$^*$ $L^\infty$ limit of clamped forward
   difference quotients (`ODE.lipschitzOnWith_isAbsolutelyContinuousOn_hilbert`,
   `ODE.isAbsolutelyContinuousOn_of_lipschitzOnWith_hilbert`).
2. **Monotone absolutely continuous reparametrization and null-set pullback**:
   precomposition with a monotone `AbsolutelyContinuousOnInterval` time change `θ` preserves
   `ODE.IsAbsolutelyContinuousOn` with explicit velocity `t ↦ deriv θ t • v (θ t)`, pulls back
   almost-everywhere predicates under `0 < deriv θ t` almost everywhere via the weighted pushforward
   measure, and obeys the almost-everywhere chain rule
   (`ODE.isAbsolutelyContinuousOn_comp_monotoneOn_of_integral`,
   `ODE.isAbsolutelyContinuousOn_comp_monotoneOn`, `ODE.ae_pos_deriv_imp_comp_of_monotoneOn`,
   `ODE.ae_comp_of_ae_deriv_pos_monotoneOn`, `ODE.ae_hasDerivAt_comp_of_ae_deriv_pos_monotoneOn`,
   `ODE.ae_deriv_comp_of_ae_deriv_pos_monotoneOn`).
3. **Metric--Bochner equivalence in arbitrary real Hilbert spaces**:
   total-variation arc-length reparametrization yields the full equivalence between
   `ODE.IsAbsolutelyContinuousOn` and `AbsolutelyContinuousOnInterval` on `[a, b]` (`a ≤ b`),
   together with Hilbert-valued Lipschitz post-composition
   (`ODE.IsAbsolutelyContinuousOn.congr`,
   `ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval_hilbert`,
   `ODE.isAbsolutelyContinuousOn_iff_absolutelyContinuousOnInterval_hilbert`,
   `ODE.isAbsolutelyContinuousOn_comp_lipschitz_hilbert`).
4. **Norm-difference absolute continuity and derivative comparison**:
   for Bochner absolutely continuous curves `w₁, w₂`, the norm difference `t ↦ ‖w₁ t - w₂ t‖` is
   Bochner absolutely continuous and satisfies the sharp almost-everywhere quadratic-to-norm
   derivative comparison inequality across both nonvanishing and zero-crossing instants
   (`ODE.isAbsolutelyContinuousOn_norm`, `ODE.isAbsolutelyContinuousOn_norm_sub_hilbert`,
   `ODE.ae_deriv_norm_sub_le_of_half_norm_sq_deriv_le`,
   `ODE.ae_deriv_norm_sub_le_of_inner_sub_le`).
5. **Infinite-dimensional witnesses and sharpness counterexamples**:
   an explicit $2$-Lipschitz curve in the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`,
   a non-differentiable zero-crossing curve `t ↦ |t - 1 / 2|`, and sharpness counterexamples for
   almost-everywhere positive speed in monotone pullback and nonnegativity of the forcing bound
   (`ODE.hilbert_ac_infinite_dim_witness`, `ODE.norm_sub_zero_crossing_witness`,
   `ODE.ae_comp_monotoneOn_deriv_pos_sharpness`, `ODE.ae_deriv_norm_sub_le_beta_nonneg_sharpness`).

## Main declarations

- `ODE.lipschitzOnWith_isAbsolutelyContinuousOn_hilbert`,
  `ODE.isAbsolutelyContinuousOn_of_lipschitzOnWith_hilbert`: Bochner absolute continuity and a.e.
  derivative bound for Hilbert-valued Lipschitz curves.
- `ODE.isAbsolutelyContinuousOn_comp_monotoneOn_of_integral`,
  `ODE.isAbsolutelyContinuousOn_comp_monotoneOn`, `ODE.ae_pos_deriv_imp_comp_of_monotoneOn`,
  `ODE.ae_comp_of_ae_deriv_pos_monotoneOn`, `ODE.ae_hasDerivAt_comp_of_ae_deriv_pos_monotoneOn`,
  `ODE.ae_deriv_comp_of_ae_deriv_pos_monotoneOn`: monotone AC reparametrization and a.e. chain
  rule.
- `ODE.IsAbsolutelyContinuousOn.congr`,
  `ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval_hilbert`,
  `ODE.isAbsolutelyContinuousOn_iff_absolutelyContinuousOnInterval_hilbert`,
  `ODE.isAbsolutelyContinuousOn_comp_lipschitz_hilbert`: full metric--Bochner equivalence and
  Lipschitz post-composition in real Hilbert spaces.
- `ODE.isAbsolutelyContinuousOn_norm`, `ODE.isAbsolutelyContinuousOn_norm_sub_hilbert`,
  `ODE.ae_deriv_norm_sub_le_of_half_norm_sq_deriv_le`,
  `ODE.ae_deriv_norm_sub_le_of_inner_sub_le`: norm-difference absolute continuity and derivative
  comparison.
- `ODE.hilbert_ac_infinite_dim_witness`, `ODE.norm_sub_zero_crossing_witness`,
  `ODE.ae_comp_monotoneOn_deriv_pos_sharpness`, `ODE.ae_deriv_norm_sub_le_beta_nonneg_sharpness`:
  infinite-dimensional and sharpness witnesses.

## References

* Emilio Vilches, *Well-posedness for integro-differential sweeping processes of Volterra type*,
  arXiv:2404.07279 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace lp NNReal

namespace ODE

/-! ### 1. Bochner Absolute Continuity of Hilbert-Valued Lipschitz Curves -/

section HilbertLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Helper: right-averaged Bochner integral `(n + 1) • ∫ u in x..(x + (n + 1)⁻¹), γ u` converges
to `γ x` for a curve continuous on `[a, b]` whenever `x ∈ [a, b)` (`x < b`). -/
private lemma tendsto_nat_succ_smul_integral_right {γ : ℝ → E} {a b x : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hx : x ∈ Icc a b) (hxb : x < b) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) • ∫ u in x..(x + ((n : ℝ) + 1)⁻¹), γ u)
      atTop (𝓝 (γ x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hγ x hx) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ (sub_pos.mpr hxb))
  refine ⟨N, fun n hn ↦ ?_⟩
  let h : ℝ := ((n : ℝ) + 1)⁻¹
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_lt : h < min δ (b - x) := by
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    have hinv : h ≤ 1 / ((N : ℝ) + 1) := by
      dsimp only [h]; rw [one_div]; exact inv_anti₀ (by positivity) hle
    exact hinv.trans_lt hN
  have hxh_mem : x + h ∈ Icc a b :=
    ⟨hx.1.trans (by linarith), by linarith [hh_lt.trans_le (min_le_right _ _)]⟩
  have hsub_int : Icc x (x + h) ⊆ Icc a b :=
    Icc_subset_Icc hx.1 hxh_mem.2
  have hγ_int : IntervalIntegrable γ volume x (x + h) :=
    (hγ.mono hsub_int).intervalIntegrable_of_Icc (by linarith)
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ γ x) volume x (x + h) :=
    intervalIntegrable_const
  have hγx_eq : γ x = ((n : ℝ) + 1) • ∫ _ in x..(x + h), γ x := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_smul]
    have hmul : ((n : ℝ) + 1) * h = 1 := by dsimp only [h]; field_simp
    rw [hmul, one_smul]
  have hdiff : ((n : ℝ) + 1) • (∫ u in x..(x + h), γ u) - γ x =
      ((n : ℝ) + 1) • ∫ u in x..(x + h), (γ u - γ x) := by
    conv_lhs => rw [hγx_eq]
    rw [← smul_sub, ← intervalIntegral.integral_sub hγ_int hconst_int]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hbound : ∀ u ∈ uIoc x (x + h), ‖γ u - γ x‖ ≤ ε / 2 := by
    intro u hu
    rw [uIoc_of_le (by linarith)] at hu
    have hu_mem : u ∈ Icc a b := hsub_int ⟨hu.1.le, hu.2⟩
    have hdux : dist u x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
      exact (sub_le_sub_right hu.2 x).trans_lt (by
        simpa [add_sub_cancel_left] using hh_lt.trans_le (min_le_left _ _))
    rw [← dist_eq_norm]
    exact (hball hu_mem hdux).le
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [add_sub_cancel_left, abs_of_pos hh_pos] at hint_norm
  calc ((n : ℝ) + 1) * ‖∫ u in x..(x + h), (γ u - γ x)‖
      ≤ ((n : ℝ) + 1) * ((ε / 2) * h) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = ε / 2 := by
        dsimp only [h]; field_simp
    _ < ε := half_lt_self hε

/-- Helper: clamped forward difference quotients integrate to `γ t - γ a` in the limit for every
`t ∈ Icc a b` (`a < b`). -/
private lemma tendsto_integral_clamped_diffQuot {γ : ℝ → E} {a b t : ℝ} (hab : a < b)
    (hγ : ContinuousOn γ (Icc a b)) (ht : t ∈ Icc a b) :
    Tendsto (fun n : ℕ ↦
      ∫ s in a..t, ((n : ℝ) + 1) • (γ (min (s + ((n : ℝ) + 1)⁻¹) b) - γ s))
      atTop (𝓝 (γ t - γ a)) := by
  let h : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let v : ℕ → ℝ → E := fun n s ↦ ((n : ℝ) + 1) • (γ (min (s + h n) b) - γ s)
  have hmin_int (n : ℕ) {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
      IntervalIntegrable (fun s ↦ γ (min (s + h n) b)) volume c d := by
    have hcont_min : ContinuousOn (fun s ↦ γ (min (s + h n) b)) (Icc c d) := by
      refine hγ.comp (by fun_prop) fun s hs ↦ ?_
      have hh : 0 < h n := by dsimp only [h]; positivity
      exact ⟨le_min (by linarith [hc.1, hs.1]) hab.le, min_le_right _ _⟩
    exact hcont_min.intervalIntegrable_of_Icc hcd
  have hγ_int {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
      IntervalIntegrable γ volume c d :=
    (hγ.mono (Icc_subset_Icc hc.1 hd.2)).intervalIntegrable_of_Icc hcd
  rcases ht.1.eq_or_lt with rfl | hat
  · simp only [intervalIntegral.integral_same, sub_self]
    exact tendsto_const_nhds
  rcases ht.2.eq_or_lt with htb_eq | htb
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hab)
    have hev : ∀ᶠ n : ℕ in atTop,
        ∫ s in a..b, v n s = γ b - ((n : ℝ) + 1) • ∫ u in a..(a + h n), γ u := by
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hh_pos : 0 < h n := by dsimp only [h]; positivity
      have hh_lt : h n < b - a := by
        have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
        exact (inv_anti₀ (by positivity) hle).trans_lt (by simpa [one_div] using hN)
      have hba : a ≤ b - h n := by linarith
      have hab_h : a + h n ≤ b := by linarith
      have hsub1 : IntervalIntegrable (fun s ↦ γ (min (s + h n) b)) volume a (b - h n) :=
        hmin_int n ⟨le_rfl, hab.le⟩ ⟨hba, by linarith⟩ hba
      have hsub2 : IntervalIntegrable (fun s ↦ γ (min (s + h n) b)) volume (b - h n) b :=
        hmin_int n ⟨hba, by linarith⟩ ⟨hab.le, le_rfl⟩ (by linarith)
      have hsplit : ∫ s in a..b, γ (min (s + h n) b) =
          (∫ u in (a + h n)..b, γ u) + h n • γ b := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
        have h1 : ∫ s in a..(b - h n), γ (min (s + h n) b) = ∫ u in (a + h n)..b, γ u := by
          have hcongr : ∫ s in a..(b - h n), γ (min (s + h n) b) =
              ∫ s in a..(b - h n), γ (s + h n) := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le hba] at hs
            rw [min_eq_left (by linarith [hs.2])]
          rw [hcongr, intervalIntegral.integral_comp_add_right γ (h n), sub_add_cancel]
        have h2 : ∫ s in (b - h n)..b, γ (min (s + h n) b) = h n • γ b := by
          have hcongr : ∫ s in (b - h n)..b, γ (min (s + h n) b) =
              ∫ _ in (b - h n)..b, γ b := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le (by linarith)] at hs
            rw [min_eq_right (by linarith [hs.1])]
          rw [hcongr, intervalIntegral.integral_const, sub_sub_cancel]
        rw [h1, h2]
      have hγ_split : ∫ s in a..b, γ s =
          (∫ u in a..(a + h n), γ u) + ∫ u in (a + h n)..b, γ u :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hγ_int ⟨le_rfl, hab.le⟩ ⟨by linarith, hab_h⟩ (by linarith))
          (hγ_int ⟨by linarith, hab_h⟩ ⟨hab.le, le_rfl⟩ hab_h)).symm
      have hv_eq : ∫ s in a..b, v n s =
          ((n : ℝ) + 1) • ((∫ s in a..b, γ (min (s + h n) b)) - ∫ s in a..b, γ s) := by
        dsimp only [v]
        rw [intervalIntegral.integral_smul,
          intervalIntegral.integral_sub (hmin_int n ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le)
            (hγ_int ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le)]
      rw [hv_eq, hsplit, hγ_split]
      have hdiff : ((∫ u in (a + h n)..b, γ u) + h n • γ b) -
          ((∫ u in a..(a + h n), γ u) + ∫ u in (a + h n)..b, γ u) =
          h n • γ b - ∫ u in a..(a + h n), γ u := by
        abel
      rw [hdiff, smul_sub, smul_smul]
      have hmul : ((n : ℝ) + 1) * h n = 1 := by dsimp only [h]; field_simp
      rw [hmul, one_smul]
    rw [htb_eq]
    have hlim := (tendsto_const_nhds (x := γ b)).sub
      (tendsto_nat_succ_smul_integral_right hγ ⟨le_rfl, hab.le⟩ hab)
    exact hlim.congr' (hev.mono fun _ eq ↦ eq.symm)
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr htb)
    have hev : ∀ᶠ n : ℕ in atTop,
        ∫ s in a..t, v n s =
          ((n : ℝ) + 1) • (∫ u in t..(t + h n), γ u) -
            ((n : ℝ) + 1) • (∫ u in a..(a + h n), γ u) := by
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hh_pos : 0 < h n := by dsimp only [h]; positivity
      have hh_lt : h n < b - t := by
        have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
        exact (inv_anti₀ (by positivity) hle).trans_lt (by simpa [one_div] using hN)
      have hth : t + h n ≤ b := by linarith
      have hah : a + h n ≤ b := by linarith
      have h1 : ∫ s in a..t, γ (min (s + h n) b) = ∫ u in (a + h n)..(t + h n), γ u := by
        have hcongr : ∫ s in a..t, γ (min (s + h n) b) = ∫ s in a..t, γ (s + h n) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hat.le] at hs
          rw [min_eq_left (by linarith [hs.2])]
        rw [hcongr, intervalIntegral.integral_comp_add_right γ (h n)]
      have hv_eq : ∫ s in a..t, v n s =
          ((n : ℝ) + 1) • ((∫ s in a..t, γ (min (s + h n) b)) - ∫ s in a..t, γ s) := by
        dsimp only [v]
        rw [intervalIntegral.integral_smul,
          intervalIntegral.integral_sub (hmin_int n ⟨le_rfl, hab.le⟩ ht hat.le)
            (hγ_int ⟨le_rfl, hab.le⟩ ht hat.le)]
      have hadj1 : (∫ u in a..(a + h n), γ u) + ∫ u in (a + h n)..(t + h n), γ u =
          ∫ u in a..(t + h n), γ u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hγ_int ⟨le_rfl, hab.le⟩ ⟨by linarith, hah⟩ (by linarith))
          (hγ_int ⟨by linarith, hah⟩ ⟨by linarith, hth⟩ (by linarith))
      have hadj2 : (∫ u in a..t, γ u) + ∫ u in t..(t + h n), γ u =
          ∫ u in a..(t + h n), γ u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hγ_int ⟨le_rfl, hab.le⟩ ht hat.le)
          (hγ_int ht ⟨by linarith, hth⟩ (by linarith))
      have hsub_eq : (∫ u in (a + h n)..(t + h n), γ u) - ∫ u in a..t, γ u =
          (∫ u in t..(t + h n), γ u) - ∫ u in a..(a + h n), γ u := by
        have hsum : (∫ u in a..(a + h n), γ u) + ∫ u in (a + h n)..(t + h n), γ u =
            (∫ u in a..t, γ u) + ∫ u in t..(t + h n), γ u := hadj1.trans hadj2.symm
        rw [sub_eq_sub_iff_add_eq_add, add_comm (∫ u in (a + h n)..(t + h n), γ u), hsum, add_comm]
      rw [hv_eq, h1, hsub_eq, smul_sub]
    have hlim := (tendsto_nat_succ_smul_integral_right hγ ht htb).sub
      (tendsto_nat_succ_smul_integral_right hγ ⟨le_rfl, hab.le⟩ hab)
    exact hlim.congr' (hev.mono fun _ eq ↦ eq.symm)

/-- **Bochner absolute continuity and a.e. velocity bound for Hilbert-valued Lipschitz curves**:
in an arbitrary real Hilbert space `E` (with no finite-dimensionality or separability assumption),
every `K`-Lipschitz curve `γ` on `Icc a b` (`a ≤ b`) admits an interval-integrable velocity `v`
such that `γ t = γ a + ∫ s in a..t, v s` on `Icc a b`, `HasDerivAt γ (v t) t`, and `‖v t‖ ≤ K`
almost everywhere on `Icc a b`. -/
theorem lipschitzOnWith_isAbsolutelyContinuousOn_hilbert {γ : ℝ → E} {K : ℝ≥0} {a b : ℝ}
    (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
      (∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (v t) t ∧ ‖v t‖ ≤ K) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨fun _ ↦ 0, intervalIntegrable_const, fun t ht ↦ ?_, ?_⟩
    · rcases eq_or_ne t a with rfl | hne
      · simp
      · exact absurd (le_antisymm ht.2 ht.1) hne
    · simp
  let h : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let v : ℕ → ℝ → E := fun n t ↦ ((n : ℝ) + 1) • (γ (min (t + h n) b) - γ t)
  have hmin_mem (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) : min (t + h n) b ∈ Icc a b := by
    have hh : 0 < h n := by dsimp only [h]; positivity
    exact ⟨le_min (ht.1.trans (by linarith)) hab_lt.le, min_le_right _ _⟩
  have hv_cont (n : ℕ) : ContinuousOn (v n) (Icc a b) := by
    have hcomp : ContinuousOn (fun t ↦ γ (min (t + h n) b)) (Icc a b) :=
      hγ.continuousOn.comp (by fun_prop) fun t ht ↦ hmin_mem n ht
    exact continuousOn_const.smul (hcomp.sub hγ.continuousOn)
  have hv_meas (n : ℕ) : AEStronglyMeasurable (v n) (volume.restrict (Ioc a b)) :=
    (hv_cont n).aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self
  have hv_bound (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖v n t‖ ≤ (K : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_icc : t ∈ Icc a b := Ioc_subset_Icc_self ht
    have hh : 0 < h n := by dsimp only [h]; positivity
    have hdist := hγ.dist_le_mul _ (hmin_mem n ht_icc) _ ht_icc
    have hmin_sub : dist (min (t + h n) b) t ≤ h n := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_min (by linarith) ht_icc.2))]
      exact sub_le_iff_le_add'.mpr (min_le_left _ _)
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    calc ((n : ℝ) + 1) * dist (γ (min (t + h n) b)) (γ t)
        ≤ ((n : ℝ) + 1) * ((K : ℝ) * h n) :=
          mul_le_mul_of_nonneg_left
            (hdist.trans (mul_le_mul_of_nonneg_left hmin_sub K.val_nonneg)) (by positivity)
      _ = (K : ℝ) := by dsimp only [h]; field_simp
  obtain ⟨v₀, _, hv₀_bound, φ, hφ_mono, ⟨_, hv₀_mem, _⟩, hweakStar⟩ :=
    TauCeti.exists_subseq_intervalIntegral_weakStar_of_ae_norm_le hab_lt.le hv_meas hv_bound
  have hv₀_int : IntervalIntegrable v₀ volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab_lt.le).mpr (hv₀_mem.integrable one_le_two)
  have hrep : ∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, v₀ s := by
    intro t ht
    have hv_int (n : ℕ) : IntervalIntegrable (v n) volume a b :=
      (hv_cont n).intervalIntegrable_of_Icc hab_lt.le
    have hsub_uIcc : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab_lt.le]
      exact Icc_subset_Icc_right ht.2
    have hid_inner (w : ℝ → E) (hw : IntervalIntegrable w volume a b) (e : E) :
        ∫ s in a..b, ⟪w s, (Ioc a t).indicator (fun _ : ℝ ↦ e) s⟫_ℝ =
          ⟪∫ s in a..t, w s, e⟫_ℝ := by
      have hind : (fun s ↦ ⟪w s, (Ioc a t).indicator (fun _ : ℝ ↦ e) s⟫_ℝ) =
          (Ioc a t).indicator (fun s ↦ ⟪w s, e⟫_ℝ) := by
        ext s
        by_cases hs : s ∈ Ioc a t
        · simp [hs]
        · simp [hs]
      rw [intervalIntegral.integral_of_le hab_lt.le, hind, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc_right ht.2), ← intervalIntegral.integral_of_le ht.1]
      have hcomm := (innerSL ℝ e).intervalIntegral_comp_comm (hw.mono_set hsub_uIcc)
      simpa only [innerSL_apply_apply, real_inner_comm] using hcomm
    have hvec_eq : ∫ s in a..t, v₀ s = γ t - γ a := by
      refine ext_inner_right ℝ fun e ↦ ?_
      let ψ : ℝ → E := (Ioc a t).indicator (fun _ ↦ e)
      have hψ_mem : MemLp ψ 2 (volume.restrict (Ioc a b)) := by
        refine MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioc)
          ‖e‖ (Eventually.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Ioc a t
        · simp [ψ, hs]
        · simp [ψ, hs]
      have hψ_int : IntervalIntegrable ψ volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab_lt.le).mpr (hψ_mem.integrable one_le_two)
      have hlim1 : Tendsto (fun k ↦ ⟪∫ s in a..t, v (φ k) s, e⟫_ℝ) atTop
          (𝓝 ⟪∫ s in a..t, v₀ s, e⟫_ℝ) := by
        have hws := hweakStar ψ hψ_int
        simpa only [ψ, hid_inner (v _) (hv_int _) e, hid_inner v₀ hv₀_int e] using hws
      have hlim2 : Tendsto (fun k ↦ ⟪∫ s in a..t, v (φ k) s, e⟫_ℝ) atTop
          (𝓝 ⟪γ t - γ a, e⟫_ℝ) := by
        have hnorm_lim :=
          (tendsto_integral_clamped_diffQuot hab_lt hγ.continuousOn ht).comp
            hφ_mono.tendsto_atTop
        exact ((continuous_id.inner (𝕜 := ℝ) continuous_const).continuousAt.tendsto).comp
          hnorm_lim
      exact tendsto_nhds_unique hlim1 hlim2
    rw [hvec_eq, add_sub_cancel]
  refine ⟨v₀, hv₀_int, hrep, ?_⟩
  have hv₀_bound_Icc : ∀ᵐ t ∂volume.restrict (Icc a b), ‖v₀ t‖ ≤ (K : ℝ) := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (IsAbsolutelyContinuousOn.ae_hasDerivAt hab_lt.le hv₀_int hrep).and hv₀_bound_Icc

/-- Every `K`-Lipschitz curve on `Set.Icc a b` (`a ≤ b`) into an arbitrary real Hilbert space
satisfies `ODE.IsAbsolutelyContinuousOn γ a b`. -/
theorem isAbsolutelyContinuousOn_of_lipschitzOnWith_hilbert {γ : ℝ → E} {K : ℝ≥0} {a b : ℝ}
    (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    IsAbsolutelyContinuousOn γ a b := by
  obtain ⟨v, hv, hrep, -⟩ := lipschitzOnWith_isAbsolutelyContinuousOn_hilbert hab hγ
  exact ⟨v, hv, hrep⟩

end HilbertLipschitz

/-! ### 2. Monotone Absolutely Continuous Reparametrization and Null-Set Pullback -/

section MonotoneReparametrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `θ : ℝ → ℝ` is monotone and `AbsolutelyContinuousOnInterval θ a b` (`a ≤ b`) and
`y : ℝ → E` has Bochner velocity `v` on `[θ a, θ b]`, then `t ↦ deriv θ t • v (θ t)` is interval
integrable on `[a, b]` and integrates to `(y ∘ θ) t - (y ∘ θ) a` on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_comp_monotoneOn_of_integral {θ : ℝ → ℝ} {y v : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hθ : AbsolutelyContinuousOnInterval θ a b)
    (hmono : MonotoneOn θ (Icc a b)) (hv : IntervalIntegrable v volume (θ a) (θ b))
    (hrep : ∀ u ∈ Icc (θ a) (θ b), y u = y (θ a) + ∫ s in θ a..u, v s) :
    IntervalIntegrable (fun t ↦ deriv θ t • v (θ t)) volume a b ∧
      ∀ t ∈ Icc a b, (y ∘ θ) t = (y ∘ θ) a + ∫ s in a..t, deriv θ s • v (θ s) := by
  refine ⟨hθ.intervalIntegrable_deriv_smul_comp_of_monotoneOn hab hmono hv, fun t ht ↦ ?_⟩
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right ht.2
  have hθ_t : AbsolutelyContinuousOnInterval θ a t := hθ.mono hsub
  have hmono_t : MonotoneOn θ (Icc a t) := hmono.mono (Icc_subset_Icc_right ht.2)
  have hθat : θ a ≤ θ t := hmono ⟨le_rfl, hab⟩ ht ht.1
  have hθtb : θ t ≤ θ b := hmono ht ⟨hab, le_rfl⟩ ht.2
  have hθab : θ a ≤ θ b := hθat.trans hθtb
  have hsub_θ : uIcc (θ a) (θ t) ⊆ uIcc (θ a) (θ b) := by
    rw [uIcc_of_le hθat, uIcc_of_le hθab]
    exact Icc_subset_Icc_right hθtb
  have hv_t : IntervalIntegrable v volume (θ a) (θ t) := hv.mono_set hsub_θ
  rw [hθ_t.integral_deriv_smul_comp_of_monotoneOn ht.1 hmono_t hv_t]
  dsimp only [Function.comp_apply]
  rw [hrep (θ t) ⟨hθat, hθtb⟩]

/-- Precomposing a Bochner absolutely continuous curve `y : ℝ → E` on `[θ a, θ b]` with a monotone
`AbsolutelyContinuousOnInterval θ a b` time change `θ` yields a Bochner absolutely continuous curve
`y ∘ θ` on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_comp_monotoneOn {θ : ℝ → ℝ} {y : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hθ : AbsolutelyContinuousOnInterval θ a b)
    (hmono : MonotoneOn θ (Icc a b)) (hy : IsAbsolutelyContinuousOn y (θ a) (θ b)) :
    IsAbsolutelyContinuousOn (y ∘ θ) a b := by
  obtain ⟨v, hv, hrep⟩ := hy
  obtain ⟨hcomp_int, hcomp_rep⟩ :=
    isAbsolutelyContinuousOn_comp_monotoneOn_of_integral hab hθ hmono hv hrep
  exact ⟨fun t ↦ deriv θ t • v (θ t), hcomp_int, hcomp_rep⟩

/-- Under a monotone `AbsolutelyContinuousOnInterval` map `θ` on `[a, b]` (`a ≤ b`), any
predicate `P : ℝ → Prop` holding almost everywhere on `[θ a, θ b]` pulls back to hold almost
everywhere on `{t ∈ Icc a b | 0 < deriv θ t}`. -/
theorem ae_pos_deriv_imp_comp_of_monotoneOn {θ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hθ : AbsolutelyContinuousOnInterval θ a b)
    (hmono : MonotoneOn θ (Icc a b)) {P : ℝ → Prop}
    (hP : ∀ᵐ u ∂volume.restrict (Icc (θ a) (θ b)), P u) :
    ∀ᵐ t ∂volume.restrict (Icc a b), 0 < deriv θ t → P (θ t) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let ρ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (deriv θ t)
  let ν : Measure ℝ := μ.withDensity ρ
  have hmap : Measure.map θ ν = volume.restrict (Icc (θ a) (θ b)) :=
    hθ.map_withDensity_deriv_of_monotoneOn hab hmono
  have hθμ : AEMeasurable θ μ := by
    refine ContinuousOn.aemeasurable ?_ measurableSet_Icc
    simpa only [uIcc_of_le hab] using hθ.continuousOn
  have hθν : AEMeasurable θ ν := hθμ.mono_ac (withDensity_absolutelyContinuous _ _)
  have hae_ν : ∀ᵐ t ∂ν, P (θ t) := by
    rw [← hmap] at hP
    exact ae_of_ae_map hθν hP
  have hρ_ae : AEMeasurable ρ μ :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      hθ.intervalIntegrable_deriv).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hae_μ : ∀ᵐ t ∂μ, ρ t ≠ 0 → P (θ t) :=
    (ae_withDensity_iff' hρ_ae).mp hae_ν
  refine hae_μ.mono fun t ht hpos ↦ ht ?_
  dsimp only [ρ]
  exact (ENNReal.ofReal_pos.mpr hpos).ne'

/-- **Almost-everywhere pullback along monotone positive-speed AC maps**: if `θ` is monotone and
`AbsolutelyContinuousOnInterval θ a b` (`a ≤ b`) with `0 < deriv θ t` almost everywhere on
`Icc a b`, then every predicate `P` holding almost everywhere on `Icc (θ a) (θ b)` satisfies
`P (θ t)` almost everywhere on `Icc a b`. -/
theorem ae_comp_of_ae_deriv_pos_monotoneOn {θ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hθ : AbsolutelyContinuousOnInterval θ a b)
    (hmono : MonotoneOn θ (Icc a b))
    (hpos : ∀ᵐ t ∂volume.restrict (Icc a b), 0 < deriv θ t) {P : ℝ → Prop}
    (hP : ∀ᵐ u ∂volume.restrict (Icc (θ a) (θ b)), P u) :
    ∀ᵐ t ∂volume.restrict (Icc a b), P (θ t) :=
  (ae_pos_deriv_imp_comp_of_monotoneOn hab hθ hmono hP).mp (hpos.mono fun _ ht h ↦ h ht)

/-- **Almost-everywhere chain rule for monotone AC reparametrization**: in a complete real normed
space `E`, if `θ` is monotone and `AbsolutelyContinuousOnInterval θ a b` (`a ≤ b`) with
`0 < deriv θ t` almost everywhere on `Icc a b`, and `y` is `IsAbsolutelyContinuousOn y (θ a) (θ b)`,
then `HasDerivAt (y ∘ θ) (deriv θ t • deriv y (θ t)) t` almost everywhere on `Icc a b`. -/
theorem ae_hasDerivAt_comp_of_ae_deriv_pos_monotoneOn [CompleteSpace E] {θ : ℝ → ℝ}
    {y : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hθ : AbsolutelyContinuousOnInterval θ a b)
    (hmono : MonotoneOn θ (Icc a b))
    (hpos : ∀ᵐ t ∂volume.restrict (Icc a b), 0 < deriv θ t)
    (hy : IsAbsolutelyContinuousOn y (θ a) (θ b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (y ∘ θ) (deriv θ t • deriv y (θ t)) t := by
  have hθab : θ a ≤ θ b := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hae_θ : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt θ (deriv θ t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hθ.ae_differentiableAt] with t ht htmem
    exact (ht (by rwa [uIcc_of_le hab])).hasDerivAt
  have hae_y_comp :
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (deriv y (θ t)) (θ t) :=
    ae_comp_of_ae_deriv_pos_monotoneOn hab hθ hmono hpos (hy.ae_hasDerivAt_deriv hθab)
  filter_upwards [hae_θ, hae_y_comp] with t hdθ hdy
  exact hdy.scomp t hdθ

/-- **Almost-everywhere derivative formula for monotone AC reparametrization**: under the hypotheses
of `ODE.ae_hasDerivAt_comp_of_ae_deriv_pos_monotoneOn`,
`deriv (y ∘ θ) t = deriv θ t • deriv y (θ t)` almost everywhere on `Icc a b`. -/
theorem ae_deriv_comp_of_ae_deriv_pos_monotoneOn [CompleteSpace E] {θ : ℝ → ℝ}
    {y : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hθ : AbsolutelyContinuousOnInterval θ a b)
    (hmono : MonotoneOn θ (Icc a b))
    (hpos : ∀ᵐ t ∂volume.restrict (Icc a b), 0 < deriv θ t)
    (hy : IsAbsolutelyContinuousOn y (θ a) (θ b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), deriv (y ∘ θ) t = deriv θ t • deriv y (θ t) := by
  filter_upwards [ae_hasDerivAt_comp_of_ae_deriv_pos_monotoneOn hab hθ hmono hpos hy] with t hdt
  exact hdt.deriv

end MonotoneReparametrization

/-! ### 3. Metric--Bochner Equivalence in Real Hilbert Spaces -/

section MetricBochnerEquivalence

section NormedCongr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bochner absolute continuity on `[a, b]` (`a ≤ b`) depends only on the values of the curve on
`Set.Icc a b`. -/
theorem IsAbsolutelyContinuousOn.congr {γ₁ γ₂ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsAbsolutelyContinuousOn γ₁ a b) (hfg : EqOn γ₁ γ₂ (Icc a b)) :
    IsAbsolutelyContinuousOn γ₂ a b := by
  obtain ⟨v, hv, hrep⟩ := hγ
  refine ⟨v, hv, fun t ht ↦ ?_⟩
  rw [← hfg ht, ← hfg ⟨le_rfl, hab⟩, hrep t ht]

end NormedCongr

section ArcLengthHelpers

variable {E : Type*} [NormedAddCommGroup E]

/-- Helper: total variation `t ↦ (eVariationOn γ (Icc a t)).toReal` is monotone nondecreasing on
`[a, b]` when `BoundedVariationOn γ (Icc a b)`. -/
private lemma monotoneOn_eVariationOn_toReal {γ : ℝ → E} {a b : ℝ}
    (hBV : BoundedVariationOn γ (Icc a b)) :
    MonotoneOn (fun t ↦ (eVariationOn γ (Icc a t)).toReal) (Icc a b) := by
  intro t₁ _ t₂ ht₂ hle
  refine ENNReal.toReal_mono ?_ (eVariationOn.mono γ (Icc_subset_Icc_right hle))
  exact ne_top_of_le_ne_top hBV (eVariationOn.mono γ (Icc_subset_Icc_right ht₂.2))

/-- Helper: for any `t₁, t₂ ∈ Icc a b`, `dist (γ t₁) (γ t₂)` is bounded by the increment of
`t ↦ (eVariationOn γ (Icc a t)).toReal`. -/
private lemma dist_le_abs_eVariationOn_toReal_sub {γ : ℝ → E} {a b t₁ t₂ : ℝ}
    (hBV : BoundedVariationOn γ (Icc a b)) (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    dist (γ t₁) (γ t₂) ≤
      |(eVariationOn γ (Icc a t₁)).toReal - (eVariationOn γ (Icc a t₂)).toReal| := by
  wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm, abs_sub_comm]
    exact this ht₂ ht₁ (le_of_not_ge h12)
  have hmono := monotoneOn_eVariationOn_toReal hBV ht₁ ht₂ h12
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
  have hadd := eVariationOn.Icc_add_Icc γ (s := univ) ht₁.1 h12 (mem_univ t₂)
  simp only [univ_inter] at hadd
  have hfin2 : eVariationOn γ (Icc a t₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hBV (eVariationOn.mono γ (Icc_subset_Icc_right ht₂.2))
  have hfin1 : eVariationOn γ (Icc a t₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin2 (eVariationOn.mono γ (Icc_subset_Icc_right h12))
  have hfin12 : eVariationOn γ (Icc t₁ t₂) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin2 ?_
    rw [← hadd]
    exact le_add_self
  have hreal : (eVariationOn γ (Icc a t₁)).toReal + (eVariationOn γ (Icc t₁ t₂)).toReal =
      (eVariationOn γ (Icc a t₂)).toReal := by
    rw [← ENNReal.toReal_add hfin1 hfin12, hadd]
  have hed : edist (γ t₁) (γ t₂) ≤ eVariationOn γ (Icc t₁ t₂) :=
    eVariationOn.edist_le γ ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩
  have hdist : dist (γ t₁) (γ t₂) ≤ (eVariationOn γ (Icc t₁ t₂)).toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin12,
      ← edist_dist]
    exact hed
  linarith

/-- Helper: if `γ : ℝ → E` is `AbsolutelyContinuousOnInterval γ a b` (`a ≤ b`), then its arc-length
parameter `t ↦ (eVariationOn γ (Icc a t)).toReal` is `AbsolutelyContinuousOnInterval` on `[a, b]`.
-/
private lemma absolutelyContinuousOnInterval_eVariationOn_toReal {γ : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (eVariationOn γ (Icc a t)).toReal) a b := by
  classical
  have hBV : BoundedVariationOn γ (Icc a b) := by
    simpa only [uIcc_of_le hab] using hγ.boundedVariationOn
  let θ : ℝ → ℝ := fun t ↦ (eVariationOn γ (Icc a t)).toReal
  rw [absolutelyContinuousOnInterval_iff] at hγ ⊢
  intro ε hε
  obtain ⟨δ, hδ, hγδ⟩ := hγ (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun (n, I) hnI hsum ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using hε
  let r : ℝ := ε / (2 * (n : ℝ))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hpick : ∀ i : ℕ, ∃ m : ℕ, ∃ u : ℕ → ℝ,
      StrictMonoOn u (Iic m) ∧
        (i ∈ Finset.range n →
          (∀ j ∈ Iic m, u j ∈ Icc (min (I i).1 (I i).2) (max (I i).1 (I i).2)) ∧
          dist (θ (I i).1) (θ (I i).2) - r <
            ∑ j ∈ Finset.range m, dist (γ (u j)) (γ (u (j + 1)))) := by
    intro i
    by_cases hi : i ∈ Finset.range n
    · have hi1 : (I i).1 ∈ Icc a b := uIcc_of_le hab ▸ (hnI.1 i hi).1
      have hi2 : (I i).2 ∈ Icc a b := uIcc_of_le hab ▸ (hnI.1 i hi).2
      let x := min (I i).1 (I i).2
      let y := max (I i).1 (I i).2
      have hxy_sub : Icc x y ⊆ Icc a b := Icc_subset_Icc (le_min hi1.1 hi2.1) (max_le hi1.2 hi2.2)
      have hfin_xy : eVariationOn γ (Icc x y) ≠ ⊤ :=
        ne_top_of_le_ne_top hBV (eVariationOn.mono γ hxy_sub)
      have hvar_eq : dist (θ (I i).1) (θ (I i).2) = (eVariationOn γ (Icc x y)).toReal := by
        have hsub_add := eVariationOn.Icc_add_Icc γ (s := univ) (a := a) (b := x) (c := y)
          (le_min hi1.1 hi2.1) (min_le_max) (mem_univ y)
        simp only [univ_inter] at hsub_add
        have hfin_y : eVariationOn γ (Icc a y) ≠ ⊤ :=
          ne_top_of_le_ne_top hBV (eVariationOn.mono γ (Icc_subset_Icc_right (max_le hi1.2 hi2.2)))
        have hfin_x : eVariationOn γ (Icc a x) ≠ ⊤ :=
          ne_top_of_le_ne_top hfin_y (eVariationOn.mono γ (Icc_subset_Icc_right min_le_max))
        have hreal : θ y - θ x = (eVariationOn γ (Icc x y)).toReal := by
          dsimp only [θ]
          have ha := ENNReal.toReal_add hfin_x hfin_xy
          rw [hsub_add] at ha
          linarith
        rcases le_total (I i).1 (I i).2 with h12 | h21
        · have hx_eq : x = (I i).1 := min_eq_left h12
          have hy_eq : y = (I i).2 := max_eq_right h12
          rw [dist_comm, Real.dist_eq, abs_of_nonneg]
          · simpa only [hx_eq, hy_eq] using hreal
          · rw [← hx_eq, ← hy_eq, hreal]; exact ENNReal.toReal_nonneg
        · have hx_eq : x = (I i).2 := min_eq_right h21
          have hy_eq : y = (I i).1 := max_eq_left h21
          rw [Real.dist_eq, abs_of_nonneg]
          · simpa only [hx_eq, hy_eq] using hreal
          · rw [← hx_eq, ← hy_eq, hreal]; exact ENNReal.toReal_nonneg
      by_cases h0 : (eVariationOn γ (Icc x y)).toReal = 0
      · refine ⟨0, fun _ ↦ x, fun i₁ hi₁ i₂ hi₂ hij ↦ absurd hij (by
          simp only [mem_Iic] at hi₁ hi₂; omega), fun _ ↦ ?_⟩
        refine ⟨fun _ _ ↦ ⟨le_rfl, min_le_max⟩, ?_⟩
        simp [hvar_eq, h0, hr_pos]
      · have hpos_real : 0 < (eVariationOn γ (Icc x y)).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
        have hlt_enn : ENNReal.ofReal ((eVariationOn γ (Icc x y)).toReal - r) <
            eVariationOn γ (Icc x y) := calc
          ENNReal.ofReal ((eVariationOn γ (Icc x y)).toReal - r)
              < ENNReal.ofReal (eVariationOn γ (Icc x y)).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hpos_real).mpr
              (sub_lt_self (eVariationOn γ (Icc x y)).toReal hr_pos)
          _ = eVariationOn γ (Icc x y) := ENNReal.ofReal_toReal hfin_xy
        have hlt_sup := hlt_enn
        nth_rw 2 [eVariationOn.eVariationOn_eq_strictMonoOn] at hlt_sup
        obtain ⟨⟨m, u, hu_mono, hu_mem⟩, hsum_lt⟩ := lt_iSup_iff.mp hlt_sup
        refine ⟨m, u, hu_mono, fun _ ↦ ⟨hu_mem, ?_⟩⟩
        have hsum_ne_top :
            ∑ j ∈ Finset.range m, edist (γ (u (j + 1))) (γ (u j)) ≠ ⊤ := by
          simp [edist_ne_top]
        have hreal_lt : (eVariationOn γ (Icc x y)).toReal - r <
            (∑ j ∈ Finset.range m, edist (γ (u (j + 1))) (γ (u j))).toReal := by
          have h1 := ENNReal.toReal_strict_mono hsum_ne_top hsum_lt
          rcases le_or_gt 0 ((eVariationOn γ (Icc x y)).toReal - r) with hnn | hneg
          · rwa [ENNReal.toReal_ofReal hnn] at h1
          · exact hneg.trans_le ENNReal.toReal_nonneg
        have hsum_eq : (∑ j ∈ Finset.range m, edist (γ (u (j + 1))) (γ (u j))).toReal =
            ∑ j ∈ Finset.range m, dist (γ (u j)) (γ (u (j + 1))) := by
          rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [edist_comm, dist_edist]
        rw [hvar_eq]
        exact hreal_lt.trans_eq hsum_eq
    · exact ⟨0, fun _ ↦ a, fun i₁ hi₁ i₂ hi₂ hij ↦ absurd hij (by
        simp only [mem_Iic] at hi₁ hi₂; omega), fun h' ↦ absurd h' hi⟩
  choose m u hu_mono hu_spec using hpick
  let S : Finset ((i : ℕ) × ℕ) := (Finset.range n).sigma fun i ↦ Finset.range (m i)
  let M : ℕ := S.card
  let e : Fin M ≃ S := S.equivFin.symm
  let J : ℕ → ℝ × ℝ := fun k ↦
    if hk : k < M then let p := (e ⟨k, hk⟩).val; (u p.1 p.2, u p.1 (p.2 + 1)) else (a, a)
  have hJ_disj : (M, J) ∈ AbsolutelyContinuousOnInterval.disjWithin a b := by
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [Finset.mem_range] at hk
      simp only [J, hk, ↓reduceDIte]
      set p := (e ⟨k, hk⟩).val
      have hp_mem : p ∈ S := (e ⟨k, hk⟩).property
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp_mem
      have hu_mem := (hu_spec p.1 (Finset.mem_range.mpr hp_mem.1)).1
      have hi1 : (I p.1).1 ∈ Icc a b :=
        uIcc_of_le hab ▸ (hnI.1 p.1 (Finset.mem_range.mpr hp_mem.1)).1
      have hi2 : (I p.1).2 ∈ Icc a b :=
        uIcc_of_le hab ▸ (hnI.1 p.1 (Finset.mem_range.mpr hp_mem.1)).2
      have hsub : Icc (min (I p.1).1 (I p.1).2) (max (I p.1).1 (I p.1).2) ⊆ Icc a b :=
        Icc_subset_Icc (le_min hi1.1 hi2.1) (max_le hi1.2 hi2.2)
      rw [uIcc_of_le hab]
      exact ⟨hsub (hu_mem p.2 hp_mem.2.le), hsub (hu_mem (p.2 + 1) hp_mem.2)⟩
    · intro k₁ hk₁ k₂ hk₂ hne
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      simp only [Function.onFun, J, hk₁, hk₂, ↓reduceDIte]
      set q₁ := e ⟨k₁, hk₁⟩
      set q₂ := e ⟨k₂, hk₂⟩
      have hq_ne : q₁ ≠ q₂ := fun hq ↦ hne (Fin.val_eq_of_eq (e.injective hq))
      have hmem1 := q₁.property; have hmem2 := q₂.property
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hmem1 hmem2
      have hlt1 : u q₁.val.1 q₁.val.2 < u q₁.val.1 (q₁.val.2 + 1) :=
        hu_mono q₁.val.1 hmem1.2.le hmem1.2 (Nat.lt_succ_self _)
      have hlt2 : u q₂.val.1 q₂.val.2 < u q₂.val.1 (q₂.val.2 + 1) :=
        hu_mono q₂.val.1 hmem2.2.le hmem2.2 (Nat.lt_succ_self _)
      rw [uIoc_of_le hlt1.le, uIoc_of_le hlt2.le]
      by_cases hi_eq : q₁.val.1 = q₂.val.1
      · have hj_ne : q₁.val.2 ≠ q₂.val.2 := fun hj ↦ hq_ne (Subtype.ext (Sigma.ext hi_eq (by
          simpa [hi_eq] using hj)))
        rw [← hi_eq] at hlt2 hmem2 ⊢
        rcases lt_or_gt_of_ne hj_ne with h12 | h21
        · have hle : u q₁.val.1 (q₁.val.2 + 1) ≤ u q₁.val.1 q₂.val.2 := by
            rcases (Nat.add_one_le_iff.mpr h12).eq_or_lt with heq' | hlt'
            · rw [heq']
            · exact (hu_mono q₁.val.1 hmem1.2 hmem2.2.le hlt').le
          exact Set.Ioc_disjoint_Ioc_of_le hle
        · have hle : u q₁.val.1 (q₂.val.2 + 1) ≤ u q₁.val.1 q₁.val.2 := by
            rcases (Nat.add_one_le_iff.mpr h21).eq_or_lt with heq' | hlt'
            · rw [heq']
            · exact (hu_mono q₁.val.1 hmem2.2 hmem1.2.le hlt').le
          exact (Set.Ioc_disjoint_Ioc_of_le hle).symm
      · have hu_mem1 := (hu_spec q₁.val.1 (Finset.mem_range.mpr hmem1.1)).1
        have hu_mem2 := (hu_spec q₂.val.1 (Finset.mem_range.mpr hmem2.1)).1
        have hsub1 : Ioc (u q₁.val.1 q₁.val.2) (u q₁.val.1 (q₁.val.2 + 1)) ⊆
            uIoc (I q₁.val.1).1 (I q₁.val.1).2 := by
          rw [uIoc]
          exact Ioc_subset_Ioc (hu_mem1 q₁.val.2 hmem1.2.le).1 (hu_mem1 (q₁.val.2 + 1) hmem1.2).2
        have hsub2 : Ioc (u q₂.val.1 q₂.val.2) (u q₂.val.1 (q₂.val.2 + 1)) ⊆
            uIoc (I q₂.val.1).1 (I q₂.val.1).2 := by
          rw [uIoc]
          exact Ioc_subset_Ioc (hu_mem2 q₂.val.2 hmem2.2.le).1 (hu_mem2 (q₂.val.2 + 1) hmem2.2).2
        exact (hnI.2 (Finset.mem_range.mpr hmem1.1) (Finset.mem_range.mpr hmem2.1) hi_eq).mono
          hsub1 hsub2
  have hsum_rewrite (f : ℝ → ℝ → ℝ) :
      ∑ k ∈ Finset.range M, f (J k).1 (J k).2 =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (m i), f (u i j) (u i (j + 1)) := by
    have h1 : ∑ k ∈ Finset.range M, f (J k).1 (J k).2 =
        ∑ k : Fin M, f (u (e k).val.1 (e k).val.2) (u (e k).val.1 ((e k).val.2 + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [J, k.isLt]
    have h2 : ∑ k : Fin M, f (u (e k).val.1 (e k).val.2) (u (e k).val.1 ((e k).val.2 + 1)) =
        ∑ p : S, f (u p.val.1 p.val.2) (u p.val.1 (p.val.2 + 1)) :=
      Fintype.sum_equiv e _ (fun p ↦ f (u p.val.1 p.val.2) (u p.val.1 (p.val.2 + 1))) fun _ ↦ rfl
    rw [h1, h2, Finset.univ_eq_attach, Finset.sum_attach S
      (fun p ↦ f (u p.1 p.2) (u p.1 (p.2 + 1))), Finset.sum_sigma]
  have hlen_lt : ∑ k ∈ Finset.range M, dist (J k).1 (J k).2 < δ := by
    rw [hsum_rewrite dist]
    have hle_each : ∀ i ∈ Finset.range n,
        ∑ j ∈ Finset.range (m i), dist (u i j) (u i (j + 1)) ≤ dist (I i).1 (I i).2 := by
      intro i hi
      rcases Nat.eq_zero_or_pos (m i) with hm0 | hm_pos
      · simp [hm0, dist_nonneg]
      have hcongr : ∑ j ∈ Finset.range (m i), dist (u i j) (u i (j + 1)) =
          ∑ j ∈ Finset.range (m i), (u i (j + 1) - u i j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hlt := hu_mono i hj.le hj (Nat.lt_succ_self j)
        rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
      rw [hcongr, Finset.sum_range_sub (u i)]
      have hu_mem := (hu_spec i hi).1
      have hm_le : u i (m i) ≤ max (I i).1 (I i).2 := (hu_mem (m i) (mem_Iic.mpr le_rfl)).2
      have h0_ge : min (I i).1 (I i).2 ≤ u i 0 := (hu_mem 0 (mem_Iic.mpr (Nat.zero_le _))).1
      have hmax_min : max (I i).1 (I i).2 - min (I i).1 (I i).2 = dist (I i).1 (I i).2 := by
        rw [Real.dist_eq, max_sub_min_eq_abs']
      linarith
    exact (Finset.sum_le_sum hle_each).trans_lt hsum
  have hγ_sum_lt : ∑ k ∈ Finset.range M, dist (γ (J k).1) (γ (J k).2) < ε / 2 :=
    hγδ (M, J) hJ_disj hlen_lt
  rw [hsum_rewrite (fun x y ↦ dist (γ x) (γ y))] at hγ_sum_lt
  have hθ_lt : ∀ i ∈ Finset.range n,
      dist (θ (I i).1) (θ (I i).2) <
        ∑ j ∈ Finset.range (m i), dist (γ (u i j)) (γ (u i (j + 1))) + r := by
    intro i hi
    linarith [(hu_spec i hi).2]
  have hsum_lt : ∑ i ∈ Finset.range n, dist (θ (I i).1) (θ (I i).2) <
      ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range (m i), dist (γ (u i j)) (γ (u i (j + 1))) + r) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn_pos.ne') hθ_lt
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
  have hnr : (n : ℝ) * r = ε / 2 := by
    dsimp only [r]; field_simp
  linarith

end ArcLengthHelpers

section HilbertEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Metric-to-Bochner absolute continuity in arbitrary real Hilbert spaces**: every
`AbsolutelyContinuousOnInterval γ a b` (`a ≤ b`) valued in a real Hilbert space satisfies
`ODE.IsAbsolutelyContinuousOn γ a b`. -/
theorem isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval_hilbert
    {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IsAbsolutelyContinuousOn γ a b := by
  classical
  have hBV : BoundedVariationOn γ (Icc a b) := by
    simpa only [uIcc_of_le hab] using hγ.boundedVariationOn
  let θ : ℝ → ℝ := fun t ↦ (eVariationOn γ (Icc a t)).toReal
  have hθ_ac : AbsolutelyContinuousOnInterval θ a b :=
    absolutelyContinuousOnInterval_eVariationOn_toReal hab hγ
  have hθ_mono : MonotoneOn θ (Icc a b) := monotoneOn_eVariationOn_toReal hBV
  have hθ_cont : ContinuousOn θ (Icc a b) := by
    simpa only [uIcc_of_le hab] using hθ_ac.continuousOn
  have hsurj : Icc (θ a) (θ b) ⊆ θ '' Icc a b :=
    intermediate_value_Icc hab hθ_cont
  let g : ℝ → E := fun s ↦ γ (Function.invFunOn θ (Icc a b) s)
  have hg_lip : LipschitzOnWith 1 g (Icc (θ a) (θ b)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s₁ hs₁ s₂ hs₂
    have ht₁_mem : Function.invFunOn θ (Icc a b) s₁ ∈ Icc a b :=
      (hsurj hs₁).elim fun t ⟨ht, hts⟩ ↦
        (Function.invFunOn_pos (f := θ) (s := Icc a b) (b := s₁) ⟨t, ht, hts⟩).1
    have ht₂_mem : Function.invFunOn θ (Icc a b) s₂ ∈ Icc a b :=
      (hsurj hs₂).elim fun t ⟨ht, hts⟩ ↦
        (Function.invFunOn_pos (f := θ) (s := Icc a b) (b := s₂) ⟨t, ht, hts⟩).1
    have ht₁_eq : θ (Function.invFunOn θ (Icc a b) s₁) = s₁ :=
      (hsurj hs₁).elim fun t ⟨ht, hts⟩ ↦
        (Function.invFunOn_pos (f := θ) (s := Icc a b) (b := s₁) ⟨t, ht, hts⟩).2
    have ht₂_eq : θ (Function.invFunOn θ (Icc a b) s₂) = s₂ :=
      (hsurj hs₂).elim fun t ⟨ht, hts⟩ ↦
        (Function.invFunOn_pos (f := θ) (s := Icc a b) (b := s₂) ⟨t, ht, hts⟩).2
    have hdist := dist_le_abs_eVariationOn_toReal_sub hBV ht₁_mem ht₂_mem
    change dist (g s₁) (g s₂) ≤ (1 : ℝ≥0) * dist s₁ s₂
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    simpa only [g, θ, ht₁_eq, ht₂_eq] using hdist
  have hg_ac : IsAbsolutelyContinuousOn g (θ a) (θ b) :=
    isAbsolutelyContinuousOn_of_lipschitzOnWith_hilbert
      (hθ_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab) hg_lip
  have hcomp_ac : IsAbsolutelyContinuousOn (g ∘ θ) a b :=
    isAbsolutelyContinuousOn_comp_monotoneOn hab hθ_ac hθ_mono hg_ac
  refine hcomp_ac.congr hab fun t ht ↦ ?_
  have hθt_mem : θ t ∈ Icc (θ a) (θ b) :=
    ⟨hθ_mono ⟨le_rfl, hab⟩ ht ht.1, hθ_mono ht ⟨hab, le_rfl⟩ ht.2⟩
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := hsurj hθt_mem
  have hinv := Function.invFunOn_pos (f := θ) (s := Icc a b) (b := θ t) ⟨t₀, ht₀, ht₀_eq⟩
  have hdist0 : dist (g (θ t)) (γ t) ≤ 0 := by
    have hd := dist_le_abs_eVariationOn_toReal_sub hBV hinv.1 ht
    simpa only [g, θ, hinv.2, sub_self, abs_zero] using hd
  exact dist_le_zero.mp hdist0

/-- **Full metric--Bochner equivalence on real Hilbert spaces**: for any curve `γ : ℝ → E` into a
real Hilbert space `E` and `a ≤ b`, `ODE.IsAbsolutelyContinuousOn γ a b` holds if and only if
`AbsolutelyContinuousOnInterval γ a b`. -/
theorem isAbsolutelyContinuousOn_iff_absolutelyContinuousOnInterval_hilbert
    {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b) :
    IsAbsolutelyContinuousOn γ a b ↔ AbsolutelyContinuousOnInterval γ a b :=
  ⟨fun h ↦ h.absolutelyContinuousOnInterval hab,
    isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval_hilbert hab⟩

/-- Composing a Bochner absolutely continuous curve `γ : ℝ → G` on `[a, b]` (`a ≤ b`) with a map
`f : G → E` that is Lipschitz on a set `s` containing `γ '' Icc a b` yields a Bochner absolutely
continuous curve `f ∘ γ` in any real Hilbert space `E`. -/
theorem isAbsolutelyContinuousOn_comp_lipschitz_hilbert
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → E} {γ : ℝ → G} {s : Set G} {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (hf : LipschitzOnWith K f s) (hmap : MapsTo γ (Icc a b) s)
    (hγ : IsAbsolutelyContinuousOn γ a b) :
    IsAbsolutelyContinuousOn (f ∘ γ) a b :=
  isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval_hilbert hab
    (hf.comp_absolutelyContinuousOnInterval (uIcc_of_le hab ▸ hmap)
      (hγ.absolutelyContinuousOnInterval hab))

end HilbertEquiv

end MetricBochnerEquivalence

/-! ### 4. Norm-Difference Absolute Continuity and Derivative Comparison -/

section NormDifferenceCalculus

section NormedNormDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `u : ℝ → E` is Bochner absolutely continuous on `[a, b]` (`a ≤ b`), then `t ↦ ‖u t‖` is
Bochner absolutely continuous on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_norm {u : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : IsAbsolutelyContinuousOn u a b) :
    IsAbsolutelyContinuousOn (fun t ↦ ‖u t‖) a b := by
  have hlip : LipschitzWith 1 (norm : E → ℝ) := LipschitzWith.mk_one fun x y ↦ by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using abs_norm_sub_norm_le x y
  exact isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab
    (hlip.comp_absolutelyContinuousOnInterval (hu.absolutelyContinuousOnInterval hab))

/-- If `w₁, w₂ : ℝ → E` are Bochner absolutely continuous on `[a, b]` (`a ≤ b`), then the norm
difference `t ↦ ‖w₁ t - w₂ t‖` is Bochner absolutely continuous on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_norm_sub_hilbert {w₁ w₂ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hw₁ : IsAbsolutelyContinuousOn w₁ a b) (hw₂ : IsAbsolutelyContinuousOn w₂ a b) :
    IsAbsolutelyContinuousOn (fun t ↦ ‖w₁ t - w₂ t‖) a b :=
  isAbsolutelyContinuousOn_norm hab (isAbsolutelyContinuousOn_sub hw₁ hw₂)

/-- **Quadratic-to-norm derivative comparison**: if `w₁, w₂ : ℝ → E` are Bochner absolutely
continuous on `[a, b]` (`a ≤ b`), `0 ≤ β t` almost everywhere on `Icc a b`, and
`(1 / 2) * deriv (fun s ↦ ‖w₁ s - w₂ s‖ ^ 2) t ≤ α t * ‖w₁ t - w₂ t‖ ^ 2 + β t * ‖w₁ t - w₂ t‖`
almost everywhere on `Icc a b`, then
`deriv (fun s ↦ ‖w₁ s - w₂ s‖) t ≤ α t * ‖w₁ t - w₂ t‖ + β t` almost everywhere on `Icc a b`. -/
theorem ae_deriv_norm_sub_le_of_half_norm_sq_deriv_le {w₁ w₂ : ℝ → E} {α β : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw₁ : IsAbsolutelyContinuousOn w₁ a b) (hw₂ : IsAbsolutelyContinuousOn w₂ a b)
    (hβ : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ β t)
    (hle : ∀ᵐ t ∂volume.restrict (Icc a b),
      (1 / 2 : ℝ) * deriv (fun s ↦ ‖w₁ s - w₂ s‖ ^ 2) t ≤
        α t * ‖w₁ t - w₂ t‖ ^ 2 + β t * ‖w₁ t - w₂ t‖) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv (fun s ↦ ‖w₁ s - w₂ s‖) t ≤ α t * ‖w₁ t - w₂ t‖ + β t := by
  let h : ℝ → ℝ := fun s ↦ ‖w₁ s - w₂ s‖
  have hh_ac : IsAbsolutelyContinuousOn h a b :=
    isAbsolutelyContinuousOn_norm_sub_hilbert hab hw₁ hw₂
  filter_upwards [hh_ac.ae_hasDerivAt_deriv hab, hβ, hle] with t hdh htβ htle
  by_cases hzero : w₁ t = w₂ t
  · have hmin : IsLocalMin h t := Filter.Eventually.of_forall fun s ↦ by
      change ‖w₁ t - w₂ t‖ ≤ ‖w₁ s - w₂ s‖
      rw [hzero, sub_self, norm_zero]
      exact norm_nonneg _
    have hd0 : deriv h t = 0 := hmin.hasDerivAt_eq_zero hdh
    have hh0 : h t = 0 := by simp [h, hzero]
    change deriv h t ≤ α t * h t + β t
    rw [hd0, hh0, mul_zero, zero_add]
    exact htβ
  · have hpos : 0 < h t := norm_pos_iff.mpr (sub_ne_zero.mpr hzero)
    have hsq : HasDerivAt (fun s ↦ h s ^ 2) (2 * h t * deriv h t) t := by
      have hp := hdh.pow 2
      exact hp.congr_deriv (by ring)
    have hderiv_sq : deriv (fun s ↦ ‖w₁ s - w₂ s‖ ^ 2) t = 2 * h t * deriv h t := hsq.deriv
    change deriv h t ≤ α t * h t + β t
    have hmul_le : h t * deriv h t ≤ h t * (α t * h t + β t) := by
      have htle' : (1 / 2 : ℝ) * (2 * h t * deriv h t) ≤ α t * h t ^ 2 + β t * h t := by
        simpa [h, hderiv_sq] using htle
      linarith
    exact le_of_mul_le_mul_left hmul_le hpos

end NormedNormDiff

section HilbertNormDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Inner-product-to-norm derivative comparison in real Hilbert spaces**: if `w₁, w₂ : ℝ → E` are
Bochner absolutely continuous on `[a, b]` (`a ≤ b`), `0 ≤ β t` almost everywhere on `Icc a b`, and
`⟪w₁ t - w₂ t, deriv w₁ t - deriv w₂ t⟫_ℝ ≤ α t * ‖w₁ t - w₂ t‖ ^ 2 + β t * ‖w₁ t - w₂ t‖`
almost everywhere on `Icc a b`, then
`deriv (fun s ↦ ‖w₁ s - w₂ s‖) t ≤ α t * ‖w₁ t - w₂ t‖ + β t` almost everywhere on `Icc a b`. -/
theorem ae_deriv_norm_sub_le_of_inner_sub_le {w₁ w₂ : ℝ → E} {α β : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw₁ : IsAbsolutelyContinuousOn w₁ a b) (hw₂ : IsAbsolutelyContinuousOn w₂ a b)
    (hβ : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ β t)
    (hle : ∀ᵐ t ∂volume.restrict (Icc a b),
      ⟪w₁ t - w₂ t, deriv w₁ t - deriv w₂ t⟫_ℝ ≤
        α t * ‖w₁ t - w₂ t‖ ^ 2 + β t * ‖w₁ t - w₂ t‖) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv (fun s ↦ ‖w₁ s - w₂ s‖) t ≤ α t * ‖w₁ t - w₂ t‖ + β t := by
  have hsq_hle : ∀ᵐ t ∂volume.restrict (Icc a b),
      (1 / 2 : ℝ) * deriv (fun s ↦ ‖w₁ s - w₂ s‖ ^ 2) t ≤
        α t * ‖w₁ t - w₂ t‖ ^ 2 + β t * ‖w₁ t - w₂ t‖ := by
    filter_upwards [hw₁.ae_hasDerivAt_deriv hab, hw₂.ae_hasDerivAt_deriv hab, hle]
      with t hdw₁ hdw₂ htle
    have hsub_d : HasDerivAt (fun s ↦ w₁ s - w₂ s) (deriv w₁ t - deriv w₂ t) t := hdw₁.sub hdw₂
    have hnorm_sq_d := hsub_d.norm_sq
    rw [hnorm_sq_d.deriv]
    linarith
  exact ae_deriv_norm_sub_le_of_half_norm_sq_deriv_le hab hw₁ hw₂ hβ hsq_hle

end HilbertNormDiff

end NormDifferenceCalculus

/-! ### 5. Infinite-Dimensional Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Infinite-dimensional Hilbert-space Lipschitz-to-AC witness**: `lp (fun _ : ℕ ↦ ℝ) 2` is
infinite-dimensional, and the curve `γ t n = (1 / 4) ^ n * (Real.cos ((n + 1) * t) + 2)` has
strictly positive coordinates everywhere, is globally `2`-Lipschitz, is Bochner absolutely
continuous on `[0, 1]`, and satisfies `HasDerivAt γ (deriv γ t) t` and `‖deriv γ t‖ ≤ 2` almost
everywhere on `[0, 1]`. -/
theorem hilbert_ac_infinite_dim_witness :
    ¬ FiniteDimensional ℝ ℓ²(ℕ, ℝ) ∧
      ∃ γ : ℝ → ℓ²(ℕ, ℝ),
        LipschitzWith 2 γ ∧
        IsAbsolutelyContinuousOn γ 0 1 ∧
        (∀ (t : ℝ) (n : ℕ), 0 < (γ t : ℕ → ℝ) n) ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
          HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ ≤ 2) := by
  have hnot_fd : ¬ FiniteDimensional ℝ ℓ²(ℕ, ℝ) := by
    intro hfd
    let N : ℕ := Module.finrank ℝ ℓ²(ℕ, ℝ) + 1
    let e : Fin N → ℓ²(ℕ, ℝ) := fun k ↦ lp.single 2 k.val (1 : ℝ)
    have hli : LinearIndependent ℝ e := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hev := congrArg (fun x : ℓ²(ℕ, ℝ) ↦ x k.val) hc
      simp only [FunLike.coe_sum, FunLike.coe_smul, FunLike.coe_zero, Finset.sum_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, e, lp.single_apply] at hev
      rw [Finset.sum_eq_single k] at hev
      · simpa using hev
      · intro j _ hjk
        have hne : k.val ≠ j.val := fun heq ↦ hjk (Fin.ext heq.symm)
        simp [Pi.single_eq_of_ne hne]
      · intro hk_mem
        exact absurd (Finset.mem_univ k) hk_mem
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, N] at hle
    omega
  have hmem (t : ℝ) : Memℓp (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n * (Real.cos (((n : ℝ) + 1) * t) + 2))
      2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hgeom : Summable (fun n : ℕ ↦ (9 : ℝ) * ((1 / 16 : ℝ) ^ n)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 9
    refine hgeom.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by simp
    simp_rw [htwo, Real.rpow_two]
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    have hcos_le : (Real.cos (((n : ℝ) + 1) * t) + 2) ^ 2 ≤ 9 := by
      have h1 := Real.neg_one_le_cos (((n : ℝ) + 1) * t)
      have h2 := Real.cos_le_one (((n : ℝ) + 1) * t)
      nlinarith
    have hpow : ((1 / 4 : ℝ) ^ n) ^ 2 = (1 / 16 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hpow, mul_comm (9 : ℝ)]
    exact mul_le_mul_of_nonneg_left hcos_le (by positivity)
  let γ : ℝ → ℓ²(ℕ, ℝ) := fun t ↦
    ⟨fun n ↦ (1 / 4 : ℝ) ^ n * (Real.cos (((n : ℝ) + 1) * t) + 2), hmem t⟩
  have hlip : LipschitzWith 2 γ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro t s
    rw [dist_eq_norm, Real.dist_eq, NNReal.coe_ofNat]
    refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun F ↦ ?_
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by simp
    simp_rw [htwo, Real.rpow_two]
    have hterm (n : ℕ) : ‖(γ t - γ s) n‖ ^ 2 ≤ (1 / 4 : ℝ) ^ n * |t - s| ^ 2 := by
      rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
      have hsub_val : (γ t : ℕ → ℝ) n - (γ s : ℕ → ℝ) n =
          (1 / 4 : ℝ) ^ n * (Real.cos (((n : ℝ) + 1) * t) - Real.cos (((n : ℝ) + 1) * s)) := by
        change (1 / 4 : ℝ) ^ n * (Real.cos (((n : ℝ) + 1) * t) + 2) -
            (1 / 4 : ℝ) ^ n * (Real.cos (((n : ℝ) + 1) * s) + 2) = _
        ring
      have hcos := Real.abs_cos_sub_cos_le (((n : ℝ) + 1) * t) (((n : ℝ) + 1) * s)
      have hmul : (((n : ℝ) + 1) * t) - (((n : ℝ) + 1) * s) = ((n : ℝ) + 1) * (t - s) := by ring
      rw [hmul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hcos
      have hnat : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
        have hk : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
        exact_mod_cast hk
      have hbound : |(γ t : ℕ → ℝ) n - (γ s : ℕ → ℝ) n| ≤ (1 / 2 : ℝ) ^ n * |t - s| := by
        rw [hsub_val, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n)]
        calc (1 / 4 : ℝ) ^ n * |Real.cos (((n : ℝ) + 1) * t) - Real.cos (((n : ℝ) + 1) * s)|
            ≤ (1 / 4 : ℝ) ^ n * (((n : ℝ) + 1) * |t - s|) :=
              mul_le_mul_of_nonneg_left hcos (by positivity)
          _ ≤ (1 / 4 : ℝ) ^ n * ((2 : ℝ) ^ n * |t - s|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hnat (abs_nonneg _)) (by positivity)
          _ = (1 / 2 : ℝ) ^ n * |t - s| := by
              rw [← mul_assoc, ← mul_pow]; norm_num
      have hsq : |(γ t : ℕ → ℝ) n - (γ s : ℕ → ℝ) n| ^ 2 ≤ ((1 / 2 : ℝ) ^ n * |t - s|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hbound 2
      have hpow : ((1 / 2 : ℝ) ^ n * |t - s|) ^ 2 = (1 / 4 : ℝ) ^ n * |t - s| ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      exact hsq.trans_eq hpow
    have hsum_geom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have htsum : ∑' n : ℕ, (1 / 4 : ℝ) ^ n = 4 / 3 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    calc ∑ i ∈ F, ‖(γ t - γ s) i‖ ^ 2
        ≤ ∑ i ∈ F, ((1 / 4 : ℝ) ^ i * |t - s| ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i ∈ F, (1 / 4 : ℝ) ^ i) * |t - s| ^ 2 := by rw [Finset.sum_mul]
      _ ≤ (∑' i : ℕ, (1 / 4 : ℝ) ^ i) * |t - s| ^ 2 :=
          mul_le_mul_of_nonneg_right (hsum_geom.sum_le_tsum F (fun _ _ ↦ by positivity))
            (sq_nonneg _)
      _ = (4 / 3 : ℝ) * |t - s| ^ 2 := by rw [htsum]
      _ ≤ (2 * |t - s|) ^ 2 := by nlinarith [sq_nonneg |t - s|]
  obtain ⟨v, hv, hrep, hae⟩ :=
    lipschitzOnWith_isAbsolutelyContinuousOn_hilbert (zero_le_one : (0 : ℝ) ≤ 1)
      hlip.lipschitzOnWith
  refine ⟨hnot_fd, γ, hlip, ⟨v, hv, hrep⟩, fun t n ↦ ?_, ?_⟩
  · change 0 < (1 / 4 : ℝ) ^ n * (Real.cos (((n : ℝ) + 1) * t) + 2)
    have hcos := Real.neg_one_le_cos (((n : ℝ) + 1) * t)
    exact mul_pos (by positivity) (by linarith)
  · filter_upwards [hae] with t ⟨hdt, hle⟩
    rw [hdt.deriv]
    simpa using And.intro hdt hle

/-- **Non-differentiable zero-crossing witness**: on `[0, 1]`, the curves `w₁ t = t - 1 / 2` and
`w₂ t = 0` in `ℝ` are Bochner absolutely continuous, satisfy the inner-product inequality with
`α = 0` and `β = 1`, and yield a Bochner absolutely continuous norm difference `t ↦ ‖w₁ t - w₂ t‖`
which is non-differentiable at `t = 1 / 2` yet satisfies `deriv (fun s ↦ ‖w₁ s - w₂ s‖) t ≤ 1`
almost everywhere on `[0, 1]`. -/
theorem norm_sub_zero_crossing_witness :
    ∃ w₁ w₂ : ℝ → ℝ,
      IsAbsolutelyContinuousOn w₁ 0 1 ∧
      IsAbsolutelyContinuousOn w₂ 0 1 ∧
      IsAbsolutelyContinuousOn (fun t ↦ ‖w₁ t - w₂ t‖) 0 1 ∧
      ¬ DifferentiableAt ℝ (fun t ↦ ‖w₁ t - w₂ t‖) (1 / 2) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ⟪w₁ t - w₂ t, deriv w₁ t - deriv w₂ t⟫_ℝ ≤
          0 * ‖w₁ t - w₂ t‖ ^ 2 + 1 * ‖w₁ t - w₂ t‖) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        deriv (fun s ↦ ‖w₁ s - w₂ s‖) t ≤ 0 * ‖w₁ t - w₂ t‖ + 1 := by
  let w₁ : ℝ → ℝ := fun t ↦ t - 1 / 2
  let w₂ : ℝ → ℝ := fun _ ↦ 0
  have hw₁_lip : LipschitzWith 1 w₁ := LipschitzWith.mk_one fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    simp [w₁]
  have hw₁_ac : IsAbsolutelyContinuousOn w₁ 0 1 :=
    isAbsolutelyContinuousOn_of_lipschitzOnWith_hilbert zero_le_one hw₁_lip.lipschitzOnWith
  have hw₂_ac : IsAbsolutelyContinuousOn w₂ 0 1 :=
    ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp [w₂]⟩
  have hnorm_ac : IsAbsolutelyContinuousOn (fun t ↦ ‖w₁ t - w₂ t‖) 0 1 :=
    isAbsolutelyContinuousOn_norm_sub_hilbert zero_le_one hw₁_ac hw₂_ac
  have hnot_diff : ¬ DifferentiableAt ℝ (fun t ↦ ‖w₁ t - w₂ t‖) (1 / 2) := by
    intro hdiff
    have heq : (fun t ↦ ‖w₁ t - w₂ t‖) = fun t ↦ |t - 1 / 2| := by
      ext t; simp [w₁, w₂, Real.norm_eq_abs]
    rw [heq] at hdiff
    have hright : HasDerivWithinAt (fun t : ℝ ↦ |t - 1 / 2|) 1 (Ici (1 / 2 : ℝ)) (1 / 2) := by
      have hd : HasDerivWithinAt (fun t : ℝ ↦ t - 1 / 2) 1 (Ici (1 / 2 : ℝ)) (1 / 2) :=
        ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).hasDerivWithinAt
      refine hd.congr (fun t ht ↦ abs_of_nonneg (sub_nonneg.mpr ht)) (by norm_num)
    have hleft : HasDerivWithinAt (fun t : ℝ ↦ |t - 1 / 2|) (-1) (Iic (1 / 2 : ℝ)) (1 / 2) := by
      have hd :=
        ((hasDerivAt_const (1 / 2 : ℝ) (1 / 2 : ℝ)).sub
          (hasDerivAt_id (1 / 2 : ℝ))).hasDerivWithinAt (s := Iic (1 / 2 : ℝ))
      refine (hd.congr (fun t ht ↦ ?_) (by norm_num)).congr_deriv (by norm_num)
      change |t - 1 / 2| = 1 / 2 - t
      rw [abs_of_nonpos (sub_nonpos.mpr ht)]; ring
    have h1 := (hdiff.hasDerivAt.hasDerivWithinAt (s := Ici (1 / 2 : ℝ))).derivWithin
      (uniqueDiffWithinAt_Ici (1 / 2))
    have h2 := (hdiff.hasDerivAt.hasDerivWithinAt (s := Iic (1 / 2 : ℝ))).derivWithin
      (uniqueDiffWithinAt_Iic (1 / 2))
    rw [hright.derivWithin (uniqueDiffWithinAt_Ici (1 / 2))] at h1
    rw [hleft.derivWithin (uniqueDiffWithinAt_Iic (1 / 2))] at h2
    linarith
  have hineq : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ⟪w₁ t - w₂ t, deriv w₁ t - deriv w₂ t⟫_ℝ ≤ 0 * ‖w₁ t - w₂ t‖ ^ 2 + 1 * ‖w₁ t - w₂ t‖ := by
    refine Eventually.of_forall fun t ↦ ?_
    have hd1 : deriv w₁ t = 1 := ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).deriv
    have hd2 : deriv w₂ t = 0 := deriv_const t (0 : ℝ)
    simp only [w₁, w₂, sub_zero, hd1, hd2, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, zero_mul, one_mul, zero_add]
    exact le_abs_self _
  have hconc := ae_deriv_norm_sub_le_of_inner_sub_le zero_le_one hw₁_ac hw₂_ac
    (Eventually.of_forall fun _ ↦ zero_le_one) hineq
  exact ⟨w₁, w₂, hw₁_ac, hw₂_ac, hnorm_ac, hnot_diff, hineq, hconc⟩

/-- **Sharpness of `0 < deriv θ t` a.e. in monotone AC pullback**: the `1`-Lipschitz monotone ramp
`θ t = max (t - 1 / 2) 0` is `AbsolutelyContinuousOnInterval θ 0 1` and `MonotoneOn θ (Icc 0 1)`,
and `P u := u ≠ 0` holds almost everywhere on `Icc (θ 0) (θ 1) = Icc 0 (1 / 2)`, yet `P (θ t)`
fails on `[0, 1 / 2]` which has positive Lebesgue measure. -/
theorem ae_comp_monotoneOn_deriv_pos_sharpness :
    ∃ θ : ℝ → ℝ, ∃ P : ℝ → Prop,
      AbsolutelyContinuousOnInterval θ 0 1 ∧
      MonotoneOn θ (Icc 0 1) ∧
      (∀ᵐ u ∂volume.restrict (Icc (θ 0) (θ 1)), P u) ∧
      ¬ ∀ᵐ t ∂volume.restrict (Icc 0 1), P (θ t) := by
  let θ : ℝ → ℝ := fun t ↦ max (t - 1 / 2) 0
  let P : ℝ → Prop := fun u ↦ u ≠ 0
  have hθ_lip : LipschitzWith 1 θ := by
    refine LipschitzWith.mk_one fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    simpa only [θ] using le_trans (abs_max_sub_max_le_max (x - 1 / 2) 0 (y - 1 / 2) 0)
      (max_le (by rw [sub_sub_sub_cancel_right]) (by rw [sub_self, abs_zero]; exact abs_nonneg _))
  have hθ_ac : AbsolutelyContinuousOnInterval θ 0 1 := by
    simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      hθ_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hθ_mono : MonotoneOn θ (Icc 0 1) := fun x _ y _ hxy ↦
    max_le_max (sub_le_sub_right hxy _) le_rfl
  have hP_ae : ∀ᵐ u ∂volume.restrict (Icc (θ 0) (θ 1)), P u := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff, measure_singleton]
    exact hne.mono fun u hu _ ↦ hu
  refine ⟨θ, P, hθ_ac, hθ_mono, hP_ae, fun hbad ↦ ?_⟩
  have hzero : volume.restrict (Icc (0 : ℝ) 1) (Icc (0 : ℝ) (1 / 2)) = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hbad)
    simp only [Set.mem_ofPred_eq, not_not, P, θ]
    exact max_eq_right (sub_nonpos.mpr ht.2)
  rw [Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1)),
    Real.volume_Icc] at hzero
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) - 0) :=
    ENNReal.ofReal_pos.mpr (by norm_num)
  exact hpos.ne' hzero

/-- **Sharpness of `0 ≤ β t` a.e. in derivative comparison**: with `w₁ = 0`, `w₂ = 0`, `α = 0`, and
`β = -1` on `[0, 1]`, the inner-product hypothesis holds everywhere on `[0, 1]`, yet
`deriv (fun s ↦ ‖w₁ s - w₂ s‖) t ≤ α t * ‖w₁ t - w₂ t‖ + β t` fails almost everywhere on
`[0, 1]`. -/
theorem ae_deriv_norm_sub_le_beta_nonneg_sharpness :
    ∃ (w₁ w₂ : ℝ → ℝ) (α β : ℝ → ℝ),
      IsAbsolutelyContinuousOn w₁ 0 1 ∧
      IsAbsolutelyContinuousOn w₂ 0 1 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ⟪w₁ t - w₂ t, deriv w₁ t - deriv w₂ t⟫_ℝ ≤
          α t * ‖w₁ t - w₂ t‖ ^ 2 + β t * ‖w₁ t - w₂ t‖) ∧
      ¬ ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        deriv (fun s ↦ ‖w₁ s - w₂ s‖) t ≤ α t * ‖w₁ t - w₂ t‖ + β t := by
  let w : ℝ → ℝ := fun _ ↦ 0
  let α : ℝ → ℝ := fun _ ↦ 0
  let β : ℝ → ℝ := fun _ ↦ -1
  have hw_ac : IsAbsolutelyContinuousOn w 0 1 :=
    ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp [w]⟩
  refine ⟨w, w, α, β, hw_ac, hw_ac, Eventually.of_forall fun _ ↦ by simp [w, α, β],
    fun hbad ↦ ?_⟩
  have heq : volume.restrict (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) = 0 := by
    have hae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (0 : ℝ) ≤ -1 :=
      hbad.mono fun t ht ↦ by simpa [w, α, β] using ht
    rw [ae_iff] at hae
    have hsub : Icc (0 : ℝ) 1 ⊆ {t | ¬ (0 : ℝ) ≤ -1} := fun _ _ ↦ by norm_num
    exact measure_mono_null hsub hae
  rw [Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc] at heq
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 : ℝ) - 0) :=
    ENNReal.ofReal_pos.mpr (by norm_num)
  exact hpos.ne' heq

end Witnesses

end ODE
