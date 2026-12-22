/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.VariationalAnalysis.VectorFieldProj
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularSet.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.Analysis.ODE.HilbertAC
import PaperLib.Analysis.ODE.SqrtDissipation
import PaperLib.Optimization.VariationalAnalysis.ProxRegularSet.Hypomonotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sweeping Processes on Moving Prox-Regular Sets: Solutions, Stability, and Moreau Equivalence

Foundational theory of perturbed Moreau sweeping processes
$\dot{x}(t) \in -N^P(C(t); x(t)) + h(t)$ on moving uniformly $\rho$-prox-regular sets in real
Hilbert spaces (`ODE` namespace):

1. **Moving uniformly prox-regular sets** (`ODE.IsSweepingMovingSet`):
   families `C : ℝ → Set H` with nonempty uniformly `ρ`-prox-regular fibers (`0 < ρ ≤ ∞`) and
   Hausdorff excess bounded by an AC variation `v : ℝ → ℝ` on `[T₀, T]`, with constant closed
   convex sets (`const_convex`), AC translations (`translate`), monotone AC reparametrizations
   (`comp_monotoneOn`), and density-closedness viability recovery (`mem_of_ae_mem`).
2. **Perturbed sweeping process solutions** (`ODE.IsSweepingSolOn`):
   Bochner AC curves `x` with
   `h t - deriv x t ∈ PaperLib.Optimization.proximalNormalCone (C t) (x t)` a.e. on `[T₀, T]`,
   pointwise viability for `T₀ < T` (`mem`), and translation invariance (`translate_iff`).
3. **Grönwall AC comparison & ball-geometry hypomonotonicity**:
   signed-coefficient Grönwall comparison (`ODE.gronwall_ac_le`) and the ball-geometry lemma
   (`ODE.inner_le_of_hypomonotone_sub`).
4. **Universal velocity bound, two-shift energy inequality, and uniqueness**:
   Edmond–Thibault bound `‖deriv x t - h t‖ ≤ ‖h t‖ + |deriv v t|` a.e. via left difference
   quotients (`ODE.IsSweepingSolOn.ae_norm_deriv_sub_le`), translated energy inequality
   (`ODE.IsSweepingSolOn.ae_deriv_half_norm_sq_sub_le_of_translate`), and uniqueness
   (`ODE.IsSweepingSolOn.eqOn_of_eq`).
5. **Slow-solution and projected-flow equivalence for fixed closed convex sets**:
   normal-cone projection (`ODE.normalConeProj`), Moreau polar-cone decomposition
   (`ODE.moreau_decomp_normalConeProj_vectorFieldProj`), and equivalence with slow and projected
   solutions (`ODE.isSweepingSolOn_const_tfae`).
6. **Nonconvex, fixed-convex, and sharpness witnesses**.

## Main declarations

- `ODE.IsSweepingMovingSet` (`_def`, `_iff`, `.le`, `.ac`, `.pos`, `.nonempty`,
  `.isUniformlyProxRegular`, `.isClosed`, `.dist_le`, `.const_convex`, `.translate`,
  `.ae_deriv_translate`, `.comp_monotoneOn`, `.mem_of_ae_mem`).
- `ODE.IsSweepingSolOn` (`_def`, `_iff`, `.ac`, `.ae_mem_proximalNormalCone`, `.mem`,
  `.translate_iff`, `.ae_norm_deriv_sub_le`, `.ae_norm_deriv_sub_le_of_translate`,
  `.ae_deriv_half_norm_sq_sub_le_of_translate`, `.eqOn_of_eq`).
- `ODE.gronwall_ac_le`, `ODE.inner_le_of_hypomonotone_sub`.
- `ODE.normalConeProj` (`_def`, `_of_notMem`, `_eq_hilbertProjection`, `_mem`,
  `_eq_nearestPointProj`, `eq_normalConeProj_iff`, `_zero`),
  `ODE.moreau_decomp_normalConeProj_vectorFieldProj`, `ODE.isSweepingSolOn_const_iff_slow`,
  `ODE.isSweepingSolOn_const_iff_vectorFieldProj`, `ODE.isSweepingSolOn_const_tfae`.
- `ODE.sweepingMovingSet_compl_ball_translate_witness`,
  `ODE.sweepingSolOn_nonneg_real_slow_witness`,
  `ODE.sweepingSolOn_mem_degenerate_interval_counterexample`,
  `ODE.sweepingSolOn_nonunique_nonintegrable_counterexample`.

## References

* Emilio Vilches, *Well-posedness for integro-differential sweeping processes of Volterra type*,
  arXiv:2404.07279 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace ODE

/-! ### 1. Moving Uniformly Prox-Regular Sets -/

section MovingSets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A family `C : ℝ → Set H` is a *moving uniformly `ρ`-prox-regular set* on `[T₀, T]` with
variation `v : ℝ → ℝ` if `T₀ ≤ T`, `v` is Bochner AC on `[T₀, T]`, `0 < ρ`, each `C t`
(`t ∈ Icc T₀ T`) is nonempty and uniformly `ρ`-prox-regular, and the Hausdorff excess from `C t`
to `C s` is at most `|v t - v s|`. -/
def IsSweepingMovingSet (C : ℝ → Set H) (v : ℝ → ℝ) (ρ : ℝ≥0∞) (T₀ T : ℝ) : Prop :=
  T₀ ≤ T ∧ IsAbsolutelyContinuousOn v T₀ T ∧ 0 < ρ ∧
    (∀ t ∈ Icc T₀ T, (C t).Nonempty ∧ PaperLib.Optimization.IsUniformlyProxRegular (C t) ρ) ∧
    ∀ s ∈ Icc T₀ T, ∀ t ∈ Icc T₀ T, ∀ x ∈ C t, ∃ y ∈ C s, ‖x - y‖ ≤ |v t - v s|

/-- Definitional unfolding of `ODE.IsSweepingMovingSet`. -/
theorem isSweepingMovingSet_def (C : ℝ → Set H) (v : ℝ → ℝ) (ρ : ℝ≥0∞) (T₀ T : ℝ) :
    IsSweepingMovingSet C v ρ T₀ T =
      (T₀ ≤ T ∧ IsAbsolutelyContinuousOn v T₀ T ∧ 0 < ρ ∧
        (∀ t ∈ Icc T₀ T, (C t).Nonempty ∧ PaperLib.Optimization.IsUniformlyProxRegular (C t) ρ) ∧
        ∀ s ∈ Icc T₀ T, ∀ t ∈ Icc T₀ T, ∀ x ∈ C t, ∃ y ∈ C s, ‖x - y‖ ≤ |v t - v s|) := rfl

/-- Logical characterization of `ODE.IsSweepingMovingSet`. -/
@[simp, grind =]
theorem isSweepingMovingSet_iff {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞} {T₀ T : ℝ} :
    IsSweepingMovingSet C v ρ T₀ T ↔
      T₀ ≤ T ∧ IsAbsolutelyContinuousOn v T₀ T ∧ 0 < ρ ∧
        (∀ t ∈ Icc T₀ T, (C t).Nonempty ∧ PaperLib.Optimization.IsUniformlyProxRegular (C t) ρ) ∧
        ∀ s ∈ Icc T₀ T, ∀ t ∈ Icc T₀ T, ∀ x ∈ C t, ∃ y ∈ C s, ‖x - y‖ ≤ |v t - v s| := Iff.rfl

/-- Time-interval order `T₀ ≤ T` from `ODE.IsSweepingMovingSet`. -/
theorem IsSweepingMovingSet.le {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞} {T₀ T : ℝ}
    (hC : IsSweepingMovingSet C v ρ T₀ T) : T₀ ≤ T := hC.1

/-- Absolute continuity of `v` from `ODE.IsSweepingMovingSet`. -/
theorem IsSweepingMovingSet.ac {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞} {T₀ T : ℝ}
    (hC : IsSweepingMovingSet C v ρ T₀ T) : IsAbsolutelyContinuousOn v T₀ T := hC.2.1

/-- Positivity of `ρ` from `ODE.IsSweepingMovingSet`. -/
theorem IsSweepingMovingSet.pos {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞} {T₀ T : ℝ}
    (hC : IsSweepingMovingSet C v ρ T₀ T) : 0 < ρ := hC.2.2.1

/-- Nonemptiness of `C t` (`t ∈ Icc T₀ T`) from `ODE.IsSweepingMovingSet`. -/
theorem IsSweepingMovingSet.nonempty {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞} {T₀ T : ℝ}
    (hC : IsSweepingMovingSet C v ρ T₀ T) {t : ℝ} (ht : t ∈ Icc T₀ T) : (C t).Nonempty :=
  (hC.2.2.2.1 t ht).1

/-- Uniform `ρ`-prox-regularity of `C t` (`t ∈ Icc T₀ T`) from `ODE.IsSweepingMovingSet`. -/
theorem IsSweepingMovingSet.isUniformlyProxRegular {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞}
    {T₀ T : ℝ} (hC : IsSweepingMovingSet C v ρ T₀ T) {t : ℝ} (ht : t ∈ Icc T₀ T) :
    PaperLib.Optimization.IsUniformlyProxRegular (C t) ρ := (hC.2.2.2.1 t ht).2

/-- Closedness of `C t` (`t ∈ Icc T₀ T`) from `ODE.IsSweepingMovingSet`. -/
theorem IsSweepingMovingSet.isClosed {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞} {T₀ T : ℝ}
    (hC : IsSweepingMovingSet C v ρ T₀ T) {t : ℝ} (ht : t ∈ Icc T₀ T) : IsClosed (C t) :=
  (hC.isUniformlyProxRegular ht).isClosed

/-- Hausdorff excess bound from `C t` to `C s` (`s, t ∈ Icc T₀ T`). -/
theorem IsSweepingMovingSet.dist_le {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞} {T₀ T : ℝ}
    (hC : IsSweepingMovingSet C v ρ T₀ T) {s t : ℝ} (hs : s ∈ Icc T₀ T) (ht : t ∈ Icc T₀ T)
    {x : H} (hx : x ∈ C t) : ∃ y ∈ C s, ‖x - y‖ ≤ |v t - v s| := hC.2.2.2.2 s hs t ht x hx

/-- Any fixed nonempty closed convex set `C₀` defines a moving uniformly `ρ`-prox-regular set with
zero variation `v = fun _ ↦ 0` for every `0 < ρ : ℝ≥0∞` (including `ρ = ⊤`). -/
theorem IsSweepingMovingSet.const_convex {C₀ : Set H} (hne : C₀.Nonempty) (hcl : IsClosed C₀)
    (hconv : Convex ℝ C₀) {ρ : ℝ≥0∞} (hρ : 0 < ρ) {T₀ T : ℝ} (hT : T₀ ≤ T) :
    IsSweepingMovingSet (fun _ ↦ C₀) (fun _ ↦ 0) ρ T₀ T :=
  ⟨hT, ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp⟩, hρ,
    fun _ _ ↦ ⟨hne, PaperLib.Optimization.isUniformlyProxRegular_of_convex hcl hconv hρ⟩,
    fun _ _ _ _ x hx ↦ ⟨x, hx, by simp⟩⟩

private lemma isAbsolutelyContinuousOn_deriv_of_complete {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsAbsolutelyContinuousOn γ a b) :
    IntervalIntegrable (deriv γ) volume a b ∧
      ∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, deriv γ s := by
  obtain ⟨v, hv, hrep⟩ := hγ
  have hae : ∀ᵐ s ∂volume.restrict (Icc a b), deriv γ s = v s :=
    (IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv hrep).mono fun s hs ↦ hs.deriv
  refine ⟨hv.congr_ae (uIoc_of_le hab ▸
    Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae)),
    fun t ht ↦ ?_⟩
  rw [hrep t ht]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hae
  filter_upwards [hae] with s hs hmem
  rw [uIoc_of_le ht.1] at hmem; exact (hs ⟨hmem.1.le, hmem.2.trans ht.2⟩).symm

/-- Almost-everywhere derivative formula for the variation integral
`t ↦ ∫ s in T₀..t, |deriv v s| + ‖deriv z s‖` of a translated moving set. -/
theorem IsSweepingMovingSet.ae_deriv_translate [CompleteSpace H] {v : ℝ → ℝ} {z : ℝ → H}
    {T₀ T : ℝ} (hT : T₀ ≤ T) (hv : IsAbsolutelyContinuousOn v T₀ T)
    (hz : IsAbsolutelyContinuousOn z T₀ T) :
    ∀ᵐ t ∂volume.restrict (Icc T₀ T),
      deriv (fun r ↦ ∫ s in T₀..r, |deriv v s| + ‖deriv z s‖) t = |deriv v t| + ‖deriv z t‖ := by
  have hw := (isAbsolutelyContinuousOn_deriv_of_complete hT hv).1.norm.add
    (isAbsolutelyContinuousOn_deriv_of_complete hT hz).1.norm
  exact (IsAbsolutelyContinuousOn.ae_hasDerivAt hT hw
    (γ := fun r ↦ ∫ s in T₀..r, |deriv v s| + ‖deriv z s‖) (fun _ _ ↦ by simp)).mono
    fun _ ht ↦ ht.deriv

/-- Translating a moving uniformly `ρ`-prox-regular set by a Bochner AC curve `z : ℝ → H` yields
a moving uniformly `ρ`-prox-regular set with variation
`t ↦ ∫ s in T₀..t, |deriv v s| + ‖deriv z s‖`. -/
theorem IsSweepingMovingSet.translate [CompleteSpace H] {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞}
    {T₀ T : ℝ} (hC : IsSweepingMovingSet C v ρ T₀ T) {z : ℝ → H}
    (hz : IsAbsolutelyContinuousOn z T₀ T) :
    IsSweepingMovingSet (fun t ↦ (· + z t) '' C t)
      (fun t ↦ ∫ s in T₀..t, |deriv v s| + ‖deriv z s‖) ρ T₀ T := by
  obtain ⟨hv_int, hv_rep⟩ := isAbsolutelyContinuousOn_deriv_of_complete hC.le hC.ac
  obtain ⟨hz_int, hz_rep⟩ := isAbsolutelyContinuousOn_deriv_of_complete hC.le hz
  have hw_int : IntervalIntegrable (fun s ↦ |deriv v s| + ‖deriv z s‖) volume T₀ T :=
    hv_int.norm.add hz_int.norm
  let vTil : ℝ → ℝ := fun t ↦ ∫ s in T₀..t, |deriv v s| + ‖deriv z s‖
  have hle_ord : ∀ a b : ℝ, a ∈ Icc T₀ T → b ∈ Icc T₀ T → a ≤ b →
      |v b - v a| + ‖z b - z a‖ ≤ |vTil b - vTil a| := fun a b ha hb hab ↦ by
    have hsub_ab : uIcc a b ⊆ uIcc T₀ T :=
      (uIcc_of_le hab ▸ uIcc_of_le hC.le ▸ Icc_subset_Icc ha.1 hb.2)
    have hsub_a : uIcc T₀ a ⊆ uIcc T₀ T :=
      (uIcc_of_le ha.1 ▸ uIcc_of_le hC.le ▸ Icc_subset_Icc_right ha.2)
    have hsub_b : uIcc T₀ b ⊆ uIcc T₀ T :=
      (uIcc_of_le hb.1 ▸ uIcc_of_le hC.le ▸ Icc_subset_Icc_right hb.2)
    have hv_sub : |v b - v a| ≤ ∫ u in a..b, |deriv v u| := by
      rw [hv_rep b hb, hv_rep a ha, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hv_int.mono_set hsub_b)
          (hv_int.mono_set hsub_a), ← Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := deriv v) hab
    have hz_sub : ‖z b - z a‖ ≤ ∫ u in a..b, ‖deriv z u‖ := by
      rw [hz_rep b hb, hz_rep a ha, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hz_int.mono_set hsub_b)
          (hz_int.mono_set hsub_a)]
      exact intervalIntegral.norm_integral_le_integral_norm (f := deriv z) hab
    have hvTil_eq : vTil b - vTil a = (∫ u in a..b, |deriv v u|) + ∫ u in a..b, ‖deriv z u‖ := by
      have hadd := intervalIntegral.integral_add (hv_int.norm.mono_set hsub_ab)
        (hz_int.norm.mono_set hsub_ab)
      simp only [Real.norm_eq_abs] at hadd; dsimp only [vTil]
      rw [intervalIntegral.integral_interval_sub_left (hw_int.mono_set hsub_b)
        (hw_int.mono_set hsub_a), hadd]
    have hvTil_nn : 0 ≤ vTil b - vTil a := by
      rw [hvTil_eq]; exact add_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _)
        (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
    rw [abs_of_nonneg hvTil_nn, hvTil_eq]; exact add_le_add hv_sub hz_sub
  refine ⟨hC.le, ⟨fun s ↦ |deriv v s| + ‖deriv z s‖, hw_int, fun t _ ↦ by simp⟩, hC.pos,
    fun t ht ↦ ⟨(hC.nonempty ht).image _,
      (PaperLib.Optimization.isUniformlyProxRegular_translate_iff (C t) (z t) ρ).mpr
        (hC.isUniformlyProxRegular ht)⟩, ?_⟩
  rintro s hs t ht _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := hC.dist_le hs ht hx
  refine ⟨y + z s, ⟨y, hy, rfl⟩, ?_⟩
  have htri : ‖(x + z t) - (y + z s)‖ ≤ |v t - v s| + ‖z t - z s‖ := by
    rw [show (x + z t) - (y + z s) = (x - y) + (z t - z s) by abel]
    exact (norm_add_le _ _).trans (add_le_add hxy le_rfl)
  refine htri.trans ?_
  rcases le_total s t with hst | hts
  · exact hle_ord s t hs ht hst
  · rw [abs_sub_comm (v t) (v s), norm_sub_rev (z t) (z s), abs_sub_comm (vTil t) (vTil s)]
    exact hle_ord t s ht hs hts

/-- Precomposing a moving uniformly `ρ`-prox-regular set with a monotone Bochner AC time change
`φ : ℝ → ℝ` mapping `[a, b]` into `[T₀, T]` preserves `ODE.IsSweepingMovingSet`. -/
theorem IsSweepingMovingSet.comp_monotoneOn {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞} {T₀ T : ℝ}
    (hC : IsSweepingMovingSet C v ρ T₀ T) {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ_ac : IsAbsolutelyContinuousOn φ a b) (hφ_mono : MonotoneOn φ (Icc a b))
    (hφ_map : MapsTo φ (Icc a b) (Icc T₀ T)) :
    IsSweepingMovingSet (C ∘ φ) (v ∘ φ) ρ a b := by
  have hv_sub : IsAbsolutelyContinuousOn v (φ a) (φ b) :=
    hC.ac.mono (hφ_map ⟨le_rfl, hab⟩).1 (hφ_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
      (hφ_map ⟨hab, le_rfl⟩).2
  exact ⟨hab, isAbsolutelyContinuousOn_comp_monotoneOn hab
      (hφ_ac.absolutelyContinuousOnInterval hab) hφ_mono hv_sub, hC.pos,
    fun t ht ↦ ⟨hC.nonempty (hφ_map ht), hC.isUniformlyProxRegular (hφ_map ht)⟩,
    fun s hs t ht x hx ↦ hC.dist_le (hφ_map hs) (hφ_map ht) hx⟩

private lemma volume_Icc_inter_ball_pos {T₀ T t r : ℝ} (hT : T₀ < T) (ht : t ∈ Icc T₀ T)
    (hr : 0 < r) : 0 < volume (Icc T₀ T ∩ Metric.ball t r) := by
  rcases ht.2.eq_or_lt with htT | htT
  · rw [htT]
    have hsub : Icc (max T₀ (T - r / 2)) T ⊆ Icc T₀ T ∩ Metric.ball T r := fun s hs ↦
      ⟨⟨(le_max_left _ _).trans hs.1, hs.2⟩, by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
        linarith [le_max_right T₀ (T - r / 2), hs.1]⟩
    have hpos : 0 < volume (Icc (max T₀ (T - r / 2)) T) := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hT (by linarith)))
    exact hpos.trans_le (measure_mono hsub)
  · have hsub : Icc t (min T (t + r / 2)) ⊆ Icc T₀ T ∩ Metric.ball t r := fun s hs ↦
      ⟨⟨ht.1.trans hs.1, hs.2.trans (min_le_left _ _)⟩, by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2.trans (min_le_right T (t + r / 2))]⟩
    have hpos : 0 < volume (Icc t (min T (t + r / 2))) := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min htT (by linarith)))
    exact hpos.trans_le (measure_mono hsub)

/-- If `x` is continuous on `[T₀, T]` (`T₀ < T`) and `x t ∈ C t` a.e. on `Icc T₀ T` for a moving
uniformly prox-regular set `C`, then `x t ∈ C t` for every `t ∈ Icc T₀ T`. -/
theorem IsSweepingMovingSet.mem_of_ae_mem {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞} {T₀ T : ℝ}
    (hC : IsSweepingMovingSet C v ρ T₀ T) (hT : T₀ < T) {x : ℝ → H}
    (hx_cont : ContinuousOn x (Icc T₀ T))
    (hx_ae : ∀ᵐ s ∂volume.restrict (Icc T₀ T), x s ∈ C s) :
    ∀ t ∈ Icc T₀ T, x t ∈ C t := by
  intro t ht
  have hnull : volume.restrict (Icc T₀ T) {s | x s ∉ C s} = 0 := ae_iff.mp hx_ae
  have hex : ∀ n : ℕ, ∃ s ∈ Icc T₀ T, dist s t < 1 / ((n : ℝ) + 1) ∧ x s ∈ C s := fun n ↦ by
    by_contra hnone; push Not at hnone
    have hU_zero : volume.restrict (Icc T₀ T) (Icc T₀ T ∩ Metric.ball t (1 / ((n : ℝ) + 1))) = 0 :=
      measure_mono_null (fun s hs ↦ hnone s hs.1 hs.2) hnull
    rw [Measure.restrict_apply (measurableSet_Icc.inter measurableSet_ball),
      inter_eq_left.mpr inter_subset_left] at hU_zero
    exact (volume_Icc_inter_ball_pos hT ht (by positivity)).ne' hU_zero
  choose s hs_mem hs_dist hx_mem using hex
  choose y hy_mem hy_norm using fun n ↦ hC.dist_le ht (hs_mem n) (hx_mem n)
  have hs_lim : Tendsto s atTop (𝓝 t) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hs_dist n).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
  have hs_within := tendsto_nhdsWithin_iff.mpr ⟨hs_lim, Eventually.of_forall hs_mem⟩
  have hy_lim : Tendsto y atTop (𝓝 (x t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n ↦ |v (s n) - v t|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, abs_zero] using
        ((((hC.ac.continuousOn hC.le) t ht).tendsto.comp hs_within).sub_const (v t)).abs
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp ((hx_cont t ht).tendsto.comp hs_within)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [add_zero] using h1.add h2)
    calc ‖y n - x t‖ ≤ ‖y n - x (s n)‖ + ‖x (s n) - x t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖x (s n) - y n‖ + ‖x (s n) - x t‖ := by rw [norm_sub_rev]
      _ ≤ |v (s n) - v t| + ‖x (s n) - x t‖ := add_le_add (hy_norm n) le_rfl
  exact (hC.isClosed ht).mem_of_tendsto hy_lim (Eventually.of_forall hy_mem)

end MovingSets

/-! ### 2. Perturbed Sweeping Process Solutions -/

section SweepingSolutions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A curve `x : ℝ → H` is a *perturbed sweeping process solution* on `[T₀, T]` for `(C, h)` if
`x` is Bochner AC on `[T₀, T]` and
`h t - deriv x t ∈ PaperLib.Optimization.proximalNormalCone (C t) (x t)` a.e. on `Icc T₀ T`. -/
def IsSweepingSolOn (C : ℝ → Set H) (h : ℝ → H) (T₀ T : ℝ) (x : ℝ → H) : Prop :=
  IsAbsolutelyContinuousOn x T₀ T ∧
    ∀ᵐ t ∂volume.restrict (Icc T₀ T),
      h t - deriv x t ∈ PaperLib.Optimization.proximalNormalCone (C t) (x t)

/-- Definitional unfolding of `ODE.IsSweepingSolOn`. -/
theorem isSweepingSolOn_def (C : ℝ → Set H) (h : ℝ → H) (T₀ T : ℝ) (x : ℝ → H) :
    IsSweepingSolOn C h T₀ T x =
      (IsAbsolutelyContinuousOn x T₀ T ∧
        ∀ᵐ t ∂volume.restrict (Icc T₀ T),
          h t - deriv x t ∈ PaperLib.Optimization.proximalNormalCone (C t) (x t)) := rfl

/-- Logical characterization of `ODE.IsSweepingSolOn`. -/
@[simp, grind =]
theorem isSweepingSolOn_iff {C : ℝ → Set H} {h : ℝ → H} {T₀ T : ℝ} {x : ℝ → H} :
    IsSweepingSolOn C h T₀ T x ↔
      IsAbsolutelyContinuousOn x T₀ T ∧
        ∀ᵐ t ∂volume.restrict (Icc T₀ T),
          h t - deriv x t ∈ PaperLib.Optimization.proximalNormalCone (C t) (x t) := Iff.rfl

/-- Bochner absolute continuity of a sweeping process solution. -/
theorem IsSweepingSolOn.ac {C : ℝ → Set H} {h : ℝ → H} {T₀ T : ℝ} {x : ℝ → H}
    (hx : IsSweepingSolOn C h T₀ T x) : IsAbsolutelyContinuousOn x T₀ T := hx.1

/-- Almost-everywhere proximal-normal inclusion along a sweeping process solution. -/
theorem IsSweepingSolOn.ae_mem_proximalNormalCone {C : ℝ → Set H} {h : ℝ → H} {T₀ T : ℝ}
    {x : ℝ → H} (hx : IsSweepingSolOn C h T₀ T x) :
    ∀ᵐ t ∂volume.restrict (Icc T₀ T),
      h t - deriv x t ∈ PaperLib.Optimization.proximalNormalCone (C t) (x t) := hx.2

/-- Viability along a sweeping process solution on `[T₀, T]` (`T₀ < T`): `x t ∈ C t` for all
`t ∈ Icc T₀ T`. -/
theorem IsSweepingSolOn.mem {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞} {T₀ T : ℝ}
    (hC : IsSweepingMovingSet C v ρ T₀ T) (hT : T₀ < T) {h : ℝ → H} {x : ℝ → H}
    (hx : IsSweepingSolOn C h T₀ T x) : ∀ t ∈ Icc T₀ T, x t ∈ C t :=
  hC.mem_of_ae_mem hT (hx.ac.continuousOn hC.le)
    (hx.ae_mem_proximalNormalCone.mono fun _ ht ↦
      (PaperLib.Optimization.mem_proximalNormalCone_iff.mp ht).1)

/-- Translation invariance of perturbed sweeping process solutions under a Bochner AC shift
`z : ℝ → H`. -/
theorem IsSweepingSolOn.translate_iff [CompleteSpace H] (C : ℝ → Set H) (h z : ℝ → H)
    (T₀ T : ℝ) (x : ℝ → H) (hz : IsAbsolutelyContinuousOn z T₀ T) :
    IsSweepingSolOn (fun t ↦ (· + z t) '' C t) h T₀ T x ↔
      IsSweepingSolOn C (fun t ↦ h t - deriv z t) T₀ T (fun t ↦ x t - z t) := by
  have hac_iff : IsAbsolutelyContinuousOn x T₀ T ↔
      IsAbsolutelyContinuousOn (fun t ↦ x t - z t) T₀ T :=
    ⟨fun hx ↦ isAbsolutelyContinuousOn_sub hx hz, fun hxz ↦ by
      simpa only [sub_add_cancel] using isAbsolutelyContinuousOn_add hxz hz⟩
  rcases le_or_gt T₀ T with hT | hT
  · constructor
    · rintro ⟨hx_ac, hx_ae⟩
      refine ⟨hac_iff.mp hx_ac, ?_⟩
      filter_upwards [hx_ac.ae_hasDerivAt_deriv hT, hz.ae_hasDerivAt_deriv hT, hx_ae]
        with t hdx hdz hmem
      have hd : deriv (fun s ↦ x s - z s) t = deriv x t - deriv z t := (hdx.sub hdz).deriv
      rw [hd, show (h t - deriv z t) - (deriv x t - deriv z t) = h t - deriv x t by abel]
      rwa [show x t = (x t - z t) + z t by abel,
        PaperLib.Optimization.proximalNormalCone_translate] at hmem
    · rintro ⟨hxz_ac, hxz_ae⟩
      have hx_ac := hac_iff.mpr hxz_ac
      refine ⟨hx_ac, ?_⟩
      filter_upwards [hx_ac.ae_hasDerivAt_deriv hT, hz.ae_hasDerivAt_deriv hT, hxz_ae]
        with t hdx hdz hmem
      have hd : deriv (fun s ↦ x s - z s) t = deriv x t - deriv z t := (hdx.sub hdz).deriv
      rw [hd, show (h t - deriv z t) - (deriv x t - deriv z t) = h t - deriv x t by abel] at hmem
      rw [show x t = (x t - z t) + z t by abel, PaperLib.Optimization.proximalNormalCone_translate]
      exact hmem
  · have hvol : volume.restrict (Icc T₀ T) = 0 := by
      rw [Icc_eq_empty_of_lt hT, Measure.restrict_empty]
    simp only [isSweepingSolOn_iff, hac_iff, hvol, ae_zero, Filter.eventually_bot, and_true]

end SweepingSolutions

/-! ### 3. Grönwall AC Comparison and Ball-Geometry Hypomonotonicity -/

section GronwallAndHypomonotone

/-- **Bochner absolutely continuous Grönwall comparison**: if `T₀ ≤ T`, `ϑ` is Bochner AC on
`[T₀, T]`, `ε` and `γ` are integrable on `Icc T₀ T`, and `deriv ϑ t ≤ ε t + γ t * ϑ t` a.e. on
`Icc T₀ T` (without sign restrictions on `ϑ`, `ε`, or `γ`), then for every `t ∈ Icc T₀ T`,
`ϑ t ≤ ϑ T₀ * Real.exp (∫ s in T₀..t, γ s) + ∫ s in T₀..t, ε s * Real.exp (∫ τ in s..t, γ τ)`.
-/
theorem gronwall_ac_le {ϑ ε γ : ℝ → ℝ} {T₀ T : ℝ} (hT : T₀ ≤ T)
    (hϑ : IsAbsolutelyContinuousOn ϑ T₀ T) (hε : IntegrableOn ε (Icc T₀ T))
    (hγ : IntegrableOn γ (Icc T₀ T))
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc T₀ T), deriv ϑ t ≤ ε t + γ t * ϑ t) :
    ∀ t ∈ Icc T₀ T,
      ϑ t ≤ ϑ T₀ * Real.exp (∫ s in T₀..t, γ s) +
        ∫ s in T₀..t, ε s * Real.exp (∫ τ in s..t, γ τ) := by
  intro t ht
  have hγ_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hγ
  have hε_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hε
  let Γ : ℝ → ℝ := fun r ↦ ∫ s in T₀..r, γ s
  let E : ℝ → ℝ := fun r ↦ Real.exp (-Γ r)
  let W : ℝ → ℝ := fun r ↦ ϑ r * E r
  have hΓ_ac : IsAbsolutelyContinuousOn Γ T₀ T := ⟨γ, hγ_int, fun r _ ↦ by simp [Γ]⟩
  have hE_aci : AbsolutelyContinuousOnInterval E T₀ T :=
    (hΓ_ac.absolutelyContinuousOnInterval hT).comp_of_contDiffAt fun _ _ ↦
      (Real.contDiff_exp.comp contDiff_neg).contDiffAt
  have hW_aci : AbsolutelyContinuousOnInterval W T₀ T :=
    (hϑ.absolutelyContinuousOnInterval hT).mul hE_aci
  have hsub_t : uIcc T₀ t ⊆ uIcc T₀ T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hW_t : AbsolutelyContinuousOnInterval W T₀ t := hW_aci.mono hsub_t
  have hW_deriv : ∀ᵐ s ∂volume.restrict (Icc T₀ t), deriv W s ≤ ε s * E s := by
    have hsub_icc : Icc T₀ t ⊆ Icc T₀ T := Icc_subset_Icc_right ht.2
    have hae_Γ : ∀ᵐ s ∂volume.restrict (Icc T₀ T), HasDerivAt Γ (γ s) s :=
      IsAbsolutelyContinuousOn.ae_hasDerivAt hT hγ_int (fun _ _ ↦ by simp [Γ])
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc (hϑ.ae_hasDerivAt_deriv hT),
      ae_restrict_of_ae_restrict_of_subset hsub_icc hae_Γ,
      ae_restrict_of_ae_restrict_of_subset hsub_icc hderiv] with s hdϑ hdΓ hs_le
    have hdE : HasDerivAt E (-γ s * E s) s := by
      simpa only [E, Pi.neg_apply, mul_comm] using hdΓ.neg.exp
    have hdW : HasDerivAt W ((deriv ϑ s - γ s * ϑ s) * E s) s :=
      (hdϑ.mul hdE).congr_deriv (by ring)
    rw [hdW.deriv]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hint_le : W t - W T₀ ≤ ∫ s in T₀..t, ε s * E s := by
    rw [← hW_t.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict ht.1 hW_t.intervalIntegrable_deriv
      ((hε_int.mono_set hsub_t).mul_continuousOn (hE_aci.continuousOn.mono hsub_t)) hW_deriv
  have hmul := mul_le_mul_of_nonneg_left hint_le (Real.exp_pos (Γ t)).le
  have hlhs_eq : Real.exp (Γ t) * (W t - W T₀) = ϑ t - ϑ T₀ * Real.exp (Γ t) := by
    have hWT₀ : W T₀ = ϑ T₀ := by simp [W, E, Γ]
    rw [hWT₀]
    calc Real.exp (Γ t) * (ϑ t * Real.exp (-Γ t) - ϑ T₀)
        = ϑ t * (Real.exp (Γ t) * Real.exp (-Γ t)) - ϑ T₀ * Real.exp (Γ t) := by ring
      _ = ϑ t - ϑ T₀ * Real.exp (Γ t) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hrhs_eq : Real.exp (Γ t) * ∫ s in T₀..t, ε s * E s =
      ∫ s in T₀..t, ε s * Real.exp (∫ τ in s..t, γ τ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hsub_s : uIcc T₀ s ⊆ uIcc T₀ T :=
      (uIcc_of_le hs.1 ▸ uIcc_of_le hT ▸ Icc_subset_Icc_right (hs.2.trans ht.2))
    have hΓ_diff : Γ t - Γ s = ∫ τ in s..t, γ τ :=
      intervalIntegral.integral_interval_sub_left (hγ_int.mono_set hsub_t) (hγ_int.mono_set hsub_s)
    dsimp only [E]; rw [← hΓ_diff, mul_left_comm, ← Real.exp_add, sub_eq_add_neg]
  rw [hlhs_eq, hrhs_eq] at hmul; linarith

/-- **Ball-geometry hypomonotonicity translation lemma**: if `0 < ρ : ℝ≥0∞`, `‖w‖ ≤ 2`, and
`⟪w, c⟫_ℝ ≤ (ρ⁻¹).toReal * ‖c‖ ^ 2`, then `⟪w, a⟫_ℝ ≤ (ρ⁻¹).toReal * ‖a‖ ^ 2 + 2 * ‖a - c‖`. -/
theorem inner_le_of_hypomonotone_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ : ℝ≥0∞} (hρ : 0 < ρ) {w a c : H} (hw : ‖w‖ ≤ 2)
    (hc : ⟪w, c⟫_ℝ ≤ (ρ⁻¹).toReal * ‖c‖ ^ 2) :
    ⟪w, a⟫_ℝ ≤ (ρ⁻¹).toReal * ‖a‖ ^ 2 + 2 * ‖a - c‖ := by
  by_cases htop : ρ = ⊤
  · subst htop
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_mul, zero_add] at hc ⊢
    calc ⟪w, a⟫_ℝ = ⟪w, c⟫_ℝ + ⟪w, a - c⟫_ℝ := by rw [← inner_add_right, add_sub_cancel]
      _ ≤ 0 + ‖w‖ * ‖a - c‖ := add_le_add hc (real_inner_le_norm w (a - c))
      _ ≤ 2 * ‖a - c‖ := by rw [zero_add]; exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  · let r : ℝ := (ρ⁻¹).toReal
    have hr_pos : 0 < r := by
      dsimp only [r]; rw [ENNReal.toReal_inv]; exact inv_pos.mpr (ENNReal.toReal_pos hρ.ne' htop)
    rcases le_or_gt ⟪w, a⟫_ℝ (r * ‖a‖ ^ 2) with hle | hlt
    · exact hle.trans (le_add_of_nonneg_right (mul_nonneg zero_le_two (norm_nonneg _)))
    · let z : H := (2 * r)⁻¹ • w
      have h2r_pos : 0 < 2 * r := mul_pos zero_lt_two hr_pos
      have hsq_id : ∀ x : H, r * (‖z‖ ^ 2 - ‖x - z‖ ^ 2) = ⟪w, x⟫_ℝ - r * ‖x‖ ^ 2 := fun x ↦ by
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x w]; field_simp [h2r_pos.ne']
        ring
      have hzc : ‖z‖ ≤ ‖c - z‖ := by
        have : ‖z‖ ^ 2 ≤ ‖c - z‖ ^ 2 := by nlinarith [hsq_id c]
        nlinarith [norm_nonneg z, norm_nonneg (c - z)]
      have hza : ‖a - z‖ < ‖z‖ := by
        have : ‖a - z‖ ^ 2 < ‖z‖ ^ 2 := by nlinarith [hsq_id a]
        nlinarith [norm_nonneg z, norm_nonneg (a - z)]
      have htri : ‖z‖ - ‖a - z‖ ≤ ‖a - c‖ := by
        have h1 : ‖c - z‖ ≤ ‖c - a‖ + ‖a - z‖ := norm_sub_le_norm_sub_add_norm_sub c a z
        rw [norm_sub_rev c a] at h1; linarith
      have h2rz : 2 * r * ‖z‖ = ‖w‖ := by
        dsimp only [z]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2r_pos.le),
          mul_inv_cancel_left₀ h2r_pos.ne']
      have hgap : ⟪w, a⟫_ℝ - r * ‖a‖ ^ 2 ≤ 2 * ‖a - c‖ := by
        rw [← hsq_id a]
        calc r * (‖z‖ ^ 2 - ‖a - z‖ ^ 2) = r * (‖z‖ + ‖a - z‖) * (‖z‖ - ‖a - z‖) := by ring
          _ ≤ r * (2 * ‖z‖) * ‖a - c‖ := by gcongr; linarith
          _ = ‖w‖ * ‖a - c‖ := by rw [← h2rz]; ring
          _ ≤ 2 * ‖a - c‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      linarith

end GronwallAndHypomonotone

/-! ### 4. Velocity Bound, Two-Shift Inequality, and Uniqueness -/

section VelocityAndUniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tendsto_left_slope_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {v : E} {t : ℝ} (hγ : HasDerivAt γ v t) :
    Tendsto (fun δ : ℝ ↦ (-δ)⁻¹ • (γ (t - δ) - γ t)) (𝓝[>] 0) (𝓝 v) := by
  have h2 : Tendsto (fun δ : ℝ ↦ t - δ) (𝓝[>] 0) (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine ⟨by simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hid,
      Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ ne_of_lt (sub_lt_self t hδ)⟩
  exact ((hasDerivAt_iff_tendsto_slope.mp hγ).comp h2).congr fun δ ↦ by
    simp [slope, vsub_eq_sub, sub_sub_cancel_left]

/-- **Universal a priori velocity bound for perturbed sweeping processes**: any solution `x` of
`ODE.IsSweepingSolOn C h T₀ T x` for a moving uniformly `ρ`-prox-regular set `C` with variation
`v` satisfies `‖deriv x t - h t‖ ≤ ‖h t‖ + |deriv v t|` almost everywhere on `Icc T₀ T`. -/
theorem IsSweepingSolOn.ae_norm_deriv_sub_le {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞} {T₀ T : ℝ}
    (hC : IsSweepingMovingSet C v ρ T₀ T) {h x : ℝ → H} (hx : IsSweepingSolOn C h T₀ T x) :
    ∀ᵐ t ∂volume.restrict (Icc T₀ T), ‖deriv x t - h t‖ ≤ ‖h t‖ + |deriv v t| := by
  rcases hC.le.eq_or_lt with hEq | hT
  · subst hEq; simp
  have hx_mem : ∀ s ∈ Icc T₀ T, x s ∈ C s := hx.mem hC hT
  have hae_ioo : ∀ᵐ t ∂volume.restrict (Icc T₀ T), t ∈ Ioo T₀ T := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae_ioo, hx.ac.ae_hasDerivAt_deriv hC.le, hC.ac.ae_hasDerivAt_deriv hC.le,
    hx.ae_mem_proximalNormalCone] with t ht hdx hdv hζ
  let ζ : H := h t - deriv x t
  have hineq_delta : ∀ δ ∈ Ioo 0 (t - T₀),
      ⟪ζ, δ⁻¹ • (x (t - δ) - x t)⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖ζ‖ / 2) *
          ((δ⁻¹ * (|v (t - δ) - v t| + ‖x (t - δ) - x t‖)) *
            (|v (t - δ) - v t| + ‖x (t - δ) - x t‖)) +
        ‖ζ‖ * (δ⁻¹ * |v (t - δ) - v t|) := fun δ hδ ↦ by
    have hs_mem : t - δ ∈ Icc T₀ T := ⟨by linarith [hδ.2], by linarith [hδ.1, ht.2]⟩
    obtain ⟨y, hy_mem, hy_norm⟩ :=
      hC.dist_le (Ioo_subset_Icc_self ht) hs_mem (hx_mem (t - δ) hs_mem)
    have hprox := (hC.isUniformlyProxRegular (Ioo_subset_Icc_self ht)).inner_le
      (hx_mem t (Ioo_subset_Icc_self ht)) hζ hy_mem
    have hsplit : ⟪ζ, x (t - δ) - x t⟫_ℝ = ⟪ζ, y - x t⟫_ℝ + ⟪ζ, x (t - δ) - y⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have hcs : ⟪ζ, x (t - δ) - y⟫_ℝ ≤ ‖ζ‖ * |v (t - δ) - v t| :=
      (real_inner_le_norm ζ _).trans (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _))
    have hyx : ‖y - x t‖ ≤ |v (t - δ) - v t| + ‖x (t - δ) - x t‖ := by
      calc ‖y - x t‖ ≤ ‖y - x (t - δ)‖ + ‖x (t - δ) - x t‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖x (t - δ) - y‖ + ‖x (t - δ) - x t‖ := by rw [norm_sub_rev]
        _ ≤ |v (t - δ) - v t| + ‖x (t - δ) - x t‖ := add_le_add hy_norm le_rfl
    have hprox' : ⟪ζ, y - x t⟫_ℝ ≤
        ((ρ⁻¹).toReal * ‖ζ‖ / 2) * (|v (t - δ) - v t| + ‖x (t - δ) - x t‖) ^ 2 := by
      refine hprox.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyx 2) ?_)
      positivity
    have hmul := mul_le_mul_of_nonneg_left (show ⟪ζ, x (t - δ) - x t⟫_ℝ ≤
        ((ρ⁻¹).toReal * ‖ζ‖ / 2) * (|v (t - δ) - v t| + ‖x (t - δ) - x t‖) ^ 2 +
          ‖ζ‖ * |v (t - δ) - v t| by linarith) (inv_nonneg.mpr hδ.1.le)
    rw [← real_inner_smul_right] at hmul; exact hmul.trans_eq (by ring)
  have hlhs_lim : Tendsto (fun δ : ℝ ↦ ⟪ζ, δ⁻¹ • (x (t - δ) - x t)⟫_ℝ) (𝓝[>] 0)
      (𝓝 ⟪ζ, -deriv x t⟫_ℝ) := by
    have hslope : Tendsto (fun δ : ℝ ↦ δ⁻¹ • (x (t - δ) - x t)) (𝓝[>] 0) (𝓝 (-deriv x t)) := by
      simpa only [inv_neg, neg_smul, neg_neg] using (tendsto_left_slope_of_hasDerivAt hdx).neg
    exact ((continuous_const.inner (𝕜 := ℝ) continuous_id).continuousAt.tendsto).comp hslope
  have hv_lim : Tendsto (fun δ : ℝ ↦ δ⁻¹ * |v (t - δ) - v t|) (𝓝[>] 0) (𝓝 |deriv v t|) := by
    refine (tendsto_left_slope_of_hasDerivAt hdv).norm.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_neg, abs_of_pos hδ, Real.norm_eq_abs]
  have hx_lim : Tendsto (fun δ : ℝ ↦ δ⁻¹ * ‖x (t - δ) - x t‖) (𝓝[>] 0) (𝓝 ‖deriv x t‖) := by
    refine (tendsto_left_slope_of_hasDerivAt hdx).norm.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_neg, abs_of_pos hδ]
  have hsum_zero :
      Tendsto (fun δ : ℝ ↦ |v (t - δ) - v t| + ‖x (t - δ) - x t‖) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hsub_t : Tendsto (fun δ : ℝ ↦ t - δ) (𝓝[>] 0) (𝓝 t) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hid
    have h1 : Tendsto (fun δ : ℝ ↦ |v (t - δ) - v t|) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, abs_zero] using
        ((hdv.continuousAt.tendsto.comp hsub_t).sub_const (v t)).abs
    have h2 : Tendsto (fun δ : ℝ ↦ ‖x (t - δ) - x t‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, norm_zero] using
        ((hdx.continuousAt.tendsto.comp hsub_t).sub_const (x t)).norm
    simpa only [add_zero] using h1.add h2
  have hrhs_lim : Tendsto (fun δ : ℝ ↦ ((ρ⁻¹).toReal * ‖ζ‖ / 2) *
        ((δ⁻¹ * (|v (t - δ) - v t| + ‖x (t - δ) - x t‖)) *
          (|v (t - δ) - v t| + ‖x (t - δ) - x t‖)) + ‖ζ‖ * (δ⁻¹ * |v (t - δ) - v t|))
      (𝓝[>] 0) (𝓝 (‖ζ‖ * |deriv v t|)) := by
    have hqs : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (|v (t - δ) - v t| + ‖x (t - δ) - x t‖)) (𝓝[>] 0)
        (𝓝 (|deriv v t| + ‖deriv x t‖)) := (hv_lim.add hx_lim).congr fun δ ↦ by ring
    have hq0 : Tendsto (fun δ : ℝ ↦ ((ρ⁻¹).toReal * ‖ζ‖ / 2) *
        ((δ⁻¹ * (|v (t - δ) - v t| + ‖x (t - δ) - x t‖)) *
          (|v (t - δ) - v t| + ‖x (t - δ) - x t‖))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (hqs.mul hsum_zero).const_mul ((ρ⁻¹).toReal * ‖ζ‖ / 2)
    simpa only [zero_add] using hq0.add (hv_lim.const_mul ‖ζ‖)
  have hinner_le := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr ht.1)) hineq_delta)
  rw [show -deriv x t = ζ - h t by dsimp [ζ]; abel, inner_sub_right,
    real_inner_self_eq_norm_sq] at hinner_le
  have hsq : ‖ζ‖ ^ 2 ≤ ‖ζ‖ * (‖h t‖ + |deriv v t|) := by
    have hcs := real_inner_le_norm ζ (h t); linarith
  have hzeta_le : ‖ζ‖ ≤ ‖h t‖ + |deriv v t| := by
    rcases eq_or_lt_of_le (norm_nonneg ζ) with h0 | hpos
    · rw [← h0]; positivity
    · rw [sq] at hsq; exact le_of_mul_le_mul_left hsq hpos
  simpa only [ζ, norm_sub_rev] using hzeta_le

/-- Universal a priori velocity bound for a translated moving uniformly prox-regular set:
`‖deriv x t - h t‖ ≤ ‖h t‖ + |deriv v t| + ‖deriv z t‖` almost everywhere on `Icc T₀ T`. -/
theorem IsSweepingSolOn.ae_norm_deriv_sub_le_of_translate {C : ℝ → Set H} {v : ℝ → ℝ}
    {ρ : ℝ≥0∞} {T₀ T : ℝ} (hC : IsSweepingMovingSet C v ρ T₀ T) {z h x : ℝ → H}
    (hz : IsAbsolutelyContinuousOn z T₀ T)
    (hx : IsSweepingSolOn (fun t ↦ (· + z t) '' C t) h T₀ T x) :
    ∀ᵐ t ∂volume.restrict (Icc T₀ T), ‖deriv x t - h t‖ ≤ ‖h t‖ + |deriv v t| + ‖deriv z t‖ := by
  filter_upwards [hx.ae_norm_deriv_sub_le (hC.translate hz),
    IsSweepingMovingSet.ae_deriv_translate hC.le hC.ac hz] with t hbt hdt
  rw [hdt, abs_of_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _))] at hbt; linarith

/-- **Two-trajectory energy inequality across translated sets**: for solutions `x₁, x₂` on
shifted moving uniformly `ρ`-prox-regular sets `C(t) + z₁(t)` and `C(t) + z₂(t)` with normal
velocities bounded a.e. by `ν`, the half squared distance satisfies
`deriv (fun s ↦ (1 / 2) * ‖x₁ s - x₂ s‖ ^ 2) t ≤ (ρ⁻¹).toReal * ν t * ‖x₁ t - x₂ t‖ ^ 2 +`
`2 * ν t * ‖z₁ t - z₂ t‖ + ⟪x₁ t - x₂ t, h₁ t - h₂ t⟫_ℝ` almost everywhere on `Icc T₀ T`. -/
theorem IsSweepingSolOn.ae_deriv_half_norm_sq_sub_le_of_translate {C : ℝ → Set H} {v : ℝ → ℝ}
    {ρ : ℝ≥0∞} {T₀ T : ℝ} (hC : IsSweepingMovingSet C v ρ T₀ T)
    {z₁ z₂ h₁ h₂ x₁ x₂ : ℝ → H} {ν : ℝ → ℝ}
    (hx₁ : IsSweepingSolOn (fun t ↦ (· + z₁ t) '' C t) h₁ T₀ T x₁)
    (hx₂ : IsSweepingSolOn (fun t ↦ (· + z₂ t) '' C t) h₂ T₀ T x₂)
    (hν₁ : ∀ᵐ t ∂volume.restrict (Icc T₀ T), ‖deriv x₁ t - h₁ t‖ ≤ ν t)
    (hν₂ : ∀ᵐ t ∂volume.restrict (Icc T₀ T), ‖deriv x₂ t - h₂ t‖ ≤ ν t) :
    ∀ᵐ t ∂volume.restrict (Icc T₀ T),
      deriv (fun s ↦ (1 / 2 : ℝ) * ‖x₁ s - x₂ s‖ ^ 2) t ≤
        (ρ⁻¹).toReal * ν t * ‖x₁ t - x₂ t‖ ^ 2 + 2 * ν t * ‖z₁ t - z₂ t‖ +
          ⟪x₁ t - x₂ t, h₁ t - h₂ t⟫_ℝ := by
  have hdiff_ac := isAbsolutelyContinuousOn_sub hx₁.ac hx₂.ac
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_deriv_half_norm_sq hC.le hdiff_ac,
    hx₁.ac.ae_hasDerivAt_deriv hC.le, hx₂.ac.ae_hasDerivAt_deriv hC.le,
    hx₁.ae_mem_proximalNormalCone, hx₂.ae_mem_proximalNormalCone, hν₁, hν₂]
    with t ht hd_sq hdx₁ hdx₂ hmem₁ hmem₂ hbd₁ hbd₂
  have hsub_d : deriv (fun s ↦ x₁ s - x₂ s) t = deriv x₁ t - deriv x₂ t := (hdx₁.sub hdx₂).deriv
  rw [hd_sq, hsub_d]
  let ζ₁ : H := h₁ t - deriv x₁ t; let ζ₂ : H := h₂ t - deriv x₂ t
  have hζ₁ : ζ₁ ∈ PaperLib.Optimization.proximalNormalCone (C t) (x₁ t - z₁ t) := by
    rwa [show x₁ t = (x₁ t - z₁ t) + z₁ t by abel,
      PaperLib.Optimization.proximalNormalCone_translate] at hmem₁
  have hζ₂ : ζ₂ ∈ PaperLib.Optimization.proximalNormalCone (C t) (x₂ t - z₂ t) := by
    rwa [show x₂ t = (x₂ t - z₂ t) + z₂ t by abel,
      PaperLib.Optimization.proximalNormalCone_translate] at hmem₂
  have hnorm₁ : ‖ζ₁‖ ≤ ν t := by simpa only [ζ₁, norm_sub_rev] using hbd₁
  have hnorm₂ : ‖ζ₂‖ ≤ ν t := by simpa only [ζ₂, norm_sub_rev] using hbd₂
  rcases le_or_gt (ν t) 0 with hν0 | hν_pos
  · have hζ₁0 : ζ₁ = 0 := norm_le_zero_iff.mp (hnorm₁.trans hν0)
    have hζ₂0 : ζ₂ = 0 := norm_le_zero_iff.mp (hnorm₂.trans hν0)
    have hνeq : ν t = 0 := le_antisymm hν0 ((norm_nonneg ζ₁).trans hnorm₁)
    rw [show deriv x₁ t - deriv x₂ t = h₁ t - h₂ t by
      rw [(sub_eq_zero.mp hζ₁0).symm, (sub_eq_zero.mp hζ₂0).symm], hνeq]; simp
  · let u₁ : H := (ν t)⁻¹ • ζ₁; let u₂ : H := (ν t)⁻¹ • ζ₂
    have hu₁_ball : u₁ ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hν_pos.le), inv_mul_le_one₀ hν_pos]; exact hnorm₁
    have hu₂_ball : u₂ ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hν_pos.le), inv_mul_le_one₀ hν_pos]; exact hnorm₂
    have hhypo := (hC.isUniformlyProxRegular ht).hypomonotone
      (x₁ t - z₁ t) (PaperLib.Optimization.mem_proximalNormalCone_iff.mp hζ₁).1 u₁
      ⟨PaperLib.Optimization.smul_mem_proximalNormalCone (inv_nonneg.mpr hν_pos.le) hζ₁, hu₁_ball⟩
      (x₂ t - z₂ t) (PaperLib.Optimization.mem_proximalNormalCone_iff.mp hζ₂).1 u₂
      ⟨PaperLib.Optimization.smul_mem_proximalNormalCone (inv_nonneg.mpr hν_pos.le) hζ₂, hu₂_ball⟩
    let w : H := u₂ - u₁
    let c : H := (x₁ t - z₁ t) - (x₂ t - z₂ t)
    let a : H := x₁ t - x₂ t
    have hw : ‖w‖ ≤ 2 := by
      have h1 : ‖u₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₁_ball
      have h2 : ‖u₂‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₂_ball
      calc ‖u₂ - u₁‖ ≤ ‖u₂‖ + ‖u₁‖ := norm_sub_le u₂ u₁
        _ ≤ 1 + 1 := add_le_add h2 h1
        _ = 2 := by norm_num
    have hc : ⟪w, c⟫_ℝ ≤ (ρ⁻¹).toReal * ‖c‖ ^ 2 := by
      rw [show u₁ - u₂ = -w by dsimp [w]; abel, inner_neg_left] at hhypo; linarith
    have hball := inner_le_of_hypomonotone_sub hC.pos (a := a) hw hc
    rw [show a - c = z₁ t - z₂ t by dsimp [a, c]; abel] at hball
    have hmul := mul_le_mul_of_nonneg_left hball hν_pos.le
    have hscale : ν t * ⟪w, a⟫_ℝ = ⟪a, deriv x₁ t - deriv x₂ t⟫_ℝ - ⟪a, h₁ t - h₂ t⟫_ℝ := by
      have hw_eq : ν t • w = ζ₂ - ζ₁ := by
        dsimp [w, u₁, u₂]; rw [smul_sub, smul_inv_smul₀ hν_pos.ne', smul_inv_smul₀ hν_pos.ne']
      rw [← real_inner_smul_left, hw_eq, real_inner_comm,
        show ζ₂ - ζ₁ = (deriv x₁ t - deriv x₂ t) - (h₁ t - h₂ t) by dsimp [ζ₁, ζ₂]; abel,
        inner_sub_right]
    rw [hscale] at hmul
    have hrhs_eq : ν t * ((ρ⁻¹).toReal * ‖a‖ ^ 2 + 2 * ‖z₁ t - z₂ t‖) =
        (ρ⁻¹).toReal * ν t * ‖x₁ t - x₂ t‖ ^ 2 + 2 * ν t * ‖z₁ t - z₂ t‖ := by dsimp [a]; ring
    rw [hrhs_eq] at hmul; linarith

/-- **Uniqueness of perturbed sweeping process solutions**: if `C` is a moving uniformly
`ρ`-prox-regular set on `[T₀, T]`, `h` is interval integrable on `T₀..T`, and `x₁, x₂` are
solutions of `ODE.IsSweepingSolOn C h T₀ T` with `x₁ T₀ = x₂ T₀`, then `EqOn x₁ x₂ (Icc T₀ T)`. -/
theorem IsSweepingSolOn.eqOn_of_eq {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞} {T₀ T : ℝ}
    (hC : IsSweepingMovingSet C v ρ T₀ T) {h : ℝ → H} (hh : IntervalIntegrable h volume T₀ T)
    {x₁ x₂ : ℝ → H} (hx₁ : IsSweepingSolOn C h T₀ T x₁) (hx₂ : IsSweepingSolOn C h T₀ T x₂)
    (h0 : x₁ T₀ = x₂ T₀) : EqOn x₁ x₂ (Icc T₀ T) := by
  let ν : ℝ → ℝ := fun t ↦ ‖h t‖ + |deriv v t|
  have hzero_img : (fun t ↦ (· + (0 : H)) '' C t) = C := by ext t y; simp
  have hx₁' : IsSweepingSolOn (fun t ↦ (· + (0 : H)) '' C t) h T₀ T x₁ := by
    simpa only [hzero_img] using hx₁
  have hx₂' : IsSweepingSolOn (fun t ↦ (· + (0 : H)) '' C t) h T₀ T x₂ := by
    simpa only [hzero_img] using hx₂
  have hd_le := hx₁'.ae_deriv_half_norm_sq_sub_le_of_translate hC hx₂'
    (hx₁.ae_norm_deriv_sub_le hC) (hx₂.ae_norm_deriv_sub_le hC)
  let ϑ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖x₁ s - x₂ s‖ ^ 2
  let γ : ℝ → ℝ := fun t ↦ 2 * (ρ⁻¹).toReal * ν t
  have hϑ_ac :=
    isAbsolutelyContinuousOn_half_norm_sq hC.le (isAbsolutelyContinuousOn_sub hx₁.ac hx₂.ac)
  have hϑ_deriv : ∀ᵐ t ∂volume.restrict (Icc T₀ T), deriv ϑ t ≤ (0 : ℝ) + γ t * ϑ t := by
    filter_upwards [hd_le] with t ht
    simp only [sub_self, norm_zero, mul_zero, inner_zero_right, add_zero] at ht
    refine ht.trans_eq ?_; dsimp [γ, ϑ]; ring
  have hγ_int : IntegrableOn γ (Icc T₀ T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hC.le).mp
      ((hh.norm.add (isAbsolutelyContinuousOn_deriv_of_complete hC.le hC.ac).1.norm).const_mul
        (2 * (ρ⁻¹).toReal))
  have hgron := gronwall_ac_le hC.le hϑ_ac integrableOn_zero hγ_int hϑ_deriv
  intro t ht
  have hle0 := hgron t ht
  rw [h0, sub_self, norm_zero] at hle0
  norm_num at hle0
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₁ t - x₂ t)]))

end VelocityAndUniqueness

/-! ### 5. Normal-Cone Projection, Moreau Decomposition, and Slow/Projected Equivalence -/

section NormalConeProj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Metric projection of `u : H` onto `Optimization.normalCone C₀ x`, defined via
`GameTheory.hilbertProjection` when `Optimization.normalCone C₀ x` is nonempty, complete, and
convex (defaulting to `0` otherwise). -/
noncomputable def normalConeProj (C₀ : Set H) (x u : H) : H := by
  classical
  exact if h : (Optimization.normalCone C₀ x).Nonempty ∧
      IsComplete (Optimization.normalCone C₀ x) ∧ Convex ℝ (Optimization.normalCone C₀ x) then
    GameTheory.hilbertProjection (Optimization.normalCone C₀ x) h.1 h.2.1 h.2.2 u else 0

/-- Definitional unfolding of `ODE.normalConeProj`. -/
theorem normalConeProj_def (C₀ : Set H) (x u : H) :
    normalConeProj C₀ x u = (by
      classical
      exact if h : (Optimization.normalCone C₀ x).Nonempty ∧
          IsComplete (Optimization.normalCone C₀ x) ∧ Convex ℝ (Optimization.normalCone C₀ x) then
        GameTheory.hilbertProjection (Optimization.normalCone C₀ x) h.1 h.2.1 h.2.2 u else 0) :=
  rfl

/-- Outside `C₀`, `ODE.normalConeProj C₀ x u = 0`. -/
theorem normalConeProj_of_notMem {C₀ : Set H} {x : H} (hx : x ∉ C₀) (u : H) :
    normalConeProj C₀ x u = 0 := by
  classical
  have hnot : ¬ ((Optimization.normalCone C₀ x).Nonempty ∧
      IsComplete (Optimization.normalCone C₀ x) ∧ Convex ℝ (Optimization.normalCone C₀ x)) :=
    fun h ↦ by rw [Optimization.normalCone_of_notMem hx] at h; exact h.1.ne_empty rfl
  rw [normalConeProj_def, dite_eq_right hnot]

section CompleteNormalConeProj

variable [CompleteSpace H]

/-- Identification of `ODE.normalConeProj` with `GameTheory.hilbertProjection` onto
`Optimization.normalCone C₀ x` when `x ∈ C₀`. -/
theorem normalConeProj_eq_hilbertProjection {C₀ : Set H} {x : H} (hx : x ∈ C₀) (u : H) :
    normalConeProj C₀ x u = GameTheory.hilbertProjection (Optimization.normalCone C₀ x)
      ⟨0, Optimization.zero_mem_normalCone hx⟩ (Optimization.isClosed_normalCone C₀ x).isComplete
      (Optimization.convex_normalCone C₀ x) u := by
  classical
  rw [normalConeProj_def, dite_eq_left ⟨⟨0, Optimization.zero_mem_normalCone hx⟩,
    (Optimization.isClosed_normalCone C₀ x).isComplete, Optimization.convex_normalCone C₀ x⟩]

/-- For `x ∈ C₀`, `ODE.normalConeProj C₀ x u` lies in `Optimization.normalCone C₀ x`. -/
theorem normalConeProj_mem {C₀ : Set H} {x : H} (hx : x ∈ C₀) (u : H) :
    normalConeProj C₀ x u ∈ Optimization.normalCone C₀ x := by
  rw [normalConeProj_eq_hilbertProjection hx]; exact GameTheory.hilbertProjection_mem _ _ _ _ u

/-- Variational equivalence characterizing `ODE.normalConeProj` for `x ∈ C₀`. -/
theorem eq_normalConeProj_iff {C₀ : Set H} {x u p : H} (hx : x ∈ C₀) :
    p = normalConeProj C₀ x u ↔ p ∈ Optimization.normalCone C₀ x ∧
      ∀ y ∈ Optimization.normalCone C₀ x, ⟪u - p, y - p⟫_ℝ ≤ 0 := by
  rw [normalConeProj_eq_hilbertProjection hx]
  exact GameTheory.eq_hilbertProjection_iff ⟨0, Optimization.zero_mem_normalCone hx⟩
    (Optimization.isClosed_normalCone C₀ x).isComplete (Optimization.convex_normalCone C₀ x)

/-- Identification of `ODE.normalConeProj` with `Metric.nearestPointProj` onto
`Optimization.normalCone C₀ x` when `x ∈ C₀`. -/
theorem normalConeProj_eq_nearestPointProj {C₀ : Set H} {x : H} (hx : x ∈ C₀) (u : H) :
    normalConeProj C₀ x u = Metric.nearestPointProj (Optimization.normalCone C₀ x) u := by
  have hunp : u ∈ Metric.unpSet (Optimization.normalCone C₀ x) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨0, Optimization.zero_mem_normalCone hx⟩
      (Optimization.isClosed_normalCone C₀ x) (Optimization.convex_normalCone C₀ x)]; trivial
  refine Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_
  rw [Metric.mem_metricProjSet_iff_inner_le_zero (Optimization.convex_normalCone C₀ x)]
  exact (eq_normalConeProj_iff hx).mp rfl

/-- Projecting `0` onto `Optimization.normalCone C₀ x` gives `0` when `x ∈ C₀`. -/
@[simp]
theorem normalConeProj_zero {C₀ : Set H} {x : H} (hx : x ∈ C₀) : normalConeProj C₀ x 0 = 0 := by
  rw [normalConeProj_eq_hilbertProjection hx]
  exact GameTheory.hilbertProjection_eq_self _ _ _ (Optimization.zero_mem_normalCone hx)

/-- **Moreau polar-cone decomposition**: for convex `C₀`, `x ∈ C₀`, and `u : H` in a real Hilbert
space, `u = ODE.normalConeProj C₀ x u + PaperLib.Optimization.vectorFieldProj C₀ x u` and
`⟪ODE.normalConeProj C₀ x u, PaperLib.Optimization.vectorFieldProj C₀ x u⟫_ℝ = 0`. -/
theorem moreau_decomp_normalConeProj_vectorFieldProj {C₀ : Set H} (hconv : Convex ℝ C₀)
    {x : H} (hx : x ∈ C₀) (u : H) :
    u = normalConeProj C₀ x u + PaperLib.Optimization.vectorFieldProj C₀ x u ∧
      ⟪normalConeProj C₀ x u, PaperLib.Optimization.vectorFieldProj C₀ x u⟫_ℝ = 0 := by
  let T : ProperCone ℝ H := Optimization.bouligandTangentConeProperCone hconv hx
  have hT_carrier : (T : Set H) = tangentConeAt ℝ≥0 C₀ x :=
    Optimization.bouligandTangentConeProperCone_def hconv hx
  have hT_polar : (T.polar : Set H) = Optimization.normalCone C₀ x := by
    rw [← Optimization.polarCone_eq_properCone_polar T, hT_carrier]
    exact Optimization.polarCone_bouligandTangentCone_eq_normalCone hconv hx
  have hproj_T : T.proj u = PaperLib.Optimization.vectorFieldProj C₀ x u := by
    rw [PaperLib.Optimization.vectorFieldProj_eq_hilbertProjection hconv hx u]
    refine (GameTheory.eq_hilbertProjection_iff _ _ _).mpr
      ⟨by rw [← hT_carrier]; exact T.proj_mem u, fun y hy ↦ ?_⟩
    rw [← hT_carrier] at hy; exact T.inner_sub_proj_le_zero hy
  have hproj_polar : T.polar.proj u = normalConeProj C₀ x u := by
    rw [eq_normalConeProj_iff hx]
    refine ⟨by rw [← hT_polar]; exact T.polar.proj_mem u, fun y hy ↦ ?_⟩
    rw [← hT_polar] at hy; exact T.polar.inner_sub_proj_le_zero hy
  exact ⟨by rw [← hproj_T, ← hproj_polar, add_comm]; exact (T.add_polar_proj_eq_self u).symm,
    by rw [← hproj_T, ← hproj_polar, real_inner_comm]; exact T.inner_proj_polar_proj u⟩

/-- Equivalence between fixed-convex sweeping process solutions and projected dynamical systems on
a nondegenerate interval `[T₀, T]` (`T₀ < T`). -/
theorem isSweepingSolOn_const_iff_vectorFieldProj {C₀ : Set H} (hclosed : IsClosed C₀)
    (hconv : Convex ℝ C₀) (h : ℝ → H) {T₀ T : ℝ} (hT : T₀ < T) {x : ℝ → H} :
    IsSweepingSolOn (fun _ ↦ C₀) h T₀ T x ↔
      IsAbsolutelyContinuousOn x T₀ T ∧ (∀ t ∈ Icc T₀ T, x t ∈ C₀) ∧
        ∀ᵐ t ∂volume.restrict (Icc T₀ T),
          deriv x t = PaperLib.Optimization.vectorFieldProj C₀ (x t) (h t) := by
  constructor
  · intro hx
    have hne : C₀.Nonempty := by
      by_contra hnot; rw [Set.not_nonempty_iff_eq_empty] at hnot
      have hfalse : ∀ᵐ _t ∂volume.restrict (Icc T₀ T), False := by
        filter_upwards [hx.ae_mem_proximalNormalCone] with _t ht
        have hm := (PaperLib.Optimization.mem_proximalNormalCone_iff.mp ht).1; rwa [hnot] at hm
      have hzero : volume.restrict (Icc T₀ T) Set.univ = 0 := by simpa using ae_iff.mp hfalse
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
        ENNReal.ofReal_eq_zero] at hzero; linarith
    have hx_mem := hx.mem (IsSweepingMovingSet.const_convex hne hclosed hconv one_pos hT.le) hT
    refine ⟨hx.ac, hx_mem, ?_⟩
    have hae_ioo : ∀ᵐ t ∂volume.restrict (Icc T₀ T), t ∈ Ioo T₀ T := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_ioo, hx.ac.ae_hasDerivAt_deriv hT.le, hx.ae_mem_proximalNormalCone]
      with t ht hdx hζ
    rw [PaperLib.Optimization.proximalNormalCone_eq_normalCone_of_convex hconv,
      Optimization.mem_normalCone_iff] at hζ
    have hxt : x t ∈ C₀ := hx_mem t (Ioo_subset_Icc_self ht)
    have horth : ⟪h t - deriv x t, deriv x t⟫_ℝ = 0 := by
      let γ : ℝ → H := fun s ↦ x (min (T₀ + s) T)
      have hdx_sub : HasDerivAt x (deriv x t) (T₀ + (t - T₀)) := by
        simpa only [add_sub_cancel] using hdx
      have hshift : HasDerivAt (fun s : ℝ ↦ T₀ + s) 1 (t - T₀) := by
        simpa using (hasDerivAt_id (t - T₀)).const_add T₀
      have hadd : HasDerivAt (fun s : ℝ ↦ x (T₀ + s)) (deriv x t) (t - T₀) := by
        simpa only [Function.comp_def, one_smul] using hdx_sub.scomp (t - T₀) hshift
      have hγ_deriv : HasDerivAt γ (deriv x t) (t - T₀) := hadd.congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds (sub_lt_sub_right ht.2 T₀)] with s hs
        dsimp only [γ]; rw [min_eq_left (by linarith [Set.mem_Iio.mp hs])])
      have hγ_at : x (min (T₀ + (t - T₀)) T) = x t := by rw [add_sub_cancel, min_eq_left ht.2.le]
      exact inner_eq_zero_of_mem_normalCone_of_hasDerivAt (sub_pos.mpr ht.1)
        (fun s hs ↦ hx_mem _ ⟨le_min (by linarith [Set.mem_Ici.mp hs]) hT.le, min_le_right _ _⟩)
        hγ_deriv (fun y hy ↦ by simpa only [hγ_at] using hζ.2 y hy)
    have htan : deriv x t ∈ tangentConeAt ℝ≥0 C₀ (x t) := by
      have hdx0 : HasDerivAt x (deriv x t) (t + 0) := by simpa only [add_zero] using hdx
      have hshift : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add t
      exact hasDerivWithinAt_mem_tangentConeAt (by simp)
        (by simpa only [Function.comp_def, one_smul] using (hdx0.scomp 0 hshift).hasDerivWithinAt)
        (Filter.eventually_of_mem (Ico_mem_nhdsGE (sub_pos.mpr ht.2)) fun s hs ↦
          hx_mem (t + s) ⟨by linarith [ht.1, hs.1], by linarith [hs.2]⟩)
    exact PaperLib.Optimization.vectorFieldProj_eq_of_mem_tangentConeAt_of_normal
      hconv hxt htan hζ.2 horth
  · rintro ⟨hx_ac, hx_mem, hx_ae⟩
    refine ⟨hx_ac, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hx_ae] with t ht hdt
    have hdecomp := (moreau_decomp_normalConeProj_vectorFieldProj hconv (hx_mem t ht) (h t)).1
    have hdiff : h t - deriv x t = normalConeProj C₀ (x t) (h t) := by
      rw [hdt]; exact (eq_sub_of_add_eq hdecomp.symm).symm
    rw [hdiff, PaperLib.Optimization.proximalNormalCone_eq_normalCone_of_convex hconv]
    exact normalConeProj_mem (hx_mem t ht) (h t)

/-- Equivalence between fixed-convex sweeping process solutions and slow solutions on `[T₀, T]`
(`T₀ < T`). -/
theorem isSweepingSolOn_const_iff_slow {C₀ : Set H} (hclosed : IsClosed C₀)
    (hconv : Convex ℝ C₀) (h : ℝ → H) {T₀ T : ℝ} (hT : T₀ < T) {x : ℝ → H} :
    IsSweepingSolOn (fun _ ↦ C₀) h T₀ T x ↔
      IsAbsolutelyContinuousOn x T₀ T ∧ (∀ t ∈ Icc T₀ T, x t ∈ C₀) ∧
        ∀ᵐ t ∂volume.restrict (Icc T₀ T), deriv x t = -normalConeProj C₀ (x t) (h t) + h t := by
  rw [isSweepingSolOn_const_iff_vectorFieldProj hclosed hconv h hT]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨hm, hae⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, hae⟩ ↦ ⟨hm, ?_⟩⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with t ht hdt
    have hd := (moreau_decomp_normalConeProj_vectorFieldProj hconv (hm t ht) (h t)).1
    calc deriv x t = PaperLib.Optimization.vectorFieldProj C₀ (x t) (h t) := hdt
      _ = -normalConeProj C₀ (x t) (h t) +
          (normalConeProj C₀ (x t) (h t) +
            PaperLib.Optimization.vectorFieldProj C₀ (x t) (h t)) := by abel
      _ = -normalConeProj C₀ (x t) (h t) + h t := by rw [← hd]
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with t ht hdt
    have hd := (moreau_decomp_normalConeProj_vectorFieldProj hconv (hm t ht) (h t)).1
    calc deriv x t = -normalConeProj C₀ (x t) (h t) + h t := hdt
      _ = -normalConeProj C₀ (x t) (h t) +
          (normalConeProj C₀ (x t) (h t) +
            PaperLib.Optimization.vectorFieldProj C₀ (x t) (h t)) := by
            rw [← hd]
      _ = PaperLib.Optimization.vectorFieldProj C₀ (x t) (h t) := by abel

/-- Three-way equivalence (`List.TFAE`) relating fixed-convex sweeping process solutions, slow
solutions, and projected dynamical systems on `[T₀, T]` (`T₀ < T`). -/
theorem isSweepingSolOn_const_tfae {C₀ : Set H} (hclosed : IsClosed C₀)
    (hconv : Convex ℝ C₀) (h : ℝ → H) {T₀ T : ℝ} (hT : T₀ < T) {x : ℝ → H} :
    List.TFAE
      [ IsSweepingSolOn (fun _ ↦ C₀) h T₀ T x,
        IsAbsolutelyContinuousOn x T₀ T ∧ (∀ t ∈ Icc T₀ T, x t ∈ C₀) ∧
          ∀ᵐ t ∂volume.restrict (Icc T₀ T), deriv x t = -normalConeProj C₀ (x t) (h t) + h t,
        IsAbsolutelyContinuousOn x T₀ T ∧ (∀ t ∈ Icc T₀ T, x t ∈ C₀) ∧
          ∀ᵐ t ∂volume.restrict (Icc T₀ T),
            deriv x t = PaperLib.Optimization.vectorFieldProj C₀ (x t) (h t) ] := by
  tfae_have 1 ↔ 2 := isSweepingSolOn_const_iff_slow hclosed hconv h hT
  tfae_have 1 ↔ 3 := isSweepingSolOn_const_iff_vectorFieldProj hclosed hconv h hT
  tfae_finish
end CompleteNormalConeProj
end NormalConeProj

/-! ### 6. Nonconvex, Fixed-Convex, and Sharpness Witnesses -/

section Witnesses

/-- Active nonconvex moving-set witness on `EuclideanSpace ℝ (Fin 2)`: translating
`(Metric.ball 0 r)ᶜ` (`r > 0`) by `z t = WithLp.toLp 2 ![t, 0]` defines a moving uniformly
`ENNReal.ofReal r`-prox-regular set on `[0, 1]`. -/
theorem sweepingMovingSet_compl_ball_translate_witness {r : ℝ} (hr : 0 < r) :
    let C₀ : Set (EuclideanSpace ℝ (Fin 2)) := (Metric.ball 0 r)ᶜ
    let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
    IsSweepingMovingSet (fun t ↦ (· + z t) '' C₀)
      (fun t ↦ ∫ s in (0 : ℝ)..t, |deriv (fun _ : ℝ ↦ (0 : ℝ)) s| + ‖deriv z s‖)
      (ENNReal.ofReal r) 0 1 := by
  intro C₀ z
  have hne : C₀.Nonempty := ⟨WithLp.toLp 2 ![r, 0], by
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
    have hsq : ‖WithLp.toLp 2 ![r, (0 : ℝ)]‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![r, (0 : ℝ)])]⟩
  have hC₀ : IsSweepingMovingSet (fun _ ↦ C₀) (fun _ ↦ 0) (ENNReal.ofReal r) 0 1 :=
    ⟨zero_le_one, ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp⟩,
      ENNReal.ofReal_pos.mpr hr,
      fun _ _ ↦ ⟨hne, PaperLib.Optimization.isUniformlyProxRegular_compl_ball_eucl2 hr⟩,
      fun _ _ _ _ x hx ↦ ⟨x, hx, by simp⟩⟩
  have hz_ac : IsAbsolutelyContinuousOn z 0 1 := by
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    refine ⟨fun _ ↦ e₁, intervalIntegrable_const, fun t _ ↦ ?_⟩
    rw [intervalIntegral.integral_const, sub_zero]; ext i; fin_cases i <;> simp [z, e₁]
  exact hC₀.translate hz_ac

/-- Active fixed-convex slow/projected sweeping witness on `ℝ`: for `C₀ = Set.Ici (0 : ℝ)` and
`h _ = -1`, the zero curve `x _ = 0` is simultaneously a sweeping, slow, and projected solution on
`[0, 1]`. -/
theorem sweepingSolOn_nonneg_real_slow_witness :
    IsSweepingSolOn (fun _ ↦ Ici (0 : ℝ)) (fun _ ↦ -1) 0 1 (fun _ ↦ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (0 : ℝ) ∈ Ici 0) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        deriv (fun _ : ℝ ↦ (0 : ℝ)) t = -normalConeProj (Ici (0 : ℝ)) 0 (-1) + (-1)) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        deriv (fun _ : ℝ ↦ (0 : ℝ)) t =
          PaperLib.Optimization.vectorFieldProj (Ici (0 : ℝ)) 0 (-1)) := by
  have hsol : IsSweepingSolOn (fun _ ↦ Ici (0 : ℝ)) (fun _ ↦ -1) 0 1 (fun _ ↦ 0) := by
    refine ⟨⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp⟩,
      Eventually.of_forall fun t ↦ ?_⟩
    rw [deriv_const, sub_zero, PaperLib.Optimization.mem_proximalNormalCone_iff]
    refine ⟨le_rfl, 0, le_rfl, fun y hy ↦ ?_⟩
    simp only [sub_zero, RCLike.inner_apply, conj_trivial, zero_mul]; linarith [Set.mem_Ici.mp hy]
  have h1 := (isSweepingSolOn_const_iff_slow isClosed_Ici (convex_Ici 0) (fun _ ↦ -1)
    zero_lt_one).mp hsol
  have h2 := (isSweepingSolOn_const_iff_vectorFieldProj isClosed_Ici (convex_Ici 0) (fun _ ↦ -1)
    zero_lt_one).mp hsol
  exact ⟨hsol, h1.2.1, h1.2.2, h2.2.2⟩

/-- Sharpness of `T₀ < T` in `ODE.IsSweepingSolOn.mem`: on `[0, 0]`, `x _ = 1` satisfies
`IsSweepingSolOn (fun _ ↦ {0}) 0 0 0 x` yet `x 0 ∉ {0}`. -/
theorem sweepingSolOn_mem_degenerate_interval_counterexample :
    IsSweepingMovingSet (fun _ : ℝ ↦ ({0} : Set ℝ)) (fun _ ↦ 0) 1 0 0 ∧
      IsSweepingSolOn (fun _ : ℝ ↦ ({0} : Set ℝ)) (fun _ ↦ 0) 0 0 (fun _ ↦ 1) ∧
      (1 : ℝ) ∉ ({0} : Set ℝ) := by
  have hC := IsSweepingMovingSet.const_convex (C₀ := ({0} : Set ℝ)) ⟨0, rfl⟩ isClosed_singleton
    (convex_singleton 0) one_pos (T₀ := (0 : ℝ)) (T := (0 : ℝ)) le_rfl
  exact ⟨hC, ⟨⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp⟩, by simp⟩, by norm_num⟩

private lemma neg_smul_mem_proximalNormalCone_compl_ball {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = 1) {c : ℝ} (hc : 0 ≤ c) :
    (-c) • x ∈ PaperLib.Optimization.proximalNormalCone
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ x := by
  refine ⟨by rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, hx]; norm_num, c / 2,
    by positivity, fun y hy ↦ ?_⟩
  have hy1 : 1 ≤ ‖y‖ := by simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
  have hy_sq : 1 ≤ ‖y‖ ^ 2 := by nlinarith
  have hsq : 2 * (1 - ⟪x, y⟫_ℝ) ≤ ‖y - x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm y x, hx]; linarith
  rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hx, one_pow]
  nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c / 2)]

/-- Sharpness of `IntervalIntegrable h` in `ODE.IsSweepingSolOn.eqOn_of_eq`: on the uniformly
`1`-prox-regular exterior `(Metric.ball 0 1)ᶜ ⊆ EuclideanSpace ℝ (Fin 2)`, the non-integrable
perturbation `h t = !₂[-(Real.sin t)⁻¹, 0]` on `(0, 1]` admits distinct sweeping solutions
`x₁ t = !₂[1, 0]` and `x₂ t = !₂[Real.cos t, Real.sin t]` sharing `x₁ 0 = x₂ 0`. -/
theorem sweepingSolOn_nonunique_nonintegrable_counterexample :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := (Metric.ball 0 1)ᶜ
    let h : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ if t = 0 then 0 else WithLp.toLp 2 ![-(Real.sin t)⁻¹, 0]
    let x₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let x₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
    PaperLib.Optimization.IsUniformlyProxRegular S 1 ∧ IsSweepingSolOn (fun _ ↦ S) h 0 1 x₁ ∧
      IsSweepingSolOn (fun _ ↦ S) h 0 1 x₂ ∧ x₁ 0 = x₂ 0 ∧ x₁ 1 ≠ x₂ 1 := by
  intro S h x₁ x₂
  have hae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
  have hx₁_sol : IsSweepingSolOn (fun _ ↦ S) h 0 1 x₁ := by
    refine ⟨⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp [x₁]⟩, ?_⟩
    filter_upwards [hae] with t ht
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [Real.two_le_pi]))
    have hx₁_norm : ‖x₁ t‖ = 1 := by
      have hsq : ‖x₁ t‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x₁]
      nlinarith [norm_nonneg (x₁ t)]
    have hdiff : h t - deriv x₁ t = (-(Real.sin t)⁻¹) • x₁ t := by
      rw [deriv_const, sub_zero]
      simp only [h, ht.1.ne', ↓reduceIte]; ext i; fin_cases i <;> simp [x₁]
    rw [hdiff]
    exact neg_smul_mem_proximalNormalCone_compl_ball hx₁_norm (inv_nonneg.mpr hsin_pos.le)
  have hx₂_sol : IsSweepingSolOn (fun _ ↦ S) h 0 1 x₂ := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hx₂_eq : x₂ = fun t ↦ Real.cos t • e₀ + Real.sin t • e₁ := by
      ext t i; fin_cases i <;> simp [x₂, e₀, e₁]
    let v₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-Real.sin t) • e₀ + Real.cos t • e₁
    have hv₂_cont : Continuous v₂ := by dsimp [v₂]; fun_prop
    have hx₂_deriv : ∀ t : ℝ, HasDerivAt x₂ (v₂ t) t := fun t ↦ by
      rw [hx₂_eq]
      exact ((Real.hasDerivAt_cos t).smul_const e₀).add ((Real.hasDerivAt_sin t).smul_const e₁)
    refine ⟨⟨v₂, hv₂_cont.intervalIntegrable 0 1, fun t _ ↦ ?_⟩, ?_⟩
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx₂_deriv s)
        (hv₂_cont.intervalIntegrable 0 t), add_sub_cancel]
    · filter_upwards [hae] with t ht
      have hsin_pos : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [Real.two_le_pi]))
      have hcos_nn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.two_le_pi, ht.1], ht.2.le.trans (by linarith [Real.two_le_pi])⟩
      have hx₂_norm : ‖x₂ t‖ = 1 := by
        have hsq : ‖x₂ t‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, x₂]
          exact Real.cos_sq_add_sin_sq t
        nlinarith [norm_nonneg (x₂ t)]
      have hdiff : h t - deriv x₂ t = (-(Real.cos t / Real.sin t)) • x₂ t := by
        rw [(hx₂_deriv t).deriv]; ext i; fin_cases i
        · dsimp only [h, x₂, v₂, e₀, e₁]
          rw [PiLp.sub_apply, ite_eq_right ht.1.ne', PiLp.smul_apply, smul_eq_mul]; simp
          have hcs := Real.cos_sq_add_sin_sq t; field_simp [hsin_pos.ne']; linarith
        · dsimp only [h, x₂, v₂, e₀, e₁]
          rw [PiLp.sub_apply, ite_eq_right ht.1.ne', PiLp.smul_apply, smul_eq_mul]; simp
          field_simp [hsin_pos.ne']
      rw [hdiff]
      exact neg_smul_mem_proximalNormalCone_compl_ball hx₂_norm (div_nonneg hcos_nn hsin_pos.le)
  refine ⟨by simpa only [ENNReal.ofReal_one] using
      PaperLib.Optimization.isUniformlyProxRegular_compl_ball_eucl2 (r := 1) one_pos,
    hx₁_sol, hx₂_sol, by ext i; fin_cases i <;> simp [x₁, x₂], fun heq ↦ ?_⟩
  have hsin1 : (0 : ℝ) = Real.sin 1 := by simpa [x₁, x₂] using congrArg (fun p ↦ p 1) heq
  have hpos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  linarith
end Witnesses
end ODE
