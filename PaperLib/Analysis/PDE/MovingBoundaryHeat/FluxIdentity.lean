module

public import PaperLib.Analysis.PDE.MovingBoundaryHeat.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moving-Boundary Heat Flux Identity and Leibniz Differentiation

Intrinsic continuity, Leibniz differentiation, and integrated boundary flux identity for integrals
over a time-dependent spatial interval `[0, s(t)]` on `movingHeatSlab s T`, without requiring any
extension of `u` outside `movingHeatSlab s T`.

## Main declarations

* `MovingBoundaryHeat.continuousOn_movingHeat_intervalIntegral`: continuity on `[0, T]` of
  `t ↦ ∫ x in (0 : ℝ)..(s t), u x t` for continuous `u` on `movingHeatSlab s T` and `s ≥ 0`.
* `MovingBoundaryHeat.hasDerivAt_movingHeat_intervalIntegral`: intrinsic Leibniz differentiation of
  `t ↦ ∫ x in (0 : ℝ)..(s t), u x t` when `u` vanishes on the moving boundary `x = s(t)` and
  `∂_t u` is locally continuous up to the boundary on `movingHeatSlab s T`.
* `MovingBoundaryHeat.integral_neg_deriv_rightBoundary_eq`: integrated flux balance relating the
  integrated right-boundary flux `-∫₀ᵗ u_x(s(z), z) dz` to the left-boundary flux
  `-∫₀ᵗ u_x(0, z) dz` and the stored heat `-∫₀^{s(t)} u(x, t) dx` for `s(0) = 0`.
* `MovingBoundaryHeat.integral_neg_deriv_rightBoundary_eq_of_heat`: specialization to
  classical solutions of `u_t = u_xx` via `deriv (fun y ↦ deriv (fun z ↦ u z t) y) x`.
* `MovingBoundaryHeat.integral_neg_deriv_rightBoundary_eq_of_heat_extension`: intrinsic variant
  using a continuous extension `uxx` agreeing with `u_xx` on `movingHeatOpen s T`, avoiding any
  extension of `u` outside `movingHeatSlab s T`.
* `MovingBoundaryHeat.fluxIdentity_exactStefan_witness`: concrete active witness for the exact
  Stefan profile `u(x, t) = exp(t - x) - 1`, `s(t) = t`, `T = 1`.

## References

* Evangelos F. Magirou, Paraskevas Vassalos, Nikolaos Barakitis, *On a Boundary Updating Method
  for the Scalar Stefan Problem*, arXiv:2202.06418 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MovingBoundaryHeat

open scoped Topology

private lemma continuousOn_slice_Icc {S : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) S) {t a b : ℝ}
    (hmem : ∀ x ∈ Set.Icc a b, (x, t) ∈ S) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc a b) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn hmem

private lemma intervalIntegrable_slice_Icc {S : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) S) {t a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ x ∈ Set.Icc a b, (x, t) ∈ S) :
    IntervalIntegrable (fun x ↦ f x t) MeasureTheory.volume a b :=
  (continuousOn_slice_Icc hf hmem).intervalIntegrable_of_Icc hab

private lemma abs_sub_min_le_abs_sub (a b : ℝ) : |a - min a b| ≤ |a - b| := by
  rcases le_total a b with h | h
  · simp [min_eq_left h]
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

/-! ### 1. Continuity and Leibniz differentiation on `movingHeatSlab` -/

/-- For a continuous moving boundary `s ≥ 0` on `[0, T]` with `0 ≤ T` and a function `u`
continuous on `movingHeatSlab s T`, the spatial integral `t ↦ ∫ x in (0 : ℝ)..(s t), u x t`
is continuous on `[0, T]`. -/
theorem continuousOn_movingHeat_intervalIntegral {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hs_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ s t)
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T)) :
    ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..(s t), u x t) (Set.Icc 0 T) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hK : IsCompact (movingHeatSlab s T) := isCompact_movingHeatSlab hs_cont
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ movingHeatSlab s T :=
    mem_movingHeatSlab_iff.mpr ⟨le_rfl, hT, le_rfl, hs_nonneg 0 ⟨le_rfl, hT⟩⟩
  obtain ⟨p_max, _, hp_max⟩ :=
    hK.exists_isMaxOn ⟨((0 : ℝ), (0 : ℝ)), h0_mem⟩ (continuous_abs.comp_continuousOn hu_cont)
  let M : ℝ := |u p_max.1 p_max.2| + 1
  have hM_pos : 0 < M := by positivity
  have hu_bound : ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s T → |u x t| ≤ M :=
    fun x t hxt ↦ (hp_max hxt).trans (lt_add_one _).le
  have hs0_nonneg : 0 ≤ s t₀ := hs_nonneg t₀ ht₀
  let ε₁ : ℝ := ε / (3 * (s t₀ + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  have hu_uc : UniformContinuousOn (Function.uncurry u) (movingHeatSlab s T) :=
    hK.uniformContinuousOn_of_continuous hu_cont
  rw [Metric.uniformContinuousOn_iff] at hu_uc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hu_uc ε₁ hε₁_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp (hs_cont t₀ ht₀) (ε / (3 * M))
    (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht hdist ↦ ?_⟩
  have hdist₁ : dist t t₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist₂ : dist t t₀ < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  have hs_dist : dist (s t) (s t₀) < ε / (3 * M) := hδ₂ ht hdist₂
  have hst_nonneg : 0 ≤ s t := hs_nonneg t ht
  let m : ℝ := min (s t) (s t₀)
  have hm_nonneg : 0 ≤ m := le_min hst_nonneg hs0_nonneg
  have hm_le_t : m ≤ s t := min_le_left _ _
  have hm_le_t₀ : m ≤ s t₀ := min_le_right _ _
  have hmem_t : ∀ x ∈ Set.Icc 0 (s t), (x, t) ∈ movingHeatSlab s T :=
    fun x hx ↦ mem_movingHeatSlab_iff.mpr ⟨ht.1, ht.2, hx.1, hx.2⟩
  have hmem_t₀ : ∀ x ∈ Set.Icc 0 (s t₀), (x, t₀) ∈ movingHeatSlab s T :=
    fun x hx ↦ mem_movingHeatSlab_iff.mpr ⟨ht₀.1, ht₀.2, hx.1, hx.2⟩
  have hint_t0m : IntervalIntegrable (fun x ↦ u x t) MeasureTheory.volume 0 m :=
    intervalIntegrable_slice_Icc hu_cont hm_nonneg fun x hx ↦ hmem_t x ⟨hx.1, hx.2.trans hm_le_t⟩
  have hint_tmt : IntervalIntegrable (fun x ↦ u x t) MeasureTheory.volume m (s t) :=
    intervalIntegrable_slice_Icc hu_cont hm_le_t
      fun x hx ↦ hmem_t x ⟨hm_nonneg.trans hx.1, hx.2⟩
  have hint_t₀0m : IntervalIntegrable (fun x ↦ u x t₀) MeasureTheory.volume 0 m :=
    intervalIntegrable_slice_Icc hu_cont hm_nonneg
      fun x hx ↦ hmem_t₀ x ⟨hx.1, hx.2.trans hm_le_t₀⟩
  have hint_t₀mt₀ : IntervalIntegrable (fun x ↦ u x t₀) MeasureTheory.volume m (s t₀) :=
    intervalIntegrable_slice_Icc hu_cont hm_le_t₀
      fun x hx ↦ hmem_t₀ x ⟨hm_nonneg.trans hx.1, hx.2⟩
  have hsplit_t :
      ∫ x in (0 : ℝ)..(s t), u x t =
        (∫ x in (0 : ℝ)..m, u x t) + ∫ x in m..(s t), u x t :=
    (intervalIntegral.integral_add_adjacent_intervals hint_t0m hint_tmt).symm
  have hsplit_t₀ :
      ∫ x in (0 : ℝ)..(s t₀), u x t₀ =
        (∫ x in (0 : ℝ)..m, u x t₀) + ∫ x in m..(s t₀), u x t₀ :=
    (intervalIntegral.integral_add_adjacent_intervals hint_t₀0m hint_t₀mt₀).symm
  have hdiff_eq :
      (∫ x in (0 : ℝ)..(s t), u x t) - ∫ x in (0 : ℝ)..(s t₀), u x t₀ =
        (∫ x in (0 : ℝ)..m, (u x t - u x t₀)) +
          (∫ x in m..(s t), u x t) - ∫ x in m..(s t₀), u x t₀ := by
    rw [hsplit_t, hsplit_t₀, intervalIntegral.integral_sub hint_t0m hint_t₀0m]
    ring
  have hterm1 : |∫ x in (0 : ℝ)..m, (u x t - u x t₀)| < ε / 3 := by
    have hnorm : ∀ x ∈ Set.uIoc 0 m, ‖u x t - u x t₀‖ ≤ ε₁ := by
      intro x hx
      rw [Set.uIoc_of_le hm_nonneg] at hx
      have hxt : (x, t) ∈ movingHeatSlab s T :=
        hmem_t x ⟨hx.1.le, hx.2.trans hm_le_t⟩
      have hxt₀ : (x, t₀) ∈ movingHeatSlab s T :=
        hmem_t₀ x ⟨hx.1.le, hx.2.trans hm_le_t₀⟩
      have hdp : dist (x, t) (x, t₀) < δ₁ := by
        simpa [Prod.dist_eq] using hdist₁
      exact (hδ₁ (x, t) hxt (x, t₀) hxt₀ hdp).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hm_nonneg] at hle
    have hmul : ε₁ * m < ε / 3 := by
      have hm_lt : m < s t₀ + 1 := lt_of_le_of_lt hm_le_t₀ (lt_add_one _)
      calc
        ε₁ * m < ε₁ * (s t₀ + 1) := mul_lt_mul_of_pos_left hm_lt hε₁_pos
        _ = ε / 3 := by
          dsimp [ε₁]
          field_simp
    exact lt_of_le_of_lt hle hmul
  have hterm2 : |∫ x in m..(s t), u x t| < ε / 3 := by
    have hnorm : ∀ x ∈ Set.uIoc m (s t), ‖u x t‖ ≤ M := by
      intro x hx
      rw [Set.uIoc_of_le hm_le_t] at hx
      exact hu_bound (hmem_t x ⟨hm_nonneg.trans hx.1.le, hx.2⟩)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs] at hle
    have hst_sub : |s t - m| < ε / (3 * M) :=
      (abs_sub_min_le_abs_sub (s t) (s t₀)).trans_lt (by simpa [Real.dist_eq] using hs_dist)
    calc
      |∫ x in m..(s t), u x t| ≤ M * |s t - m| := hle
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hst_sub hM_pos
      _ = ε / 3 := by field_simp
  have hterm3 : |∫ x in m..(s t₀), u x t₀| < ε / 3 := by
    have hnorm : ∀ x ∈ Set.uIoc m (s t₀), ‖u x t₀‖ ≤ M := by
      intro x hx
      rw [Set.uIoc_of_le hm_le_t₀] at hx
      exact hu_bound (hmem_t₀ x ⟨hm_nonneg.trans hx.1.le, hx.2⟩)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs] at hle
    have hst₀_sub : |s t₀ - m| < ε / (3 * M) := by
      rw [show m = min (s t₀) (s t) from min_comm _ _]
      refine (abs_sub_min_le_abs_sub (s t₀) (s t)).trans_lt ?_
      simpa [Real.dist_eq, dist_comm] using hs_dist
    calc
      |∫ x in m..(s t₀), u x t₀| ≤ M * |s t₀ - m| := hle
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hst₀_sub hM_pos
      _ = ε / 3 := by field_simp
  rw [Real.dist_eq, hdiff_eq]
  calc
    |(∫ x in (0 : ℝ)..m, (u x t - u x t₀)) +
        (∫ x in m..(s t), u x t) - ∫ x in m..(s t₀), u x t₀|
      ≤ |∫ x in (0 : ℝ)..m, (u x t - u x t₀)| +
          (|∫ x in m..(s t), u x t| + |∫ x in m..(s t₀), u x t₀|) := by
        have h1 := abs_sub ((∫ x in (0 : ℝ)..m, (u x t - u x t₀)) + ∫ x in m..(s t), u x t)
          (∫ x in m..(s t₀), u x t₀)
        have h2 := abs_add_le (∫ x in (0 : ℝ)..m, (u x t - u x t₀)) (∫ x in m..(s t), u x t)
        linarith
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

private lemma abs_sub_le_of_mem_uIcc {t₀ t τ : ℝ} (hτ : τ ∈ Set.uIcc t₀ t) :
    |τ - t₀| ≤ |t - t₀| := by
  rcases le_total t₀ t with hle | hle
  · rw [Set.uIcc_of_le hle] at hτ
    rw [abs_of_nonneg (sub_nonneg.mpr hτ.1), abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [hτ.2]
  · rw [Set.uIcc_of_ge hle] at hτ
    rw [abs_of_nonpos (sub_nonpos.mpr hτ.2), abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith [hτ.1]

private lemma mvt_time_difference_bound {s : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ} {T t₀ t m x ε : ℝ}
    (hτ_oo : Set.uIcc t₀ t ⊆ Set.Ioo 0 T)
    (hm_le : ∀ τ ∈ Set.uIcc t₀ t, m ≤ s τ)
    (hx : x ∈ Set.Ioo 0 m)
    (hut_time : ∀ ⦃x τ⦄, (x, τ) ∈ movingHeatOpen s T →
      HasDerivAt (fun r ↦ u x r) (ut x τ) τ)
    (hut_close : ∀ τ ∈ Set.uIcc t₀ t, |ut x τ - ut x t₀| ≤ ε) :
    |u x t - u x t₀ - (t - t₀) * ut x t₀| ≤ ε * |t - t₀| := by
  have hderiv : ∀ τ ∈ Set.uIcc t₀ t,
      HasDerivWithinAt (fun r ↦ u x r - r * ut x t₀) (ut x τ - ut x t₀) (Set.uIcc t₀ t) τ := by
    intro τ hτ
    have hτ_mem : τ ∈ Set.Ioo 0 T := hτ_oo hτ
    have hmem : (x, τ) ∈ movingHeatOpen s T :=
      mem_movingHeatOpen_iff.mpr ⟨hτ_mem.1, hτ_mem.2, hx.1, hx.2.trans_le (hm_le τ hτ)⟩
    have hu_deriv := hut_time hmem
    have hlin : HasDerivAt (fun r ↦ r * ut x t₀) (ut x t₀) τ := by
      simpa using (hasDerivAt_id τ).mul_const (ut x t₀)
    exact (hu_deriv.sub hlin).hasDerivWithinAt
  have hbound : ∀ τ ∈ Set.uIcc t₀ t, ‖ut x τ - ut x t₀‖ ≤ ε :=
    fun τ hτ ↦ by simpa [Real.norm_eq_abs] using hut_close τ hτ
  have hmvt := (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    Set.left_mem_uIcc Set.right_mem_uIcc
  have hring : (u x t - t * ut x t₀) - (u x t₀ - t₀ * ut x t₀) =
      u x t - u x t₀ - (t - t₀) * ut x t₀ := by ring
  simpa [Real.norm_eq_abs, hring] using hmvt

private lemma abs_integral_sub_vanish_le {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T τ m ε₂ δ_u : ℝ}
    (hτ_slab : τ ∈ Set.Icc 0 T) (hm_pos : 0 < m) (hm_le : m ≤ s τ)
    (hu_vanish : u (s τ) τ = 0)
    (hδ_u : ∀ p ∈ movingHeatSlab s T, ∀ q ∈ movingHeatSlab s T,
      dist p q < δ_u → dist (u p.1 p.2) (u q.1 q.2) < ε₂)
    (hgap : s τ - m < δ_u) :
    |∫ x in m..(s τ), u x τ| ≤ ε₂ * (s τ - m) := by
  have hnorm : ∀ x ∈ Set.uIoc m (s τ), ‖u x τ‖ ≤ ε₂ := by
    intro x hx
    rw [Set.uIoc_of_le hm_le] at hx
    have hxτ : (x, τ) ∈ movingHeatSlab s T :=
      mem_movingHeatSlab_iff.mpr ⟨hτ_slab.1, hτ_slab.2, hm_pos.le.trans hx.1.le, hx.2⟩
    have hsτ : (s τ, τ) ∈ movingHeatSlab s T :=
      mem_movingHeatSlab_iff.mpr ⟨hτ_slab.1, hτ_slab.2, hm_pos.le.trans hm_le, le_rfl⟩
    have hdist_x : dist (x, τ) (s τ, τ) < δ_u := by
      have h1 : |x - s τ| ≤ s τ - m := by
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
        linarith [hx.1]
      simpa [Prod.dist_eq, Real.dist_eq] using h1.trans_lt hgap
    simpa [hu_vanish, Real.dist_eq, Real.norm_eq_abs] using
      (hδ_u (x, τ) hxτ (s τ, τ) hsτ hdist_x).le
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm_le)] at hle

private lemma movingHeat_leibniz_main_term_le {s : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ}
    {T t₀ t m δ₀ δ_ut ε₁ : ℝ}
    (hδ₀_sub : Set.Icc (t₀ - δ₀) (t₀ + δ₀) ⊆ Set.Ioo 0 T)
    (ht_δ₀ : |t - t₀| < δ₀) (ht_δ_ut : |t - t₀| < δ_ut)
    (hm_pos : 0 < m) (hm_le : ∀ τ ∈ Set.uIcc t₀ t, m ≤ s τ)
    (ht₀_slab : t₀ ∈ Set.Icc 0 T) (ht_slab : t ∈ Set.Icc 0 T)
    (hδ₀_pos : 0 < δ₀)
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T))
    (hut_cont_loc : ContinuousOn (Function.uncurry ut)
      (movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀))))
    (hut_time : ∀ ⦃x τ⦄, (x, τ) ∈ movingHeatOpen s T → HasDerivAt (fun r ↦ u x r) (ut x τ) τ)
    (hδ_ut : ∀ p ∈ movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀)),
      ∀ q ∈ movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀)),
        dist p q < δ_ut → dist (ut p.1 p.2) (ut q.1 q.2) < ε₁) :
    |∫ x in (0 : ℝ)..m, (u x t - u x t₀ - (t - t₀) * ut x t₀)| ≤ ε₁ * |t - t₀| * m := by
  let K_ut : Set (ℝ × ℝ) := movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀))
  have hm_le_t₀ : m ≤ s t₀ := hm_le t₀ Set.left_mem_uIcc
  have hm_le_t : m ≤ s t := hm_le t Set.right_mem_uIcc
  have hsub_uIcc_Icc : Set.uIcc t₀ t ⊆ Set.Icc (t₀ - δ₀) (t₀ + δ₀) := by
    intro τ hτ
    have hτ_lt : |τ - t₀| < δ₀ := (abs_sub_le_of_mem_uIcc hτ).trans_lt ht_δ₀
    exact ⟨by linarith [neg_le_abs (τ - t₀)], by linarith [le_abs_self (τ - t₀)]⟩
  let g : ℝ → ℝ := fun x ↦ |u x t - u x t₀ - (t - t₀) * ut x t₀|
  have hg_cont : ContinuousOn g (Set.Icc 0 m) := by
    have h1 : ContinuousOn (fun x ↦ u x t) (Set.Icc 0 m) :=
      continuousOn_slice_Icc hu_cont fun x hx ↦
        mem_movingHeatSlab_iff.mpr ⟨ht_slab.1, ht_slab.2, hx.1, hx.2.trans hm_le_t⟩
    have h2 : ContinuousOn (fun x ↦ u x t₀) (Set.Icc 0 m) :=
      continuousOn_slice_Icc hu_cont fun x hx ↦
        mem_movingHeatSlab_iff.mpr ⟨ht₀_slab.1, ht₀_slab.2, hx.1, hx.2.trans hm_le_t₀⟩
    have h3 : ContinuousOn (fun x ↦ ut x t₀) (Set.Icc 0 m) :=
      continuousOn_slice_Icc hut_cont_loc fun x hx ↦
        ⟨mem_movingHeatSlab_iff.mpr ⟨ht₀_slab.1, ht₀_slab.2, hx.1, hx.2.trans hm_le_t₀⟩,
          trivial, by linarith, by linarith⟩
    exact continuous_abs.comp_continuousOn ((h1.sub h2).sub (continuousOn_const.mul h3))
  have hg_oo : ∀ x ∈ Set.Ioo 0 m, g x ≤ ε₁ * |t - t₀| := by
    intro x hx
    have hut_close : ∀ τ ∈ Set.uIcc t₀ t, |ut x τ - ut x t₀| ≤ ε₁ := by
      intro τ hτ
      have hτ_Icc : τ ∈ Set.Icc (t₀ - δ₀) (t₀ + δ₀) := hsub_uIcc_Icc hτ
      have hτ_oo : τ ∈ Set.Ioo 0 T := hδ₀_sub hτ_Icc
      have hxτ_mem : (x, τ) ∈ K_ut :=
        ⟨mem_movingHeatSlab_iff.mpr ⟨hτ_oo.1.le, hτ_oo.2.le, hx.1.le, hx.2.le.trans (hm_le τ hτ)⟩,
          trivial, hτ_Icc⟩
      have hxt₀_mem : (x, t₀) ∈ K_ut :=
        ⟨mem_movingHeatSlab_iff.mpr ⟨ht₀_slab.1, ht₀_slab.2, hx.1.le, hx.2.le.trans hm_le_t₀⟩,
          trivial, by linarith, by linarith⟩
      have hτ_dist : dist (x, τ) (x, t₀) < δ_ut := by
        simpa [Prod.dist_eq, Real.dist_eq] using (abs_sub_le_of_mem_uIcc hτ).trans_lt ht_δ_ut
      exact (hδ_ut (x, τ) hxτ_mem (x, t₀) hxt₀_mem hτ_dist).le
    exact mvt_time_difference_bound (fun _ hτ ↦ hδ₀_sub (hsub_uIcc_Icc hτ))
      hm_le hx hut_time hut_close
  have hnorm : ∀ x ∈ Set.uIoc 0 m, ‖u x t - u x t₀ - (t - t₀) * ut x t₀‖ ≤ ε₁ * |t - t₀| := by
    intro x hx
    rw [Set.uIoc_of_le hm_pos.le] at hx
    rw [Real.norm_eq_abs]
    rcases eq_or_lt_of_le hx.2 with hxm | hx_lt
    · rw [hxm]
      have hm_cl : m ∈ closure (Set.Ioo 0 m) := by
        rw [closure_Ioo hm_pos.ne]
        exact ⟨hm_pos.le, le_rfl⟩
      have _ : (𝓝[Set.Ioo 0 m] m).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hm_cl
      have htend : Filter.Tendsto g (𝓝[Set.Ioo 0 m] m) (𝓝 (g m)) :=
        (hg_cont m ⟨hm_pos.le, le_rfl⟩).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun y hy ↦ hg_oo y hy)
    · exact hg_oo x ⟨hx.1, hx_lt⟩
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hm_pos.le] at hle

private lemma hasDerivAt_abs_sub_le_near {s : ℝ → ℝ} {s' t₀ : ℝ}
    (hs_diff : HasDerivAt s s' t₀) :
    ∀ᶠ t in 𝓝 t₀, |s t - s t₀| ≤ (|s'| + 1) * |t - t₀| := by
  have ho : (fun t ↦ s t - s t₀ - (t - t₀) * s') =o[𝓝 t₀] (fun t ↦ t - t₀) := by
    simpa [smul_eq_mul] using (hasDerivAt_iff_isLittleO.mp hs_diff)
  filter_upwards [Asymptotics.isLittleO_iff.mp ho zero_lt_one] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at ht
  calc
    |s t - s t₀| = |(s t - s t₀ - (t - t₀) * s') + (t - t₀) * s'| := by ring_nf
    _ ≤ |s t - s t₀ - (t - t₀) * s'| + |(t - t₀) * s'| := abs_add_le _ _
    _ ≤ |t - t₀| + |t - t₀| * |s'| := by rw [abs_mul]; gcongr
    _ = (|s'| + 1) * |t - t₀| := by ring

private lemma movingHeat_leibniz_split {s : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ} {T t₀ t m δ₀ : ℝ}
    (ht_slab : t ∈ Set.Icc 0 T) (ht₀_slab : t₀ ∈ Set.Icc 0 T) (hδ₀_pos : 0 < δ₀)
    (hm_pos : 0 < m) (hm_le_t : m ≤ s t) (hm_le_t₀ : m ≤ s t₀)
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T))
    (hut_cont_loc : ContinuousOn (Function.uncurry ut)
      (movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀)))) :
    (∫ x in (0 : ℝ)..(s t), u x t) - (∫ x in (0 : ℝ)..(s t₀), u x t₀) -
        (t - t₀) • (∫ x in (0 : ℝ)..(s t₀), ut x t₀) =
      (∫ x in (0 : ℝ)..m, (u x t - u x t₀ - (t - t₀) * ut x t₀)) +
        (∫ x in m..(s t), u x t) - (∫ x in m..(s t₀), u x t₀) -
        (t - t₀) * (∫ x in m..(s t₀), ut x t₀) := by
  have hmem_t : ∀ x ∈ Set.Icc 0 (s t), (x, t) ∈ movingHeatSlab s T :=
    fun x hx ↦ mem_movingHeatSlab_iff.mpr ⟨ht_slab.1, ht_slab.2, hx.1, hx.2⟩
  have hmem_t₀ : ∀ x ∈ Set.Icc 0 (s t₀), (x, t₀) ∈ movingHeatSlab s T :=
    fun x hx ↦ mem_movingHeatSlab_iff.mpr ⟨ht₀_slab.1, ht₀_slab.2, hx.1, hx.2⟩
  have hmem_ut_t₀ : ∀ x ∈ Set.Icc 0 (s t₀),
      (x, t₀) ∈ movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀)) :=
    fun x hx ↦ ⟨hmem_t₀ x hx, trivial, by linarith, by linarith⟩
  have hint_t0m := intervalIntegrable_slice_Icc hu_cont hm_pos.le
    fun x hx ↦ hmem_t x ⟨hx.1, hx.2.trans hm_le_t⟩
  have hint_tmt := intervalIntegrable_slice_Icc hu_cont hm_le_t
    fun x hx ↦ hmem_t x ⟨hm_pos.le.trans hx.1, hx.2⟩
  have hint_t₀0m := intervalIntegrable_slice_Icc hu_cont hm_pos.le
    fun x hx ↦ hmem_t₀ x ⟨hx.1, hx.2.trans hm_le_t₀⟩
  have hint_t₀mt₀ := intervalIntegrable_slice_Icc hu_cont hm_le_t₀
    fun x hx ↦ hmem_t₀ x ⟨hm_pos.le.trans hx.1, hx.2⟩
  have hint_ut0m := intervalIntegrable_slice_Icc hut_cont_loc hm_pos.le
    fun x hx ↦ hmem_ut_t₀ x ⟨hx.1, hx.2.trans hm_le_t₀⟩
  have hint_utmt₀ := intervalIntegrable_slice_Icc hut_cont_loc hm_le_t₀
    fun x hx ↦ hmem_ut_t₀ x ⟨hm_pos.le.trans hx.1, hx.2⟩
  have hsplit_t := (intervalIntegral.integral_add_adjacent_intervals hint_t0m hint_tmt).symm
  have hsplit_t₀ := (intervalIntegral.integral_add_adjacent_intervals hint_t₀0m hint_t₀mt₀).symm
  have hsplit_ut := (intervalIntegral.integral_add_adjacent_intervals hint_ut0m hint_utmt₀).symm
  rw [hsplit_t, hsplit_t₀, hsplit_ut, smul_eq_mul]
  rw [intervalIntegral.integral_sub (hint_t0m.sub hint_t₀0m) (hint_ut0m.const_mul (t - t₀))]
  rw [intervalIntegral.integral_sub hint_t0m hint_t₀0m, intervalIntegral.integral_const_mul]
  ring

/-- Intrinsic Leibniz rule for differentiating `t ↦ ∫ x in (0 : ℝ)..(s t), u x t` at an interior
time `t₀ ∈ (0, T)`, assuming `u` vanishes on the moving boundary `x = s(t)` and `ut = ∂_t u` is
continuous up to the moving boundary on a compact time slice around `t₀`. No extension of `u`
outside `movingHeatSlab s T` is needed. -/
theorem hasDerivAt_movingHeat_intervalIntegral {s : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ}
    {T t₀ s' : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 T)
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hs_pos : ∀ t ∈ Set.Ioo 0 T, 0 < s t)
    (hs_diff : HasDerivAt s s' t₀)
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T))
    (hu_vanish : ∀ t ∈ Set.Icc 0 T, u (s t) t = 0)
    (hut_cont : ∃ δ > 0, Set.Icc (t₀ - δ) (t₀ + δ) ⊆ Set.Ioo 0 T ∧
      ContinuousOn (Function.uncurry ut)
        (movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Icc (t₀ - δ) (t₀ + δ))))
    (hut_time : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      HasDerivAt (fun τ ↦ u x τ) (ut x t) t) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..(s t), u x t)
      (∫ x in (0 : ℝ)..(s t₀), ut x t₀) t₀ := by
  classical
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub, hut_cont_loc⟩ := hut_cont
  let K_ut : Set (ℝ × ℝ) := movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀))
  have hK_slab : IsCompact (movingHeatSlab s T) := isCompact_movingHeatSlab hs_cont
  have hK_ut : IsCompact K_ut := hK_slab.inter_right (isClosed_univ.prod isClosed_Icc)
  have ht₀_slab : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1.le, ht₀.2.le⟩
  have hs0_pos : 0 < s t₀ := hs_pos t₀ ht₀
  have h0t₀_mem : ((0 : ℝ), t₀) ∈ K_ut :=
    ⟨mem_movingHeatSlab_iff.mpr ⟨ht₀.1.le, ht₀.2.le, le_rfl, hs0_pos.le⟩,
      trivial, by linarith, by linarith⟩
  obtain ⟨p_ut, _, hp_ut⟩ :=
    hK_ut.exists_isMaxOn ⟨((0 : ℝ), t₀), h0t₀_mem⟩ (continuous_abs.comp_continuousOn hut_cont_loc)
  let M_ut : ℝ := |ut p_ut.1 p_ut.2| + 1
  have hM_ut_pos : 0 < M_ut := by positivity
  have hut_bound : ∀ ⦃x t⦄, (x, t) ∈ K_ut → |ut x t| ≤ M_ut :=
    fun x t hxt ↦ (hp_ut hxt).trans (lt_add_one _).le
  let L : ℝ := |s'| + 1
  have hL_pos : 0 < L := by positivity
  obtain ⟨r_s, hr_s_pos, hr_s⟩ := Metric.eventually_nhds_iff.mp (hasDerivAt_abs_sub_le_near hs_diff)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let ε₁ : ℝ := ε / (4 * (s t₀ + 1))
  let ε₂ : ℝ := ε / (4 * (2 * L + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₂_pos : 0 < ε₂ := by positivity
  have hut_uc := hK_ut.uniformContinuousOn_of_continuous hut_cont_loc
  rw [Metric.uniformContinuousOn_iff] at hut_uc
  obtain ⟨δ_ut, hδ_ut_pos, hδ_ut⟩ := hut_uc ε₁ hε₁_pos
  have hu_uc := hK_slab.uniformContinuousOn_of_continuous hu_cont
  rw [Metric.uniformContinuousOn_iff] at hu_uc
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := hu_uc ε₂ hε₂_pos
  let δ : ℝ := min (min δ₀ (r_s / 2))
    (min δ_ut (min (δ_u / (2 * L + 1)) (ε / (4 * (M_ut * L + 1)))))
  have hδ_pos : 0 < δ := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun t ht_dist ↦ ?_⟩
  rw [Real.dist_eq] at ht_dist
  have ht_δ₀ : |t - t₀| < δ₀ :=
    lt_of_lt_of_le ht_dist ((min_le_left _ _).trans (min_le_left _ _))
  have ht_rs : |t - t₀| < r_s / 2 :=
    lt_of_lt_of_le ht_dist ((min_le_left _ _).trans (min_le_right _ _))
  have ht_δ_ut : |t - t₀| < δ_ut :=
    lt_of_lt_of_le ht_dist ((min_le_right _ _).trans (min_le_left _ _))
  have ht_δ_u : |t - t₀| < δ_u / (2 * L + 1) :=
    lt_of_lt_of_le ht_dist ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht_err : |t - t₀| < ε / (4 * (M_ut * L + 1)) :=
    lt_of_lt_of_le ht_dist ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsub_uIcc_Icc : Set.uIcc t₀ t ⊆ Set.Icc (t₀ - δ₀) (t₀ + δ₀) := fun τ hτ ↦ by
    have hτ_lt : |τ - t₀| < δ₀ := (abs_sub_le_of_mem_uIcc hτ).trans_lt ht_δ₀
    exact ⟨by linarith [neg_le_abs (τ - t₀)], by linarith [le_abs_self (τ - t₀)]⟩
  have hsub_uIcc_IccT : Set.uIcc t₀ t ⊆ Set.Icc 0 T :=
    fun _ hτ ↦ ⟨(hδ₀_sub (hsub_uIcc_Icc hτ)).1.le, (hδ₀_sub (hsub_uIcc_Icc hτ)).2.le⟩
  obtain ⟨τ_min, hτ_min_mem, hτ_min⟩ :=
    isCompact_uIcc.exists_isMinOn ⟨t₀, Set.left_mem_uIcc⟩ (hs_cont.mono hsub_uIcc_IccT)
  let m : ℝ := s τ_min
  have hm_pos : 0 < m := hs_pos τ_min (hδ₀_sub (hsub_uIcc_Icc hτ_min_mem))
  have hm_le : ∀ τ ∈ Set.uIcc t₀ t, m ≤ s τ := fun τ hτ ↦ hτ_min hτ
  have hm_le_t₀ : m ≤ s t₀ := hm_le t₀ Set.left_mem_uIcc
  have hm_le_t : m ≤ s t := hm_le t Set.right_mem_uIcc
  have ht_oo : t ∈ Set.Ioo 0 T := hδ₀_sub (hsub_uIcc_Icc Set.right_mem_uIcc)
  have ht_slab : t ∈ Set.Icc 0 T := ⟨ht_oo.1.le, ht_oo.2.le⟩
  have hτ_min_dist : |τ_min - t₀| < r_s := by
    have h1 := abs_sub_le_of_mem_uIcc hτ_min_mem
    linarith
  have hm_t₀_bound : s t₀ - m ≤ L * |t - t₀| := by
    have h1 : |s τ_min - s t₀| ≤ L * |τ_min - t₀| :=
      hr_s (by simpa [Real.dist_eq] using hτ_min_dist)
    calc
      s t₀ - m = s t₀ - s τ_min := rfl
      _ ≤ |s τ_min - s t₀| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ L * |τ_min - t₀| := h1
      _ ≤ L * |t - t₀| := mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_uIcc hτ_min_mem) hL_pos.le
  have ht_t₀_bound : |s t - s t₀| ≤ L * |t - t₀| :=
    hr_s (by simpa [Real.dist_eq] using lt_trans ht_rs (half_lt_self hr_s_pos))
  have hm_t_bound : s t - m ≤ 2 * L * |t - t₀| := by
    have h1 : s t - s t₀ ≤ |s t - s t₀| := le_abs_self _
    linarith
  have hmem_ut_t₀ : ∀ x ∈ Set.Icc 0 (s t₀), (x, t₀) ∈ K_ut := fun x hx ↦
    ⟨mem_movingHeatSlab_iff.mpr ⟨ht₀_slab.1, ht₀_slab.2, hx.1, hx.2⟩,
      trivial, by linarith, by linarith⟩
  have herr_eq := movingHeat_leibniz_split ht_slab ht₀_slab hδ₀_pos hm_pos hm_le_t hm_le_t₀
    hu_cont hut_cont_loc
  have hterm1 :
      |∫ x in (0 : ℝ)..m, (u x t - u x t₀ - (t - t₀) * ut x t₀)| ≤ (ε / 4) * |t - t₀| := by
    have hmain := movingHeat_leibniz_main_term_le hδ₀_sub ht_δ₀ ht_δ_ut hm_pos hm_le
      ht₀_slab ht_slab hδ₀_pos hu_cont hut_cont_loc hut_time hδ_ut
    calc
      |∫ x in (0 : ℝ)..m, (u x t - u x t₀ - (t - t₀) * ut x t₀)| ≤ ε₁ * |t - t₀| * m := hmain
      _ ≤ ε₁ * |t - t₀| * (s t₀ + 1) := by gcongr; linarith
      _ = (ε / 4) * |t - t₀| := by dsimp [ε₁]; field_simp
  have hδu_mul : (2 * L + 1) * |t - t₀| < δ_u := (lt_div_iff₀' (by positivity)).mp ht_δ_u
  have hterm2 : |∫ x in m..(s t), u x t| ≤ (ε / 4) * |t - t₀| := by
    have hgap : s t - m < δ_u := by nlinarith [abs_nonneg (t - t₀)]
    have hle := abs_integral_sub_vanish_le ht_slab hm_pos hm_le_t (hu_vanish t ht_slab) hδ_u hgap
    calc
      |∫ x in m..(s t), u x t| ≤ ε₂ * (s t - m) := hle
      _ ≤ ε₂ * (2 * L * |t - t₀|) := mul_le_mul_of_nonneg_left hm_t_bound hε₂_pos.le
      _ ≤ ε₂ * ((2 * L + 1) * |t - t₀|) := by gcongr; linarith
      _ = (ε / 4) * |t - t₀| := by dsimp [ε₂]; field_simp
  have hterm3 : |∫ x in m..(s t₀), u x t₀| ≤ (ε / 4) * |t - t₀| := by
    have hgap : s t₀ - m < δ_u := by
      have h1 : L * |t - t₀| ≤ (2 * L + 1) * |t - t₀| := by nlinarith [abs_nonneg (t - t₀)]
      linarith
    have hle := abs_integral_sub_vanish_le ht₀_slab hm_pos hm_le_t₀ (hu_vanish t₀ ht₀_slab)
      hδ_u hgap
    calc
      |∫ x in m..(s t₀), u x t₀| ≤ ε₂ * (s t₀ - m) := hle
      _ ≤ ε₂ * (L * |t - t₀|) := mul_le_mul_of_nonneg_left hm_t₀_bound hε₂_pos.le
      _ ≤ ε₂ * ((2 * L + 1) * |t - t₀|) := by gcongr; linarith
      _ = (ε / 4) * |t - t₀| := by dsimp [ε₂]; field_simp
  have hterm4 : |(t - t₀) * ∫ x in m..(s t₀), ut x t₀| ≤ (ε / 4) * |t - t₀| := by
    have hnorm : ∀ x ∈ Set.uIoc m (s t₀), ‖ut x t₀‖ ≤ M_ut := fun x hx ↦ by
      rw [Set.uIoc_of_le hm_le_t₀] at hx
      rw [Real.norm_eq_abs]
      exact hut_bound (hmem_ut_t₀ x ⟨hm_pos.le.trans hx.1.le, hx.2⟩)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm_le_t₀)] at hle
    have h_lin : M_ut * L * |t - t₀| ≤ ε / 4 := by
      have hlt : |t - t₀| * (4 * (M_ut * L + 1)) < ε := (lt_div_iff₀ (by positivity)).mp ht_err
      nlinarith [abs_nonneg (t - t₀)]
    calc
      |(t - t₀) * ∫ x in m..(s t₀), ut x t₀|
        = |t - t₀| * |∫ x in m..(s t₀), ut x t₀| := abs_mul _ _
      _ ≤ |t - t₀| * (M_ut * (s t₀ - m)) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ ≤ |t - t₀| * (M_ut * (L * |t - t₀|)) := by gcongr
      _ = (M_ut * L * |t - t₀|) * |t - t₀| := by ring
      _ ≤ (ε / 4) * |t - t₀| := mul_le_mul_of_nonneg_right h_lin (abs_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, herr_eq]
  calc
    |(∫ x in (0 : ℝ)..m, (u x t - u x t₀ - (t - t₀) * ut x t₀)) +
        (∫ x in m..(s t), u x t) - (∫ x in m..(s t₀), u x t₀) -
        (t - t₀) * (∫ x in m..(s t₀), ut x t₀)|
      ≤ |∫ x in (0 : ℝ)..m, (u x t - u x t₀ - (t - t₀) * ut x t₀)| +
          |∫ x in m..(s t), u x t| + |∫ x in m..(s t₀), u x t₀| +
          |(t - t₀) * ∫ x in m..(s t₀), ut x t₀| := by
        have h1 := abs_sub
          ((∫ x in (0 : ℝ)..m, (u x t - u x t₀ - (t - t₀) * ut x t₀)) +
            (∫ x in m..(s t), u x t) - (∫ x in m..(s t₀), u x t₀))
          ((t - t₀) * ∫ x in m..(s t₀), ut x t₀)
        have h2 := abs_sub
          ((∫ x in (0 : ℝ)..m, (u x t - u x t₀ - (t - t₀) * ut x t₀)) +
            ∫ x in m..(s t), u x t)
          (∫ x in m..(s t₀), u x t₀)
        have h3 := abs_add_le
          (∫ x in (0 : ℝ)..m, (u x t - u x t₀ - (t - t₀) * ut x t₀))
          (∫ x in m..(s t), u x t)
        linarith
    _ ≤ (ε / 4) * |t - t₀| + (ε / 4) * |t - t₀| + (ε / 4) * |t - t₀| + (ε / 4) * |t - t₀| := by
        linarith
    _ = ε * |t - t₀| := by ring

/-! ### 2. Moving-boundary integrated flux identity -/

private lemma integral_neg_deriv_rightBoundary_eq_aux {s : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hs_cont : ContinuousOn s (Set.Icc 0 T)) (hs_zero : s 0 = 0)
    (hs_pos : ∀ t ∈ Set.Ioc 0 T, 0 < s t)
    (hs_diff : ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ s t)
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T))
    (hu_vanish : ∀ t ∈ Set.Icc 0 T, u (s t) t = 0)
    (hut_cont : ContinuousOn (Function.uncurry ut)
      (movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Ioc 0 T)))
    (hut_time : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → HasDerivAt (fun τ ↦ u x τ) (ut x t) t)
    (hux_cont : ∀ ⦃t⦄, t ∈ Set.Ioo 0 T →
      ContinuousOn (fun x ↦ derivWithin (fun y ↦ u y t) (Set.Icc 0 (s t)) x) (Set.Icc 0 (s t)))
    (hux_deriv : ∀ ⦃t⦄, t ∈ Set.Ioo 0 T → ∀ ⦃x⦄, x ∈ Set.Ioo 0 (s t) →
      HasDerivAt (fun y ↦ derivWithin (fun z ↦ u z t) (Set.Icc 0 (s t)) y) (ut x t) x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hint_right : IntervalIntegrable
      (fun z ↦ derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) (s z)) MeasureTheory.volume 0 t)
    (hint_left : IntervalIntegrable
      (fun z ↦ derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) 0) MeasureTheory.volume 0 t) :
    -(∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) (s z)) =
      -(∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) 0) -
        ∫ x in (0 : ℝ)..(s t), u x t := by
  let I : ℝ → ℝ := fun z ↦ ∫ x in (0 : ℝ)..(s z), u x z
  have hs_nonneg : ∀ z ∈ Set.Icc 0 T, 0 ≤ s z := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
    · exact le_of_eq hs_zero.symm
    · exact (hs_pos z ⟨hz_pos, hz.2⟩).le
  have hI_cont : ContinuousOn I (Set.Icc 0 t) :=
    (continuousOn_movingHeat_intervalIntegral hT.le hs_cont hs_nonneg hu_cont).mono
      (Set.Icc_subset_Icc_right ht.2)
  have hI_deriv : ∀ z ∈ Set.Ioo 0 t,
      HasDerivAt I (derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) (s z) -
        derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) 0) z := by
    intro z hz
    have hzT : z ∈ Set.Ioo 0 T := ⟨hz.1, hz.2.trans_le ht.2⟩
    have hz_Ioc : z ∈ Set.Ioc 0 T := ⟨hzT.1, hzT.2.le⟩
    have hδ_leib : ∃ δ > 0, Set.Icc (z - δ) (z + δ) ⊆ Set.Ioo 0 T ∧
        ContinuousOn (Function.uncurry ut)
          (movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Icc (z - δ) (z + δ))) := by
      have hz_pos : 0 < z := hzT.1
      have hTz_pos : 0 < T - z := sub_pos.mpr hzT.2
      refine ⟨min z (T - z) / 2, by positivity, ?_, ?_⟩
      · intro r hr
        have hz2 : min z (T - z) / 2 ≤ z / 2 :=
          div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
        have hTz2 : min z (T - z) / 2 ≤ (T - z) / 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
        exact ⟨by linarith [hr.1, hzT.1], by linarith [hr.2, hzT.2]⟩
      · refine hut_cont.mono (Set.inter_subset_inter_right _ (Set.prod_mono_right ?_))
        intro r hr
        have hz2 : min z (T - z) / 2 ≤ z / 2 :=
          div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
        have hTz2 : min z (T - z) / 2 ≤ (T - z) / 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
        exact ⟨by linarith [hr.1, hzT.1], by linarith [hr.2, hzT.2]⟩
    have hleib := hasDerivAt_movingHeat_intervalIntegral hzT hs_cont
      (fun τ hτ ↦ hs_pos τ ⟨hτ.1, hτ.2.le⟩) (hs_diff z hzT).hasDerivAt
      hu_cont hu_vanish hδ_leib hut_time
    have hut_int : IntervalIntegrable (fun x ↦ ut x z) MeasureTheory.volume 0 (s z) :=
      intervalIntegrable_slice_Icc hut_cont (hs_pos z hz_Ioc).le fun x hx ↦
        ⟨mem_movingHeatSlab_iff.mpr ⟨hzT.1.le, hzT.2.le, hx.1, hx.2⟩, trivial, hz_Ioc⟩
    have hftc :
        ∫ x in (0 : ℝ)..(s z), ut x z =
          derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) (s z) -
            derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hs_pos z hz_Ioc).le
        (hux_cont hzT) (fun x hx ↦ hux_deriv hzT hx) hut_int
    rwa [hftc] at hleib
  have hI_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hI_cont hI_deriv
    (hint_right.sub hint_left)
  have hI0 : I 0 = 0 := by simp [I, hs_zero]
  rw [intervalIntegral.integral_sub hint_right hint_left, hI0, sub_zero] at hI_ftc
  change (∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) (s z)) -
      (∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) 0) =
      ∫ x in (0 : ℝ)..(s t), u x t at hI_ftc
  linarith

/-- Integrated moving-boundary flux identity: for `s(0) = 0`, `s > 0` on `(0, T]`, `u(s(t), t) = 0`,
and `u_t = ∂_x(u_x) = ut` in the interior with `ut` continuous on
`movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Ioc 0 T)`, the integrated right-boundary flux equals the
integrated left-boundary flux minus the spatial integral `∫ x in (0 : ℝ)..(s t), u x t`. -/
theorem integral_neg_deriv_rightBoundary_eq {s : ℝ → ℝ} {u ut : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hs_cont : ContinuousOn s (Set.Icc 0 T)) (hs_zero : s 0 = 0)
    (hs_pos : ∀ t ∈ Set.Ioc 0 T, 0 < s t)
    (hs_diff : ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ s t)
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T))
    (hu_vanish : ∀ t ∈ Set.Icc 0 T, u (s t) t = 0)
    (hut_cont : ContinuousOn (Function.uncurry ut)
      (movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Ioc 0 T)))
    (hut_time : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → HasDerivAt (fun τ ↦ u x τ) (ut x t) t)
    (hux_cont : ∀ ⦃t⦄, t ∈ Set.Ioc 0 T →
      ContinuousOn (fun x ↦ derivWithin (fun y ↦ u y t) (Set.Icc 0 (s t)) x) (Set.Icc 0 (s t)))
    (hux_deriv : ∀ ⦃t⦄, t ∈ Set.Ioc 0 T → ∀ ⦃x⦄, x ∈ Set.Ioo 0 (s t) →
      HasDerivAt (fun y ↦ derivWithin (fun z ↦ u z t) (Set.Icc 0 (s t)) y) (ut x t) x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hint_right : IntervalIntegrable
      (fun z ↦ derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) (s z)) MeasureTheory.volume 0 t)
    (hint_left : IntervalIntegrable
      (fun z ↦ derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) 0) MeasureTheory.volume 0 t) :
    -(∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) (s z)) =
      -(∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) 0) -
        ∫ x in (0 : ℝ)..(s t), u x t :=
  integral_neg_deriv_rightBoundary_eq_aux hT hs_cont hs_zero hs_pos hs_diff hu_cont hu_vanish
    hut_cont hut_time (fun _ ht' ↦ hux_cont ⟨ht'.1, ht'.2.le⟩)
    (fun _ ht' _ hx ↦ hux_deriv ⟨ht'.1, ht'.2.le⟩ hx) ht hint_right hint_left

/-- Heat-equation specialization of `integral_neg_deriv_rightBoundary_eq` with
`ut x t = deriv (fun y ↦ deriv (fun z ↦ u z t) y) x`. -/
theorem integral_neg_deriv_rightBoundary_eq_of_heat {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hs_cont : ContinuousOn s (Set.Icc 0 T)) (hs_zero : s 0 = 0)
    (hs_pos : ∀ t ∈ Set.Ioc 0 T, 0 < s t)
    (hs_diff : ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ s t)
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T))
    (hu_vanish : ∀ t ∈ Set.Icc 0 T, u (s t) t = 0)
    (huxx_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun y ↦ deriv (fun z ↦ u z p.2) y) p.1)
      (movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Ioc 0 T)))
    (hheat : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      HasDerivAt (fun τ ↦ u x τ) (deriv (fun y ↦ deriv (fun z ↦ u z t) y) x) t)
    (hux_cont : ∀ ⦃t⦄, t ∈ Set.Ioc 0 T →
      ContinuousOn (fun x ↦ derivWithin (fun y ↦ u y t) (Set.Icc 0 (s t)) x) (Set.Icc 0 (s t)))
    (hu_c2 : ∀ ⦃x t⦄, (x, t) ∈ movingHeatTopOpen s T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hint_right : IntervalIntegrable
      (fun z ↦ derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) (s z)) MeasureTheory.volume 0 t)
    (hint_left : IntervalIntegrable
      (fun z ↦ derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) 0) MeasureTheory.volume 0 t) :
    -(∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) (s z)) =
      -(∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) 0) -
        ∫ x in (0 : ℝ)..(s t), u x t :=
  integral_neg_deriv_rightBoundary_eq hT hs_cont hs_zero hs_pos hs_diff hu_cont hu_vanish
    (huxx_cont.congr fun _ _ ↦ rfl)
    hheat hux_cont
    (fun _ ht' _ hx ↦ hasDerivAt_derivWithin_Icc_of_contDiffAt hx
      (hu_c2 (mem_movingHeatTopOpen_iff.mpr ⟨ht'.1, ht'.2, hx.1, hx.2⟩)))
    ht hint_right hint_left

/-- Heat-equation specialization of `integral_neg_deriv_rightBoundary_eq` via a continuous
extension `uxx` agreeing with `deriv (fun y ↦ deriv (fun z ↦ u z t) y) x` on `movingHeatOpen s T`,
requiring no extension of `u` outside `movingHeatSlab s T`. -/
theorem integral_neg_deriv_rightBoundary_eq_of_heat_extension {s : ℝ → ℝ} {u uxx : ℝ → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T) (hs_cont : ContinuousOn s (Set.Icc 0 T)) (hs_zero : s 0 = 0)
    (hs_pos : ∀ t ∈ Set.Ioc 0 T, 0 < s t)
    (hs_diff : ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ s t)
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T))
    (hu_vanish : ∀ t ∈ Set.Icc 0 T, u (s t) t = 0)
    (huxx_cont : ContinuousOn (Function.uncurry uxx)
      (movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Ioc 0 T)))
    (huxx_eq : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      uxx x t = deriv (fun y ↦ deriv (fun z ↦ u z t) y) x)
    (hheat : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      HasDerivAt (fun τ ↦ u x τ) (deriv (fun y ↦ deriv (fun z ↦ u z t) y) x) t)
    (hux_cont : ∀ ⦃t⦄, t ∈ Set.Ioo 0 T →
      ContinuousOn (fun x ↦ derivWithin (fun y ↦ u y t) (Set.Icc 0 (s t)) x) (Set.Icc 0 (s t)))
    (hu_c2 : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hint_right : IntervalIntegrable
      (fun z ↦ derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) (s z)) MeasureTheory.volume 0 t)
    (hint_left : IntervalIntegrable
      (fun z ↦ derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) 0) MeasureTheory.volume 0 t) :
    -(∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) (s z)) =
      -(∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ u y z) (Set.Icc 0 (s z)) 0) -
        ∫ x in (0 : ℝ)..(s t), u x t :=
  integral_neg_deriv_rightBoundary_eq_aux hT hs_cont hs_zero hs_pos hs_diff hu_cont hu_vanish
    huxx_cont
    (fun x t hxt ↦ (huxx_eq hxt).symm ▸ hheat hxt)
    hux_cont
    (fun t' ht' x hx ↦ by
      have hxt : (x, t') ∈ movingHeatOpen s T :=
        mem_movingHeatOpen_iff.mpr ⟨ht'.1, ht'.2, hx.1, hx.2⟩
      rw [huxx_eq hxt]
      exact hasDerivAt_derivWithin_Icc_of_contDiffAt hx (hu_c2 hxt))
    ht hint_right hint_left

/-! ### 3. Concrete exact-Stefan witness -/

/-- Concrete active witness for `integral_neg_deriv_rightBoundary_eq_of_heat` on the exact Stefan
profile `u(x, t) = exp (t - x) - 1`, `s(t) = t`, `T = 1`. Both sides of the flux identity hold
for every `t ∈ [0, 1]` and evaluate explicitly at `t = 1`. -/
theorem fluxIdentity_exactStefan_witness :
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (t - x) - 1
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      -(∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ u y z) (Set.Icc 0 z) z) =
        -(∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ u y z) (Set.Icc 0 z) 0) -
          ∫ x in (0 : ℝ)..t, u x t) ∧
    -(∫ z in (0 : ℝ)..(1 : ℝ), derivWithin (fun y ↦ u y z) (Set.Icc 0 z) z) = 1 ∧
    -(∫ z in (0 : ℝ)..(1 : ℝ), derivWithin (fun y ↦ u y z) (Set.Icc 0 z) 0) = Real.exp 1 - 1 ∧
    ∫ x in (0 : ℝ)..(1 : ℝ), u x 1 = Real.exp 1 - 2 := by
  intro u
  have hderiv_u : ∀ (x z : ℝ), HasDerivAt (fun y ↦ u y z) (-Real.exp (z - x)) x := by
    intro x z
    have hsub : HasDerivAt (fun y ↦ z - y) (-1) x := by
      simpa using (hasDerivAt_const x z).fun_sub (hasDerivAt_id x)
    simpa [u] using (hsub.exp.sub_const (1 : ℝ))
  have hderivWithin_eq : ∀ {z y : ℝ}, 0 < z → y ∈ Set.Icc 0 z →
      derivWithin (fun w ↦ u w z) (Set.Icc 0 z) y = -Real.exp (z - y) := by
    intro z y hz hy
    have hud := uniqueDiffOn_Icc hz y hy
    exact (hderiv_u y z).hasDerivWithinAt.derivWithin hud
  have hux_cont_Icc : ∀ ⦃z : ℝ⦄, 0 < z →
      ContinuousOn (fun x ↦ derivWithin (fun y ↦ u y z) (Set.Icc 0 z) x) (Set.Icc 0 z) := by
    intro z hz
    have hcongr : Set.EqOn (fun x ↦ derivWithin (fun y ↦ u y z) (Set.Icc 0 z) x)
        (fun x ↦ -Real.exp (z - x)) (Set.Icc 0 z) :=
      fun x hx ↦ hderivWithin_eq hz hx
    exact (Continuous.continuousOn (by fun_prop)).congr hcongr
  have huxx_eq : ∀ (x z : ℝ), deriv (fun y ↦ deriv (fun w ↦ u w z) y) x = Real.exp (z - x) := by
    intro x z
    have hfun : (fun y ↦ deriv (fun w ↦ u w z) y) = fun y ↦ -Real.exp (z - y) :=
      funext fun y ↦ (hderiv_u y z).deriv
    rw [hfun]
    have hsub : HasDerivAt (fun y ↦ z - y) (-1) x := by
      simpa using (hasDerivAt_const x z).fun_sub (hasDerivAt_id x)
    simpa using (hsub.exp.fun_neg).deriv
  have hint_right : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun z ↦ derivWithin (fun y ↦ u y z) (Set.Icc 0 z) z)
        MeasureTheory.volume 0 t := by
    intro t ht
    refine ((continuousOn_const (c := (-1 : ℝ))).intervalIntegrable_of_Icc ht.1).congr
      fun z hz ↦ ?_
    rw [Set.uIoc_of_le ht.1] at hz
    simpa using (hderivWithin_eq hz.1 ⟨hz.1.le, le_rfl⟩).symm
  have hint_left : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun z ↦ derivWithin (fun y ↦ u y z) (Set.Icc 0 z) 0)
        MeasureTheory.volume 0 t := by
    intro t ht
    have hcont : ContinuousOn (fun z ↦ -Real.exp z) (Set.Icc 0 t) := by fun_prop
    refine (hcont.intervalIntegrable_of_Icc ht.1).congr fun z hz ↦ ?_
    rw [Set.uIoc_of_le ht.1] at hz
    simpa using (hderivWithin_eq hz.1 ⟨le_rfl, hz.1.le⟩).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    refine integral_neg_deriv_rightBoundary_eq_of_heat (s := id) (u := u) (T := 1)
      zero_lt_one continuous_id.continuousOn rfl (fun _ hz ↦ hz.1)
      (fun _ _ ↦ differentiableAt_id)
      (by
        change ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (p.2 - p.1) - 1) _
        fun_prop)
      (fun z _ ↦ by simp [u])
      (by
        have hfun : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ deriv (fun w ↦ u w p.2) y) p.1) =
            fun p ↦ Real.exp (p.2 - p.1) := by
          ext p
          exact huxx_eq p.1 p.2
        rw [hfun]
        fun_prop)
      (fun x z _ ↦ by
        rw [huxx_eq x z]
        have hsub : HasDerivAt (fun τ ↦ τ - x) 1 z := by
          simpa using (hasDerivAt_id z).sub_const x
        simpa [u] using (hsub.exp.sub_const (1 : ℝ)))
      (fun z hz ↦ hux_cont_Icc hz.1)
      (fun x z _ ↦ by
        have hcont : ContDiff ℝ 2 (fun y ↦ u y z) := by
          dsimp [u]
          fun_prop
        exact hcont.contDiffAt)
      ht (hint_right t ht) (hint_left t ht)
  · have heq : ∫ z in (0 : ℝ)..(1 : ℝ), derivWithin (fun y ↦ u y z) (Set.Icc 0 z) z =
        ∫ z in (0 : ℝ)..(1 : ℝ), (-1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun z hz ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at hz
      simpa using hderivWithin_eq hz.1 ⟨hz.1.le, le_rfl⟩
    rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num
  · have heq : ∫ z in (0 : ℝ)..(1 : ℝ), derivWithin (fun y ↦ u y z) (Set.Icc 0 z) 0 =
        ∫ z in (0 : ℝ)..(1 : ℝ), (-Real.exp z) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun z hz ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at hz
      simpa using hderivWithin_eq hz.1 ⟨le_rfl, hz.1.le⟩
    have hint_exp : IntervalIntegrable Real.exp MeasureTheory.volume 0 1 :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hexp_int : ∫ z in (0 : ℝ)..(1 : ℝ), Real.exp z = Real.exp 1 - 1 := by
      simpa [Real.exp_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_exp x) hint_exp
    rw [heq, intervalIntegral.integral_neg, hexp_int]
    ring
  · have hderiv_prim : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y ↦ -Real.exp (1 - y) - y) (u x 1) x := by
      intro x _
      have h1 : HasDerivAt (fun y ↦ -Real.exp (1 - y)) (Real.exp (1 - x)) x := by
        have hsub : HasDerivAt (fun y ↦ 1 - y) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
        simpa using hsub.exp.fun_neg
      simpa [u] using h1.fun_sub (hasDerivAt_id x)
    have hint_u : IntervalIntegrable (fun x ↦ u x 1) MeasureTheory.volume 0 1 :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prim hint_u]
    simp only [sub_self, Real.exp_zero, sub_zero]
    ring

end MovingBoundaryHeat
