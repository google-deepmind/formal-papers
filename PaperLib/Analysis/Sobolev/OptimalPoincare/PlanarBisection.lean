/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import TauCeti.Analysis.Convex.LogConcave

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Planar Bisection and Strip-Width Bounds for Bounded Convex Domains

This module establishes the planar simultaneous area-and-mean bisection theorem, the planar
strip-width bound from area, and their iterated dyadic partition used in the Payne–Weinberger and
Acosta–Durán optimal Poincaré inequalities on convex domains, proved in Lean with standard axioms.

## Main declarations

* `MeasureTheory.exists_planar_bisection_area_and_integral`: simultaneous area-and-mean bisection
  of a nonempty bounded convex open planar set by a straight line.
* `MeasureTheory.exists_planar_strip_width_le_sqrt_two_mul_area`: planar strip-width bound
  `|⟪z - z₀, e₂⟫| ≤ √(2 * Area(G))` along a unit direction `e₂` for a nonempty bounded convex open
  planar set `G`.
* `MeasureTheory.exists_planar_bisection_iterated`: `k`-fold dyadic bisection partitioning a planar
  convex open domain into `2 ^ k` congruent-area convex open pieces of zero integral.

## References

* William Ford, *Quantitative Stability, Coercivity and Uniqueness of Optimal Transport Plans*,
  arXiv:2609.35574 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter Metric TopologicalSpace Module TauCeti
open scoped ENNReal Topology RealInnerProductSpace

namespace MeasureTheory

/-- Unit vector `(cos θ, sin θ)` in the Euclidean plane `ℝ²`. -/
private noncomputable def planarUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private theorem norm_planarUnitVec (θ : ℝ) : ‖planarUnitVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [planarUnitVec, Real.cos_sq_add_sin_sq]

private theorem planarUnitVec_ne_zero (θ : ℝ) : planarUnitVec θ ≠ 0 := by
  intro h
  have hn := norm_planarUnitVec θ
  simp [h] at hn

private theorem continuous_planarUnitVec : Continuous planarUnitVec := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa [planarUnitVec] using Real.continuous_cos
  · simpa [planarUnitVec] using Real.continuous_sin

private theorem planarUnitVec_add_pi (θ : ℝ) :
    planarUnitVec (θ + Real.pi) = -planarUnitVec θ := by
  ext i
  fin_cases i <;> simp [planarUnitVec, Real.cos_add_pi, Real.sin_add_pi]

private theorem planarUnitVec_pi : planarUnitVec Real.pi = -planarUnitVec 0 := by
  simpa only [zero_add] using planarUnitVec_add_pi 0

private theorem isOpen_sep_inner_lt {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsOpen D)
    (ν : EuclideanSpace ℝ (Fin 2)) (c : ℝ) : IsOpen {z ∈ D | ⟪z, ν⟫ < c} := by
  convert hD.inter (isOpen_lt (f := fun z ↦ ⟪z, ν⟫) (g := fun _ ↦ c)
    (by fun_prop) continuous_const) using 1
  ext z
  rfl

private theorem isOpen_sep_inner_gt {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsOpen D)
    (ν : EuclideanSpace ℝ (Fin 2)) (c : ℝ) : IsOpen {z ∈ D | c < ⟪z, ν⟫} := by
  convert hD.inter (isOpen_lt (f := fun _ ↦ c) (g := fun z ↦ ⟪z, ν⟫)
    continuous_const (by fun_prop)) using 1
  ext z
  rfl

private theorem convex_sep_inner_lt {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : Convex ℝ D)
    (ν : EuclideanSpace ℝ (Fin 2)) (c : ℝ) : Convex ℝ {z ∈ D | ⟪z, ν⟫ < c} := by
  intro x hx y hy a b ha hb hab
  refine ⟨hD hx.1 hy.1 ha hb hab, ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]
    exact hy.2
  · have h1 : a * ⟪x, ν⟫ < a * c := mul_lt_mul_of_pos_left hx.2 ha_pos
    have h2 : b * ⟪y, ν⟫ ≤ b * c := mul_le_mul_of_nonneg_left hy.2.le hb
    have hac : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

private theorem convex_sep_inner_gt {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : Convex ℝ D)
    (ν : EuclideanSpace ℝ (Fin 2)) (c : ℝ) : Convex ℝ {z ∈ D | c < ⟪z, ν⟫} := by
  intro x hx y hy a b ha hb hab
  refine ⟨hD hx.1 hy.1 ha hb hab, ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]
    exact hy.2
  · have h1 : a * c < a * ⟪x, ν⟫ := mul_lt_mul_of_pos_left hx.2 ha_pos
    have h2 : b * c ≤ b * ⟪y, ν⟫ := mul_le_mul_of_nonneg_left hy.2.le hb
    have hac : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

/-- Joint continuity of `(θ, α) ↦ ∫ z in {z ∈ D | ⟪z, e(θ)⟫ < α}, h z` on `ℝ × ℝ` for `h`
integrable on `D`. -/
private theorem continuous_setIntegral_planar_lt {D : Set (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : IntegrableOn h D volume) :
    Continuous fun p : ℝ × ℝ ↦ ∫ z in {z ∈ D | ⟪z, planarUnitVec p.1⟫ < p.2}, h z := by
  let S : ℝ × ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun p ↦ {z | ⟪z, planarUnitVec p.1⟫ < p.2}
  have hS_open : ∀ p, IsOpen (S p) := fun p ↦
    isOpen_lt (f := fun z ↦ ⟪z, planarUnitVec p.1⟫) (g := fun _ ↦ p.2)
      (by fun_prop) continuous_const
  have heq : ∀ p : ℝ × ℝ,
      (∫ z in {z ∈ D | ⟪z, planarUnitVec p.1⟫ < p.2}, h z) =
        ∫ z in D, (S p).indicator h z := fun p ↦ by
    rw [setIntegral_indicator (hS_open p).measurableSet]
    exact congrArg (fun T ↦ ∫ z in T, h z) (by ext z; simp [S, and_comm])
  simp_rw [heq]
  refine continuous_iff_seqContinuous.2 fun u p hup ↦ ?_
  refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖h z‖)
    (fun n ↦ hh.aestronglyMeasurable.indicator (hS_open (u n)).measurableSet)
    hh.norm
    (fun n ↦ ae_of_all _ fun z ↦ by by_cases hz : z ∈ S (u n) <;> simp [hz]) ?_
  have hline : volume {z : EuclideanSpace ℝ (Fin 2) | ⟪z, planarUnitVec p.1⟫ = p.2} = 0 :=
    Measure.addHaar_setOf_inner_eq volume (planarUnitVec_ne_zero p.1) p.2
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 hline)] with z hz
  have h1 : Tendsto (fun n ↦ ⟪z, planarUnitVec (u n).1⟫) atTop (𝓝 ⟪z, planarUnitVec p.1⟫) :=
    ((continuous_const.inner (continuous_planarUnitVec.comp continuous_fst)).tendsto p).comp hup
  have h2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hup
  rcases lt_or_gt_of_ne (by simpa using hz) with hlt | hgt
  · have hev : ∀ᶠ n in atTop, z ∈ S (u n) := (tendsto_order.1 (h1.sub h2)).2 0 (sub_neg.2 hlt)
      |>.mono fun n hn ↦ sub_neg.1 hn
    refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
    simp [S, hlt, hn]
  · have hev : ∀ᶠ n in atTop, z ∉ S (u n) := (tendsto_order.1 (h1.sub h2)).1 0 (sub_pos.2 hgt)
      |>.mono fun n hn hmem ↦ not_lt_of_ge (sub_nonneg.1 hn.le) hmem
    refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
    have hnot : z ∉ S p := not_lt_of_ge hgt.le
    simp [hnot, hn]

/-- Joint continuity of `(θ, α) ↦ ∫ z in {z ∈ D | α < ⟪z, e(θ)⟫}, h z` on `ℝ × ℝ` for `h`
integrable on `D`. -/
private theorem continuous_setIntegral_planar_gt {D : Set (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : IntegrableOn h D volume) :
    Continuous fun p : ℝ × ℝ ↦ ∫ z in {z ∈ D | p.2 < ⟪z, planarUnitVec p.1⟫}, h z := by
  have hcont := (continuous_setIntegral_planar_lt hh).comp
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 + Real.pi, -p.2))
  refine hcont.congr fun p ↦ congrArg (fun T ↦ ∫ z in T, h z) ?_
  ext z
  simp [planarUnitVec_add_pi]

/-- **Planar open convex simultaneous area-and-mean bisection.** Let `D ⊂ ℝ²` be a nonempty bounded
convex open set and let `F : ℝ² → ℝ` be Lebesgue integrable on `D` with `∫ z in D, F z = 0`. Then
there exist a unit vector `ν ∈ ℝ²` (`‖ν‖ = 1`) and a threshold `c ∈ ℝ` such that the disjoint
convex open half-domains `D⁺ = {z ∈ D | c < ⟪z, ν⟫}` and `D⁻ = {z ∈ D | ⟪z, ν⟫ < c}` satisfy
`volume (D \ (D⁺ ∪ D⁻)) = 0`, `volume.real D⁺ = volume.real D / 2`,
`volume.real D⁻ = volume.real D / 2`, `∫ z in D⁺, F z = 0`, and `∫ z in D⁻, F z = 0`. -/
theorem exists_planar_bisection_area_and_integral
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD_conv : Convex ℝ D) (hD_open : IsOpen D)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF_int : IntegrableOn F D volume)
    (hF_zero : ∫ z in D, F z = 0) :
    ∃ (ν : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      ‖ν‖ = 1 ∧
      volume (D \ ({z ∈ D | c < ⟪z, ν⟫} ∪ {z ∈ D | ⟪z, ν⟫ < c})) = 0 ∧
      volume.real {z ∈ D | c < ⟪z, ν⟫} = volume.real D / 2 ∧
      volume.real {z ∈ D | ⟪z, ν⟫ < c} = volume.real D / 2 ∧
      (∫ z in {z ∈ D | c < ⟪z, ν⟫}, F z = 0) ∧
      (∫ z in {z ∈ D | ⟪z, ν⟫ < c}, F z = 0) := by
  have hD_fin : volume D ≠ ⊤ := hD_bdd.measure_lt_top.ne
  have hD_pos : 0 < volume.real D :=
    ENNReal.toReal_pos (hD_open.measure_pos volume hD_ne).ne' hD_fin
  obtain ⟨r₀, hr₀⟩ := hD_bdd.subset_ball 0
  let R : ℝ := max r₀ 1
  have hR_pos : 0 < R := lt_max_of_lt_right zero_lt_one
  have hD_ball : ∀ z ∈ D, ‖z‖ < R := fun z hz ↦
    (mem_ball_zero_iff.1 (hr₀ hz)).trans_le (le_max_left r₀ 1)
  have hinner_bd : ∀ θ : ℝ, ∀ z ∈ D, -R < ⟪z, planarUnitVec θ⟫ ∧ ⟪z, planarUnitVec θ⟫ < R :=
    fun θ z hz ↦ by
      have habs : |⟪z, planarUnitVec θ⟫| < R := by
        calc |⟪z, planarUnitVec θ⟫| ≤ ‖z‖ * ‖planarUnitVec θ‖ := abs_real_inner_le_norm _ _
          _ = ‖z‖ := by rw [norm_planarUnitVec, mul_one]
          _ < R := hD_ball z hz
      exact abs_lt.1 habs
  -- Cumulative slice-area function `Φ (θ, α) = volume.real {z ∈ D | ⟪z, e(θ)⟫ < α}`.
  let Φ : ℝ × ℝ → ℝ := fun p ↦ volume.real {z ∈ D | ⟪z, planarUnitVec p.1⟫ < p.2}
  have hΦ_eq_int : ∀ p : ℝ × ℝ,
      Φ p = ∫ _ in {z ∈ D | ⟪z, planarUnitVec p.1⟫ < p.2}, (1 : ℝ) := fun p ↦ by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  have hΦ_cont : Continuous Φ :=
    (continuous_setIntegral_planar_lt (integrableOn_const hD_fin)).congr
      fun p ↦ (hΦ_eq_int p).symm
  have hΦ_bot : ∀ θ : ℝ, Φ (θ, -R) = 0 := fun θ ↦ by
    have hemp : {z ∈ D | ⟪z, planarUnitVec θ⟫ < -R} = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦ not_lt_of_ge (hinner_bd θ z hz.1).1.le hz.2
    dsimp [Φ]
    rw [hemp, measureReal_empty]
  have hΦ_top : ∀ θ : ℝ, Φ (θ, R) = volume.real D := fun θ ↦ by
    have huniv : {z ∈ D | ⟪z, planarUnitVec θ⟫ < R} = D :=
      ext fun z ↦ ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, (hinner_bd θ z hz).2⟩⟩
    dsimp [Φ]
    rw [huniv]
  -- Uniqueness of the half-area threshold `α` for each fixed `θ`.
  have hΦ_uniq : ∀ θ α₁ α₂ : ℝ,
      Φ (θ, α₁) = volume.real D / 2 → Φ (θ, α₂) = volume.real D / 2 → α₁ = α₂ := by
    have hlt_imp : ∀ θ β₁ β₂ : ℝ, β₁ < β₂ →
        Φ (θ, β₁) = volume.real D / 2 → Φ (θ, β₂) = volume.real D / 2 → False := by
      intro θ β₁ β₂ hβ h1 h2
      have hne1 : {z ∈ D | ⟪z, planarUnitVec θ⟫ < β₁}.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have h0 : Φ (θ, β₁) = 0 := by dsimp [Φ]; rw [hemp, measureReal_empty]
        linarith
      have hne2 : ∃ z₂ ∈ D, β₂ ≤ ⟪z₂, planarUnitVec θ⟫ := by
        by_contra hall
        push Not at hall
        have heqD : {z ∈ D | ⟪z, planarUnitVec θ⟫ < β₂} = D :=
          ext fun z ↦ ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, hall z hz⟩⟩
        have hfull : Φ (θ, β₂) = volume.real D := by dsimp [Φ]; rw [heqD]
        linarith
      obtain ⟨z₁, hz₁D, hz₁⟩ := hne1
      obtain ⟨z₂, hz₂D, hz₂⟩ := hne2
      let m : ℝ := (β₁ + β₂) / 2
      have hm1 : β₁ < m := by dsimp [m]; linarith
      have hm2 : m < β₂ := by dsimp [m]; linarith
      have hdenom : 0 < ⟪z₂, planarUnitVec θ⟫ - ⟪z₁, planarUnitVec θ⟫ := by linarith
      let t : ℝ := (m - ⟪z₁, planarUnitVec θ⟫) /
        (⟪z₂, planarUnitVec θ⟫ - ⟪z₁, planarUnitVec θ⟫)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hdenom.le
      have ht1 : 0 ≤ 1 - t := by
        dsimp [t]
        rw [sub_nonneg, div_le_one hdenom]
        linarith
      let w : EuclideanSpace ℝ (Fin 2) := (1 - t) • z₁ + t • z₂
      have hwD : w ∈ D := hD_conv hz₁D hz₂D ht1 ht0 (by ring)
      have hw_in : ⟪w, planarUnitVec θ⟫ = m := by
        simp only [w, inner_add_left, real_inner_smul_left]
        dsimp [t]
        field_simp [hdenom.ne']
        ring
      let S₁ := {z ∈ D | ⟪z, planarUnitVec θ⟫ < β₁}
      let S₂ := {z ∈ D | ⟪z, planarUnitVec θ⟫ < β₂}
      let Slab := {z ∈ D | β₁ < ⟪z, planarUnitVec θ⟫ ∧ ⟪z, planarUnitVec θ⟫ < β₂}
      have hSlab_eq : Slab = {z ∈ D | β₁ < ⟪z, planarUnitVec θ⟫} ∩
          {z ∈ D | ⟪z, planarUnitVec θ⟫ < β₂} := by
        ext z; simp [Slab, and_left_comm, and_assoc]
      have hSlab_open : IsOpen Slab := by
        rw [hSlab_eq]
        exact (isOpen_sep_inner_gt hD_open _ _).inter (isOpen_sep_inner_lt hD_open _ _)
      have hSlab_pos : 0 < volume.real Slab :=
        ENNReal.toReal_pos
          (hSlab_open.measure_pos volume ⟨w, hwD, hw_in ▸ hm1, hw_in ▸ hm2⟩).ne'
          (ne_top_of_le_ne_top hD_fin (measure_mono fun z hz ↦ hz.1))
      have hdisj : Disjoint S₁ Slab :=
        disjoint_left.2 fun z hzA hzB ↦ not_lt_of_ge hzB.2.1.le hzA.2
      have hsub : S₁ ∪ Slab ⊆ S₂ := by
        rintro z (hz | hz)
        · exact ⟨hz.1, hz.2.trans hβ⟩
        · exact ⟨hz.1, hz.2.2⟩
      have hS₂_fin : volume S₂ ≠ ⊤ := ne_top_of_le_ne_top hD_fin (measure_mono fun z hz ↦ hz.1)
      have hsum_le : volume.real S₁ + volume.real Slab ≤ volume.real S₂ := by
        rw [← measureReal_union hdisj hSlab_open.measurableSet
          (ne_top_of_le_ne_top hS₂_fin (measure_mono (subset_union_left.trans hsub)))
          (ne_top_of_le_ne_top hS₂_fin (measure_mono (subset_union_right.trans hsub)))]
        exact measureReal_mono hsub hS₂_fin
      change Φ (θ, β₁) + volume.real Slab ≤ Φ (θ, β₂) at hsum_le
      linarith
    intro θ α₁ α₂ h1 h2
    rcases lt_trichotomy α₁ α₂ with hlt | heq | hgt
    · exact (hlt_imp θ α₁ α₂ hlt h1 h2).elim
    · exact heq
    · exact (hlt_imp θ α₂ α₁ hgt h2 h1).elim
  -- Existence of `c θ ∈ [-R, R]` via 1D IVT for each `θ`.
  have hex_c : ∀ θ : ℝ, ∃ α ∈ Icc (-R) R, Φ (θ, α) = volume.real D / 2 := fun θ ↦ by
    have hcont_θ : ContinuousOn (fun α ↦ Φ (θ, α)) (Icc (-R) R) :=
      (hΦ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hmem : volume.real D / 2 ∈ Icc (Φ (θ, -R)) (Φ (θ, R)) := by
      rw [hΦ_bot θ, hΦ_top θ]
      exact ⟨by linarith, by linarith⟩
    exact intermediate_value_Icc (by linarith) hcont_θ hmem
  choose c hc_mem hc_eq using hex_c
  -- Continuity of `c : ℝ → ℝ` by compactness of `[-R, R]` and uniqueness.
  have hc_cont : Continuous c := by
    rw [continuous_iff_seqContinuous]
    intro θs θ hθs
    by_contra hnot
    rw [Filter.tendsto_iff_forall_eventually_mem] at hnot
    push Not at hnot
    obtain ⟨V, hV_nhds, hfreq⟩ := hnot
    obtain ⟨φ, hφ_mono, hφ_out⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨c_star, _, ψ, hψ_mono, hψ_lim⟩ :=
      isCompact_Icc.tendsto_subseq fun k ↦ hc_mem (θs (φ k))
    have hθ_sub : Tendsto (fun m ↦ θs (φ (ψ m))) atTop (𝓝 θ) :=
      hθs.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    have hΦ_lim : Tendsto (fun m ↦ Φ (θs (φ (ψ m)), c (θs (φ (ψ m))))) atTop
        (𝓝 (Φ (θ, c_star))) :=
      (hΦ_cont.tendsto (θ, c_star)).comp (hθ_sub.prodMk_nhds hψ_lim)
    have hΦ_const : Tendsto (fun m ↦ Φ (θs (φ (ψ m)), c (θs (φ (ψ m))))) atTop
        (𝓝 (volume.real D / 2)) := by
      simp_rw [hc_eq]
      exact tendsto_const_nhds
    have hΦ_star : Φ (θ, c_star) = volume.real D / 2 := tendsto_nhds_unique hΦ_lim hΦ_const
    have hc_star : c_star = c θ := hΦ_uniq θ c_star (c θ) hΦ_star (hc_eq θ)
    rw [hc_star] at hψ_lim
    obtain ⟨m, hm⟩ := (hψ_lim.eventually hV_nhds).exists
    exact hφ_out (ψ m) hm
  -- Partition of `D` up to the null line `{z | ⟪z, ν⟫ = α}` for any unit vector `ν`.
  have hpart_null : ∀ (ν : EuclideanSpace ℝ (Fin 2)) (α : ℝ), ‖ν‖ = 1 →
      volume (D \ ({z ∈ D | α < ⟪z, ν⟫} ∪ {z ∈ D | ⟪z, ν⟫ < α})) = 0 := by
    intro ν α hν
    have hν0 : ν ≠ 0 := by intro h0; simp [h0] at hν
    refine measure_mono_null (fun z hz ↦ ?_) (Measure.addHaar_setOf_inner_eq volume hν0 α)
    exact le_antisymm (not_lt.1 fun h ↦ hz.2 (Or.inl ⟨hz.1, h⟩))
      (not_lt.1 fun h ↦ hz.2 (Or.inr ⟨hz.1, h⟩))
  have hae_part : ∀ θ : ℝ,
      ({z ∈ D | c θ < ⟪z, planarUnitVec θ⟫} ∪ {z ∈ D | ⟪z, planarUnitVec θ⟫ < c θ} :
        Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] D := fun θ ↦
    ae_eq_set.2 ⟨measure_mono_null (fun z hz ↦ by
      rcases hz.1 with h | h <;> exact hz.2 h.1) measure_empty,
      hpart_null (planarUnitVec θ) (c θ) (norm_planarUnitVec θ)⟩
  have hdisj_part : ∀ θ : ℝ,
      Disjoint {z ∈ D | c θ < ⟪z, planarUnitVec θ⟫} {z ∈ D | ⟪z, planarUnitVec θ⟫ < c θ} :=
    fun _ ↦ disjoint_left.2 fun _ hz1 hz2 ↦ (hz2.2.trans hz1.2).false
  have hpart_area : ∀ θ : ℝ,
      volume.real {z ∈ D | c θ < ⟪z, planarUnitVec θ⟫} = volume.real D / 2 := fun θ ↦ by
    have hvol_eq : volume.real D = volume.real {z ∈ D | c θ < ⟪z, planarUnitVec θ⟫} +
        volume.real {z ∈ D | ⟪z, planarUnitVec θ⟫ < c θ} := by
      rw [← measureReal_congr (hae_part θ),
        measureReal_union (hdisj_part θ) (isOpen_sep_inner_lt hD_open _ _).measurableSet
          (ne_top_of_le_ne_top hD_fin (measure_mono fun _ hz ↦ hz.1))
          (ne_top_of_le_ne_top hD_fin (measure_mono fun _ hz ↦ hz.1))]
    have hneg_eq : volume.real {z ∈ D | ⟪z, planarUnitVec θ⟫ < c θ} = volume.real D / 2 := hc_eq θ
    linarith
  -- Mean integral `ψ θ = ∫ z in D⁺(θ), F z` is continuous and satisfies `ψ 0 + ψ π = 0`.
  let ψ : ℝ → ℝ := fun θ ↦ ∫ z in {z ∈ D | c θ < ⟪z, planarUnitVec θ⟫}, F z
  have hψ_cont : Continuous ψ :=
    (continuous_setIntegral_planar_gt hF_int).comp (continuous_id.prodMk hc_cont)
  have hc_pi : c Real.pi = -c 0 := by
    apply hΦ_uniq Real.pi (c Real.pi) (-c 0) (hc_eq Real.pi)
    have hset : {z ∈ D | ⟪z, planarUnitVec Real.pi⟫ < -c 0} =
        {z ∈ D | c 0 < ⟪z, planarUnitVec 0⟫} := by
      ext z; simp [planarUnitVec_pi, inner_neg_right, neg_lt_neg_iff]
    simpa [Φ, hset] using hpart_area 0
  have hDpos_pi : {z ∈ D | c Real.pi < ⟪z, planarUnitVec Real.pi⟫} =
      {z ∈ D | ⟪z, planarUnitVec 0⟫ < c 0} := by
    ext z; simp [hc_pi, planarUnitVec_pi, inner_neg_right, neg_lt_neg_iff]
  have hsum_int : ∀ θ : ℝ,
      (∫ z in {z ∈ D | c θ < ⟪z, planarUnitVec θ⟫}, F z) +
        (∫ z in {z ∈ D | ⟪z, planarUnitVec θ⟫ < c θ}, F z) = ∫ z in D, F z := fun θ ↦ by
    rw [← setIntegral_union (hdisj_part θ) (isOpen_sep_inner_lt hD_open _ _).measurableSet
      (hF_int.mono_set fun _ hz ↦ hz.1) (hF_int.mono_set fun _ hz ↦ hz.1),
      setIntegral_congr_set (hae_part θ)]
  have hψ_anti : ψ 0 + ψ Real.pi = 0 := by
    dsimp [ψ]
    rw [hDpos_pi, hsum_int 0, hF_zero]
  obtain ⟨θ₀, _, hψ₀⟩ : ∃ θ₀ ∈ Icc 0 Real.pi, ψ θ₀ = 0 := by
    rcases le_total (ψ 0) 0 with hle | hge
    · exact intermediate_value_Icc Real.pi_nonneg hψ_cont.continuousOn ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' Real.pi_nonneg hψ_cont.continuousOn ⟨by linarith, hge⟩
  refine ⟨planarUnitVec θ₀, c θ₀, norm_planarUnitVec θ₀,
    hpart_null (planarUnitVec θ₀) (c θ₀) (norm_planarUnitVec θ₀),
    hpart_area θ₀, hc_eq θ₀, hψ₀, ?_⟩
  have htot := hsum_int θ₀
  rw [hF_zero] at htot
  change ψ θ₀ + ∫ z in {z ∈ D | ⟪z, planarUnitVec θ₀⟫ < c θ₀}, F z = 0 at htot
  linarith

/-- Volume of the open standard triangle `{(s, t) ∈ ℝ² | 0 < s, 0 < t, s + t < 1}` is `1 / 2`. -/
private theorem volume_openUnitTriangle :
    volume {u : EuclideanSpace ℝ (Fin 2) | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1} = 1 / 2 := by
  let T₁ : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}
  let T₂ : Set (ℝ × ℝ) := {q | q.1 < 1 ∧ q.2 < 1 ∧ 1 < q.1 + q.2}
  let Q : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hT₂_m : MeasurableSet T₂ := by
    have heq : T₂ = ({q : ℝ × ℝ | q.1 < 1} ∩ {q : ℝ × ℝ | q.2 < 1}) ∩
        {q : ℝ × ℝ | 1 < q.1 + q.2} := by ext q; simp [T₂, and_assoc]
    rw [heq]
    exact ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)).inter
      (isOpen_lt (f := fun _ ↦ (1 : ℝ)) (g := fun q : ℝ × ℝ ↦ q.1 + q.2)
        continuous_const (by fun_prop)) |>.measurableSet
  have hsymm_mp : MeasurePreserving (fun q : ℝ × ℝ ↦ (1 - q.1, 1 - q.2)) volume volume := by
    have hneg : MeasurePreserving (fun t : ℝ ↦ -t) volume volume := by
      refine ⟨measurable_neg, ?_⟩
      ext s hs
      rw [Measure.map_apply measurable_neg hs]
      have hpre : Neg.neg ⁻¹' s = (LinearMap.lsmul ℝ ℝ (-1 : ℝ)) '' s := by
        ext x
        simp only [mem_preimage, mem_image, LinearMap.lsmul_apply, smul_eq_mul, neg_one_mul]
        exact ⟨fun hx ↦ ⟨-x, hx, by ring⟩, fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, neg_neg]; exact hy⟩
      rw [hpre, Measure.addHaar_image_linearMap]
      simp
    have h1 : MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume := by
      convert hneg.comp (measurePreserving_add_left volume (-1 : ℝ)) using 1
      ext t; simp; ring
    rw [Measure.volume_eq_prod]
    exact h1.prod h1
  have hpre : (fun q : ℝ × ℝ ↦ (1 - q.1, 1 - q.2)) ⁻¹' T₂ = T₁ := by
    ext ⟨x, y⟩
    simp only [T₁, T₂, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  have hT_eq : volume T₁ = volume T₂ := by
    rw [← hpre, hsymm_mp.measure_preimage hT₂_m.nullMeasurableSet]
  have hdiag_null : volume {q : ℝ × ℝ | q.1 + q.2 = 1} = 0 := by
    have hclosed : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 = 1} :=
      (isClosed_eq (f := fun q : ℝ × ℝ ↦ q.1 + q.2) (g := fun _ ↦ (1 : ℝ))
        (by fun_prop) continuous_const).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply hclosed]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hclosed) |>.2
      (ae_of_all _ fun x ↦ ?_)
    have hsing : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 + q.2 = 1} = {1 - x} := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    simp [hsing]
  have hdisj : Disjoint T₁ T₂ :=
    disjoint_left.2 fun q h1 h2 ↦ (h1.2.2.trans h2.2.2).false
  have hae : (T₁ ∪ T₂ : Set (ℝ × ℝ)) =ᵐ[volume] Q := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun q hq ↦ ?_) measure_empty,
      measure_mono_null (fun q hq ↦ ?_) hdiag_null⟩
    · rcases hq.1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact hq.2 ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
      · exact hq.2 ⟨⟨by linarith, h1⟩, ⟨by linarith, h2⟩⟩
    · simp only [Q, T₁, T₂, Set.mem_sdiff, mem_prod, mem_Ioo, mem_union, mem_ofPred_eq,
        not_or] at hq ⊢
      have hle : 1 ≤ q.1 + q.2 := not_lt.1 fun hlt ↦ hq.2.1 ⟨hq.1.1.1, hq.1.2.1, hlt⟩
      have hge : q.1 + q.2 ≤ 1 := not_lt.1 fun hgt ↦ hq.2.2 ⟨hq.1.1.2, hq.1.2.2, hgt⟩
      exact le_antisymm hge hle
  have hQ_vol : volume Q = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp [Real.volume_Ioo]
  have h2T₁ : 2 * volume T₁ = 1 := by
    calc 2 * volume T₁ = volume T₁ + volume T₁ := two_mul _
      _ = volume T₁ + volume T₂ := by rw [hT_eq]
      _ = volume (T₁ ∪ T₂) := (measure_union hdisj hT₂_m).symm
      _ = volume Q := measure_congr hae
      _ = 1 := hQ_vol
  have hT₁_half : volume T₁ = 1 / 2 :=
    (ENNReal.eq_div_iff (by norm_num) (by norm_num)).2 (by simpa [mul_comm] using h2T₁)
  let e : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hpre_e : e ⁻¹' {u : EuclideanSpace ℝ (Fin 2) | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1} = T₁ := by
    ext ⟨s, t⟩
    simp [e, T₁, MeasurableEquiv.finTwoArrow]
  have hΔ_open : IsOpen {u : EuclideanSpace ℝ (Fin 2) | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1} := by
    have heq : {u : EuclideanSpace ℝ (Fin 2) | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1} =
        ({u | 0 < u 0} ∩ {u | 0 < u 1}) ∩ {u | u 0 + u 1 < 1} := by
      ext u; simp [and_assoc]
    rw [heq]
    exact ((isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)).inter
      (isOpen_lt (f := fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 + u 1) (g := fun _ ↦ (1 : ℝ))
        (by fun_prop) continuous_const)
  rw [← he_mp.measure_preimage hΔ_open.measurableSet.nullMeasurableSet, hpre_e, hT₁_half]

/-- **Planar strip-width bound from area.** For every nonempty bounded convex open set `G ⊂ ℝ²`,
there exist a unit vector `e₂ ∈ ℝ²` (`‖e₂‖ = 1`) and a base point `z₀ ∈ G` such that
`|⟪z - z₀, e₂⟫| ≤ √(2 * volume.real G)` for all `z ∈ G`. -/
theorem exists_planar_strip_width_le_sqrt_two_mul_area
    {G : Set (EuclideanSpace ℝ (Fin 2))} (hG_ne : G.Nonempty) (hG_bdd : Bornology.IsBounded G)
    (hG_conv : Convex ℝ G) :
    ∃ (e₂ : EuclideanSpace ℝ (Fin 2)), ‖e₂‖ = 1 ∧
      ∃ z₀ ∈ G, ∀ z ∈ G, |⟪z - z₀, e₂⟫| ≤ Real.sqrt (2 * volume.real G) := by
  let η : ℝ := Real.sqrt (2 * volume.real G)
  have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
  have hη_sq : η ^ 2 = 2 * volume.real G := Real.sq_sqrt (by positivity)
  have hG_fin : volume G ≠ ⊤ := hG_bdd.measure_lt_top.ne
  by_cases hsmall : ∀ p ∈ G, ∀ q ∈ G, ‖q - p‖ ≤ η
  · obtain ⟨z₀, hz₀⟩ := hG_ne
    refine ⟨planarUnitVec 0, norm_planarUnitVec 0, z₀, hz₀, fun z hz ↦ ?_⟩
    calc |⟪z - z₀, planarUnitVec 0⟫|
        ≤ ‖z - z₀‖ * ‖planarUnitVec 0‖ := abs_real_inner_le_norm _ _
      _ = ‖z - z₀‖ := by rw [norm_planarUnitVec 0, mul_one]
      _ ≤ η := hsmall z₀ hz₀ z hz
  · push Not at hsmall
    obtain ⟨p, hp, q, hq, hd⟩ := hsmall
    set d : ℝ := ‖q - p‖
    have hd_pos : 0 < d := hη_nn.trans_lt hd
    let v : EuclideanSpace ℝ (Fin 2) := q - p
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-d⁻¹ * v 1, d⁻¹ * v 0]
    have he₂_norm : ‖e₂‖ = 1 := by
      have hv_sq : v 0 ^ 2 + v 1 ^ 2 = d ^ 2 := by
        have hn := EuclideanSpace.norm_sq_eq v
        rw [Fin.sum_univ_two] at hn
        simpa [d, v] using hn.symm
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      simp only [e₂, Real.norm_eq_abs, sq_abs]
      calc (-d⁻¹ * v 1) ^ 2 + (d⁻¹ * v 0) ^ 2
          = d⁻¹ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by ring
        _ = d⁻¹ ^ 2 * d ^ 2 := by rw [hv_sq]
        _ = 1 := by field_simp [hd_pos.ne']
    refine ⟨e₂, he₂_norm, p, hp, fun z hz ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin 2) := z - p
    -- Map `A : u ↦ u 0 • (q - p) + u 1 • (z - p)` sends the open unit triangle into `G - p`.
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj 0).toLinearMap.smulRight v +
        (EuclideanSpace.proj 1).toLinearMap.smulRight w
    let Δ : Set (EuclideanSpace ℝ (Fin 2)) := {u | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1}
    have hsub : (fun x ↦ p + x) '' (A '' Δ) ⊆ G := by
      rintro _ ⟨_, ⟨u, ⟨hu0, hu1, hu12⟩, rfl⟩, rfl⟩
      have hsum_pos : 0 < u 0 + u 1 := add_pos hu0 hu1
      let q_mid : EuclideanSpace ℝ (Fin 2) :=
        (u 0 / (u 0 + u 1)) • q + (u 1 / (u 0 + u 1)) • z
      have hmid_G : q_mid ∈ G := hG_conv hq hz (by positivity) (by positivity) (by
        field_simp [hsum_pos.ne'])
      have hcomb : p + A u = (1 - (u 0 + u 1)) • p + (u 0 + u 1) • q_mid := by
        ext i
        simp only [A, q_mid, v, w, EuclideanSpace.proj, LinearMap.add_apply,
          LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, PiLp.proj_apply,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hsum_pos.ne']
        ring
      change p + A u ∈ G
      rw [hcomb]
      exact hG_conv hp hmid_G (by linarith) hsum_pos.le (by ring)
    -- Determinant of `A` equals `d * ⟪z - p, e₂⟫`.
    let b₂ := PiLp.basisFun 2 ℝ (Fin 2)
    have hdet : LinearMap.det A = d * ⟪w, e₂⟫ := by
      rw [← LinearMap.det_toMatrix b₂, Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix b₂ b₂ A 0 0 = v 0 := by
        simp [LinearMap.toMatrix_apply, b₂, A, EuclideanSpace.proj]
      have h01 : LinearMap.toMatrix b₂ b₂ A 0 1 = w 0 := by
        simp [LinearMap.toMatrix_apply, b₂, A, EuclideanSpace.proj]
      have h10 : LinearMap.toMatrix b₂ b₂ A 1 0 = v 1 := by
        simp [LinearMap.toMatrix_apply, b₂, A, EuclideanSpace.proj]
      have h11 : LinearMap.toMatrix b₂ b₂ A 1 1 = w 1 := by
        simp [LinearMap.toMatrix_apply, b₂, A, EuclideanSpace.proj]
      rw [h00, h01, h10, h11, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
      field_simp [hd_pos.ne']
      ring
    have hvol_tri : volume ((fun x ↦ p + x) '' (A '' Δ)) =
        ENNReal.ofReal (d * |⟪w, e₂⟫|) * (1 / 2) := by
      set T := A '' Δ
      have htrans : (fun x ↦ p + x) '' T = (fun x ↦ x + -p) ⁻¹' T := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          change (p + y) + -p ∈ T
          simpa using hy
        · intro hx
          exact ⟨x + -p, hx, by abel_nf⟩
      rw [htrans, measure_preimage_add_right, Measure.addHaar_image_linearMap volume A Δ,
        volume_openUnitTriangle, hdet, abs_mul, abs_of_pos hd_pos]
    have hvol_le : volume ((fun x ↦ p + x) '' (A '' Δ)) ≤ volume G := measure_mono hsub
    rw [hvol_tri] at hvol_le
    have hLHS_fin : ENNReal.ofReal (d * |⟪w, e₂⟫|) * (1 / 2) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
    have htr := (ENNReal.toReal_le_toReal hLHS_fin hG_fin).2 hvol_le
    have hLHS_real : (ENNReal.ofReal (d * |⟪w, e₂⟫|) * (1 / 2)).toReal =
        d * |⟪w, e₂⟫| / 2 := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      norm_num
      ring
    rw [hLHS_real, ← measureReal_def] at htr
    have hmul_le : d * |⟪w, e₂⟫| ≤ d * η := by
      calc d * |⟪w, e₂⟫| ≤ 2 * volume.real G := by linarith
        _ = η ^ 2 := hη_sq.symm
        _ = η * η := sq η
        _ ≤ d * η := mul_le_mul_of_nonneg_right hd.le hη_nn
    exact le_of_mul_le_mul_left hmul_le hd_pos

/-- Iterating simultaneous area-and-mean bisection `k` times partitions `D` up to measure zero into
`2 ^ k` pairwise disjoint nonempty convex open pieces of area `Area(D) / 2 ^ k` on each of which
`F` has integral zero. -/
theorem exists_planar_bisection_iterated
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD_conv : Convex ℝ D) (hD_open : IsOpen D)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF_int : IntegrableOn F D volume)
    (hF_zero : ∫ z in D, F z = 0) (k : ℕ) :
    ∃ piece : (Fin k → Bool) → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ σ, piece σ ⊆ D) ∧
      (∀ σ, (piece σ).Nonempty) ∧
      (∀ σ, Convex ℝ (piece σ)) ∧
      (∀ σ, IsOpen (piece σ)) ∧
      Pairwise (fun σ₁ σ₂ ↦ Disjoint (piece σ₁) (piece σ₂)) ∧
      volume (D \ ⋃ σ, piece σ) = 0 ∧
      (∀ σ, volume.real (piece σ) = volume.real D / 2 ^ k) ∧
      (∀ σ, ∫ z in piece σ, F z = 0) := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ D, fun _ ↦ Subset.rfl, fun _ ↦ hD_ne, fun _ ↦ hD_conv, fun _ ↦ hD_open,
      fun σ₁ σ₂ hne ↦ (hne (Subsingleton.elim σ₁ σ₂)).elim, ?_, fun _ ↦ by simp,
      fun _ ↦ hF_zero⟩
    have hunion : (⋃ _ : Fin 0 → Bool, D) = D := iUnion_const D
    simp [hunion]
  | succ k ih =>
    obtain ⟨piece, hsub, hne, hconv, hopen, hdisj, hnull, harea, hint0⟩ := ih
    have hstep : ∀ τ : Fin k → Bool,
        ∃ (Dpos Dneg : Set (EuclideanSpace ℝ (Fin 2))),
          Dpos ⊆ piece τ ∧ Dneg ⊆ piece τ ∧
          Convex ℝ Dpos ∧ Convex ℝ Dneg ∧
          IsOpen Dpos ∧ IsOpen Dneg ∧
          Disjoint Dpos Dneg ∧
          volume (piece τ \ (Dpos ∪ Dneg)) = 0 ∧
          volume.real Dpos = volume.real (piece τ) / 2 ∧
          volume.real Dneg = volume.real (piece τ) / 2 ∧
          (∫ z in Dpos, F z = 0) ∧ (∫ z in Dneg, F z = 0) := fun τ ↦ by
      obtain ⟨ν, c, _, hnull_τ, ha_pos, ha_neg, hi_pos, hi_neg⟩ :=
        exists_planar_bisection_area_and_integral (hne τ) (hD_bdd.subset (hsub τ))
          (hconv τ) (hopen τ) (hF_int.mono_set (hsub τ)) (hint0 τ)
      refine ⟨{z ∈ piece τ | c < ⟪z, ν⟫}, {z ∈ piece τ | ⟪z, ν⟫ < c},
        fun _ hz ↦ hz.1, fun _ hz ↦ hz.1,
        convex_sep_inner_gt (hconv τ) ν c,
        convex_sep_inner_lt (hconv τ) ν c,
        isOpen_sep_inner_gt (hopen τ) ν c,
        isOpen_sep_inner_lt (hopen τ) ν c,
        disjoint_left.2 fun z h1 h2 ↦ (h2.2.trans h1.2).false,
        hnull_τ, ha_pos, ha_neg, hi_pos, hi_neg⟩
    choose Dpos Dneg hpos_sub hneg_sub hpos_conv hneg_conv hpos_open hneg_open
      hpn_disj hpn_null hpos_area hneg_area hpos_int hneg_int using hstep
    have hD_pos : 0 < volume.real D :=
      ENNReal.toReal_pos (hD_open.measure_pos volume hD_ne).ne' hD_bdd.measure_lt_top.ne
    let piece' : (Fin (k + 1) → Bool) → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun σ ↦ cond (σ 0) (Dpos (Fin.tail σ)) (Dneg (Fin.tail σ))
    have hsub' : ∀ σ, piece' σ ⊆ D := fun σ ↦ by
      dsimp [piece']
      cases σ 0
      · exact (hneg_sub _).trans (hsub _)
      · exact (hpos_sub _).trans (hsub _)
    have harea' : ∀ σ, volume.real (piece' σ) = volume.real D / 2 ^ (k + 1) := fun σ ↦ by
      dsimp [piece']
      cases σ 0
      · rw [Bool.cond_false, hneg_area, harea, div_div, pow_succ]
      · rw [Bool.cond_true, hpos_area, harea, div_div, pow_succ]
    have hne' : ∀ σ, (piece' σ).Nonempty := fun σ ↦ by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have h0 : volume.real (piece' σ) = 0 := by simp [hemp]
      have hpos : 0 < volume.real D / 2 ^ (k + 1) := by positivity
      linarith [harea' σ]
    refine ⟨piece', hsub', hne',
      fun σ ↦ by dsimp [piece']; cases σ 0 <;> simp [hpos_conv, hneg_conv],
      fun σ ↦ by dsimp [piece']; cases σ 0 <;> simp [hpos_open, hneg_open],
      ?_, ?_, harea',
      fun σ ↦ by dsimp [piece']; cases σ 0 <;> simp [hpos_int, hneg_int]⟩
    · intro σ₁ σ₂ hne_σ
      by_cases htail : Fin.tail σ₁ = Fin.tail σ₂
      · have h0_ne : σ₁ 0 ≠ σ₂ 0 := fun h0 ↦
          hne_σ (by rw [← Fin.cons_self_tail σ₁, ← Fin.cons_self_tail σ₂, h0, htail])
        dsimp [piece']
        rw [htail]
        cases h1 : σ₁ 0 <;> cases h2 : σ₂ 0
        · exact (h0_ne (h1.trans h2.symm)).elim
        · exact (hpn_disj _).symm
        · exact hpn_disj _
        · exact (h0_ne (h1.trans h2.symm)).elim
      · have hd := hdisj htail
        have hs1 : piece' σ₁ ⊆ piece (Fin.tail σ₁) := by
          dsimp [piece']; cases σ₁ 0 <;> simp [hpos_sub, hneg_sub]
        have hs2 : piece' σ₂ ⊆ piece (Fin.tail σ₂) := by
          dsimp [piece']; cases σ₂ 0 <;> simp [hpos_sub, hneg_sub]
        exact hd.mono hs1 hs2
    · refine measure_mono_null (s := D \ ⋃ σ, piece' σ)
        (t := (D \ ⋃ τ, piece τ) ∪ ⋃ τ, piece τ \ (Dpos τ ∪ Dneg τ)) (fun z hz ↦ ?_) ?_
      · by_cases hz_in : z ∈ ⋃ τ, piece τ
        · obtain ⟨τ, hτ⟩ := mem_iUnion.1 hz_in
          refine Or.inr (mem_iUnion.2 ⟨τ, hτ, fun hpn ↦ hz.2 ?_⟩)
          rcases hpn with hp | hn
          · exact mem_iUnion.2 ⟨Fin.cons true τ, by simpa [piece'] using hp⟩
          · exact mem_iUnion.2 ⟨Fin.cons false τ, by simpa [piece'] using hn⟩
        · exact Or.inl ⟨hz.1, hz_in⟩
      · exact measure_union_null hnull (measure_iUnion_null hpn_null)

end MeasureTheory
