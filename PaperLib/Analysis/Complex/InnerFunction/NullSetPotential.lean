/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Basic

/-!
# Atomic Poisson Potentials Diverging Uniformly on Null Sets of the Unit Circle

This module establishes two foundational results in classical complex analysis on the unit circle
$\mathbb{T}$ (`Circle`) equipped with normalized arc-length measure `Complex.unitCircleMeasure`:

1. `PaperLib.Complex.exists_isClosed_isOpen_of_fsigma_gdelta_null`: every $F_\sigma \cap G_\delta$
   null subset $E \subseteq \mathbb{T}$ admits a closed exhaustion $E = \bigcup_n F_n$ by null sets,
   an antitone open neighborhood basis $E = \bigcap_n U_n$, and positive separation radii
   $\delta_n > 0$ between $F_n$ and $U_n^c$.
2. `PaperLib.Complex.exists_atomic_poisson_tendsto_atTop_uniform_of_isCompact_null`: every nonempty
   closed null subset $F \subseteq \mathbb{T}$ supports a discrete probability-bounded mass
   distribution $\sum_j m_j \delta_{\xi_j}$ ($\xi_j \in F$, $\sum_j m_j \le 1$) whose Poisson
   integral diverges to $+\infty$ uniformly on $F$ as the radial parameter $r \to 1^-$.

All results are proved under standard Lean axioms with zero external assumptions.

## Main declarations

- `PaperLib.Complex.exists_isClosed_isOpen_of_fsigma_gdelta_null`
- `PaperLib.Complex.exists_atomic_poisson_tendsto_atTop_uniform_of_isCompact_null`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology Complex
open scoped Real ENNReal

namespace PaperLib.Complex

/-! ### Part 1: Closed Exhaustion and Open Separation for Null $F_\sigma \cap G_\delta$ Sets -/

/-- Every $F_\sigma \cap G_\delta$ null subset of the unit circle admits a closed null exhaustion
`F`, a decreasing open intersection `U`, and positive Euclidean distances `δ n` separating `F n`
from `(U n)ᶜ`. -/
theorem exists_isClosed_isOpen_of_fsigma_gdelta_null {E : Set Circle}
    (hE_null : unitCircleMeasure (((↑) : Circle → ℂ) '' E) = 0)
    (hE_fsigma : PaperLib.Descriptive.IsBoldfaceSigma0 2 E) (hE_gdelta : IsGδ E) :
    ∃ (F U : ℕ → Set Circle) (δ : ℕ → ℝ),
      (∀ n, IsClosed (F n)) ∧ E = ⋃ n, F n ∧
      (∀ n, unitCircleMeasure (((↑) : Circle → ℂ) '' F n) = 0) ∧
      (∀ n, IsOpen (U n)) ∧ Antitone U ∧ E = ⋂ n, U n ∧
      (∀ n, 0 < δ n) ∧
      ∀ n, ∀ ξ ∈ F n, ∀ ζ ∉ U n, δ n ≤ ‖(ξ : ℂ) - (ζ : ℂ)‖ := by
  obtain ⟨F, hF_closed, hE_F⟩ :=
    PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hE_fsigma
  have hF_null : ∀ n, unitCircleMeasure (((↑) : Circle → ℂ) '' F n) = 0 := fun n ↦
    measure_mono_null (image_mono (hE_F.symm ▸ subset_iUnion F n)) hE_null
  have hE_pi2 : PaperLib.Descriptive.IsBoldfacePi0 2 E :=
    PaperLib.Descriptive.isBoldfacePi0_two_iff_isGδ.mpr hE_gdelta
  obtain ⟨V, hV_s1, hE_V⟩ := PaperLib.Descriptive.isBoldfacePi0_add_two_iff.mp hE_pi2
  have hV_open : ∀ k, IsOpen (V k) := fun k ↦
    PaperLib.Descriptive.isBoldfaceSigma0_one_iff.mp (hV_s1 k)
  let U : ℕ → Set Circle := fun n ↦ ⋂ k ≤ n, V k
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    (Set.finite_le_nat n).isOpen_biInter fun k _ ↦ hV_open k
  have hU_anti : Antitone U := fun m n hmn x hx ↦
    mem_iInter₂.mpr fun k hkm ↦ mem_iInter₂.mp hx k (hkm.trans hmn)
  have hE_U : E = ⋂ n, U n := by
    ext x
    simp only [hE_V, U, mem_iInter]
    exact ⟨fun h _ k _ ↦ h k, fun h k ↦ h k k le_rfl⟩
  have hδ_ex : ∀ n, ∃ d > 0, ∀ ξ ∈ F n, ∀ ζ ∉ U n, d ≤ ‖(ξ : ℂ) - (ζ : ℂ)‖ := by
    intro n
    by_cases hne : (F n ×ˢ (U n)ᶜ).Nonempty
    · have hK : IsCompact (F n ×ˢ (U n)ᶜ) :=
        (hF_closed n).isCompact.prod (hU_open n).isClosed_compl.isCompact
      let g : Circle × Circle → ℝ := fun p ↦ ‖(p.1 : ℂ) - (p.2 : ℂ)‖
      have hg : Continuous g := by
        refine continuous_norm.comp ?_
        exact (continuous_subtypeVal.comp continuous_fst).sub
          (continuous_subtypeVal.comp continuous_snd)
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK.exists_isMinOn hne hg.continuousOn
      have hsub : F n ⊆ U n := by
        intro ξ hξ
        have hξE : ξ ∈ E := hE_F.symm ▸ mem_iUnion.mpr ⟨n, hξ⟩
        exact mem_iInter.mp (hE_U ▸ hξE) n
      have hne_pt : (p₀.1 : ℂ) ≠ (p₀.2 : ℂ) := by
        intro heq
        exact hp₀_mem.2 (Subtype.ext heq ▸ hsub hp₀_mem.1)
      refine ⟨g p₀, norm_sub_pos_iff.mpr hne_pt, fun ξ hξ ζ hζ ↦ ?_⟩
      exact hp₀_min (show (ξ, ζ) ∈ F n ×ˢ (U n)ᶜ from ⟨hξ, hζ⟩)
    · refine ⟨1, zero_lt_one, fun ξ hξ ζ hζ ↦ ?_⟩
      exact absurd ⟨(ξ, ζ), ⟨hξ, hζ⟩⟩ hne
  choose δ hδ_pos hδ_le using hδ_ex
  exact ⟨F, U, δ, hF_closed, hE_F, hF_null, hU_open, hU_anti, hE_U, hδ_pos, hδ_le⟩

/-! ### Part 2: Uniformly Divergent Atomic Poisson Potentials on Compact Null Sets -/

section AtomicPoisson

private lemma unitCircleMeasure_unitCircleSet : unitCircleMeasure unitCircleSet = 1 := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hc : unitCircleMeasure unitCircleSetᶜ = 0 := ae_iff.mp ae_mem_unitCircleSet
  have h1 : unitCircleMeasure unitCircleSet + unitCircleMeasure unitCircleSetᶜ = 1 := by
    rw [measure_add_measure_compl measurableSet_unitCircleSet, measure_univ]
  simpa [hc] using h1

private lemma exists_not_mem_of_unitCircleMeasure_eq_zero {F : Set Circle}
    (hF_null : unitCircleMeasure (((↑) : Circle → ℂ) '' F) = 0) : ∃ ζ₀ : Circle, ζ₀ ∉ F := by
  by_contra h
  push Not at h
  have himg : ((↑) : Circle → ℂ) '' F = unitCircleSet := by
    ext z
    simp only [mem_unitCircleSet_iff]
    constructor
    · rintro ⟨ζ, _, rfl⟩; exact Circle.norm_coe ζ
    · intro hz
      exact ⟨⟨z, mem_sphere_zero_iff_norm.mpr hz⟩, h _, rfl⟩
  rw [himg, unitCircleMeasure_unitCircleSet] at hF_null
  exact one_ne_zero hF_null

private lemma norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖exp (I * (a : ℂ)) - exp (I * (b : ℂ))‖ ≤ |a - b| := by
  have h1 : exp (I * (a : ℂ)) - exp (I * (b : ℂ)) =
      exp (I * (b : ℂ)) * (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← exp_add]
    congr 2; push_cast; ring
  rw [h1, norm_mul, show ‖exp (I * (b : ℂ))‖ = 1 by rw [mul_comm]; exact norm_exp_ofReal_mul_I b,
    one_mul]
  set u := a - b
  have hsq : ‖exp (I * (u : ℂ)) - 1‖ ^ 2 = (2 * Real.sin (u / 2)) ^ 2 := by
    rw [mul_comm I (u : ℂ), exp_mul_I, ← Complex.normSq_eq_norm_sq]
    have hre : (Complex.cos u + Complex.sin u * I - 1).re = Real.cos u - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos u + Complex.sin u * I - 1).im = Real.sin u := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.normSq_apply, hre, him]
    have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul' (u / 2)
      rw [show 2 * (u / 2) = u by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (u / 2)
      linarith
    have hsin : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
      have := Real.sin_two_mul (u / 2)
      rwa [show 2 * (u / 2) = u by ring] at this
    have hsc := Real.sin_sq_add_cos_sq (u / 2)
    rw [hcos, hsin]
    linear_combination 4 * Real.sin (u / 2) ^ 2 * hsc
  have habs : ‖exp (I * (u : ℂ)) - 1‖ = |2 * Real.sin (u / 2)| := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
  rw [habs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  calc
    2 * |Real.sin (u / 2)| ≤ 2 * |u / 2| :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (by positivity)
    _ = |u| := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]; ring

private def arcParam (θ₀ t : ℝ) : Circle := Circle.exp (θ₀ + 2 * π * t)

private lemma coe_arcParam (θ₀ t : ℝ) :
    ((arcParam θ₀ t : Circle) : ℂ) = unitCircleParam (θ₀ + 2 * π * t) := by
  rw [arcParam, Circle.coe_exp, unitCircleParam_def, mul_comm]

private lemma continuous_arcParam (θ₀ : ℝ) : Continuous (arcParam θ₀) := by
  unfold arcParam
  fun_prop

private lemma arcParam_zero (θ₀ : ℝ) : arcParam θ₀ 0 = Circle.exp θ₀ := by
  simp [arcParam]

private lemma arcParam_one (θ₀ : ℝ) : arcParam θ₀ 1 = Circle.exp θ₀ := by
  apply Subtype.ext
  rw [coe_arcParam, Circle.coe_exp, unitCircleParam_def, mul_one]
  rw [show I * ((θ₀ + 2 * π : ℝ) : ℂ) = (θ₀ : ℂ) * I + 2 * π * I by push_cast; ring,
    exp_add, exp_two_pi_mul_I, mul_one]

private lemma norm_arcParam_sub_le (θ₀ s t : ℝ) :
    ‖(arcParam θ₀ s : ℂ) - (arcParam θ₀ t : ℂ)‖ ≤ 2 * π * |s - t| := by
  rw [coe_arcParam, coe_arcParam, unitCircleParam_def, unitCircleParam_def]
  calc
    ‖exp (I * ((θ₀ + 2 * π * s : ℝ) : ℂ)) - exp (I * ((θ₀ + 2 * π * t : ℝ) : ℂ))‖
      ≤ |(θ₀ + 2 * π * s) - (θ₀ + 2 * π * t)| := norm_exp_I_mul_sub_le _ _
    _ = 2 * π * |s - t| := by
      rw [show (θ₀ + 2 * π * s) - (θ₀ + 2 * π * t) = 2 * π * (s - t) by ring,
        abs_mul, abs_of_pos Real.two_pi_pos]

private lemma exists_arcParam_eq_of_ne {ζ₀ ζ : Circle} (hζ : ζ ≠ ζ₀) :
    ∃ t ∈ Ioo (0 : ℝ) 1, arcParam (arg (ζ₀ : ℂ)) t = ζ := by
  set θ₀ := arg (ζ₀ : ℂ)
  have hζ₀ : ((Circle.exp θ₀ : Circle) : ℂ) = (ζ₀ : ℂ) := by
    rw [Circle.coe_exp]
    have h := Complex.norm_mul_exp_arg_mul_I (ζ₀ : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  set w : ℂ := (ζ : ℂ) / (ζ₀ : ℂ)
  have hw_norm : ‖w‖ = 1 := by simp [w, Circle.norm_coe]
  have hw_ne1 : w ≠ 1 := by
    intro hw1
    have hζ₀_ne : (ζ₀ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ₀
    exact hζ (Subtype.ext ((div_eq_one_iff_eq hζ₀_ne).mp hw1))
  have harg_ne : arg w ≠ 0 := by
    intro h0
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul, h0, Complex.ofReal_zero, zero_mul, exp_zero] at h
    exact hw_ne1 h.symm
  set φ : ℝ := if 0 < arg w then arg w else arg w + 2 * π
  have hφ_mem : φ ∈ Ioo 0 (2 * π) := by
    have hle := Complex.arg_le_pi w
    have hlt := Complex.neg_pi_lt_arg w
    by_cases hp : 0 < arg w
    · simp only [φ, hp, ↓reduceIte]; exact ⟨hp, by linarith [Real.pi_pos]⟩
    · simp only [φ, hp, ↓reduceIte]
      have hneg : arg w < 0 := lt_of_le_of_ne (not_lt.mp hp) harg_ne
      exact ⟨by linarith, by linarith⟩
  have hexp_φ : exp ((φ : ℂ) * I) = w := by
    have hw_eq : exp ((arg w : ℂ) * I) = w := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      rwa [hw_norm, Complex.ofReal_one, one_mul] at h
    by_cases hp : 0 < arg w
    · simp only [φ, hp, ↓reduceIte]; exact hw_eq
    · simp only [φ, hp, ↓reduceIte]
      rw [show ((arg w + 2 * π : ℝ) : ℂ) * I = (arg w : ℂ) * I + 2 * π * I by push_cast; ring,
        exp_add, exp_two_pi_mul_I, mul_one, hw_eq]
  refine ⟨φ / (2 * π), ⟨div_pos hφ_mem.1 Real.two_pi_pos,
    (div_lt_one Real.two_pi_pos).mpr hφ_mem.2⟩, ?_⟩
  apply Subtype.ext
  rw [coe_arcParam, unitCircleParam_def,
    mul_div_cancel₀ φ Real.two_pi_pos.ne',
    show I * ((θ₀ + φ : ℝ) : ℂ) = (θ₀ : ℂ) * I + (φ : ℂ) * I by push_cast; ring,
    exp_add, ← Circle.coe_exp, hζ₀, hexp_φ]
  exact mul_div_cancel₀ (ζ : ℂ) (Circle.coe_ne_zero ζ₀)

private lemma volume_preimage_unitCircleParam_eq_zero {S : Set ℂ}
    (hS_meas : MeasurableSet S) (hS_null : unitCircleMeasure S = 0) :
    volume (unitCircleParam ⁻¹' S) = 0 := by
  have hIoc : volume (unitCircleParam ⁻¹' S ∩ Ioc 0 (2 * π)) = 0 := by
    rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_unitCircleParam hS_meas,
      Measure.restrict_apply (measurable_unitCircleParam hS_meas)] at hS_null
    have hne : ENNReal.ofReal (2 * π)⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'
    exact (mul_eq_zero.mp hS_null).resolve_left hne
  have hper : ∀ (k : ℤ) (x : ℝ), unitCircleParam (x + k * (2 * π)) = unitCircleParam x := by
    intro k x
    rw [unitCircleParam_def, unitCircleParam_def,
      show I * ((x + (k : ℝ) * (2 * π) : ℝ) : ℂ) =
        I * (x : ℂ) + (k : ℂ) * (2 * π * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hcov : unitCircleParam ⁻¹' S =
      ⋃ k : ℤ, (unitCircleParam ⁻¹' S ∩ Ioc ((k : ℝ) * (2 * π)) (((k : ℝ) + 1) * (2 * π))) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Ioc]
    constructor
    · intro hx
      refine ⟨⌈x / (2 * π)⌉ - 1, hx, ?_, ?_⟩
      · have hlt : (⌈x / (2 * π)⌉ - 1 : ℝ) < x / (2 * π) := by
          have := Int.ceil_lt_add_one (x / (2 * π))
          linarith
        have := (mul_lt_mul_iff_left₀ Real.two_pi_pos).mpr hlt
        rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at this
        push_cast; linarith
      · have hle : x / (2 * π) ≤ (⌈x / (2 * π)⌉ : ℝ) := Int.le_ceil _
        have := (mul_le_mul_iff_left₀ Real.two_pi_pos).mpr hle
        rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at this
        push_cast; linarith
    · rintro ⟨_, hx, _⟩; exact hx
  rw [hcov]
  refine measure_iUnion_null fun k ↦ ?_
  have hpre : (fun x : ℝ ↦ x + (k : ℝ) * (2 * π)) ⁻¹'
      (unitCircleParam ⁻¹' S ∩ Ioc ((k : ℝ) * (2 * π)) (((k : ℝ) + 1) * (2 * π))) =
      unitCircleParam ⁻¹' S ∩ Ioc 0 (2 * π) := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_Ioc, hper k x]
    constructor
    · rintro ⟨hx, h1, h2⟩; exact ⟨hx, by linarith, by linarith⟩
    · rintro ⟨hx, h1, h2⟩; exact ⟨hx, by linarith, by linarith⟩
  rw [← measure_preimage_add_right volume ((k : ℝ) * (2 * π)), hpre, hIoc]

private lemma volume_pullback_eq_zero {F : Set Circle} (hF_closed : IsClosed F)
    (hF_null : unitCircleMeasure (((↑) : Circle → ℂ) '' F) = 0) (θ₀ : ℝ) :
    volume (Ioo (0 : ℝ) 1 ∩ (arcParam θ₀) ⁻¹' F) = 0 := by
  set S : Set ℂ := ((↑) : Circle → ℂ) '' F
  have hS_meas : MeasurableSet S :=
    (hF_closed.isCompact.image continuous_subtypeVal).isClosed.measurableSet
  have hA0 : volume (unitCircleParam ⁻¹' S) = 0 :=
    volume_preimage_unitCircleParam_eq_zero hS_meas hF_null
  have hsub : Ioo (0 : ℝ) 1 ∩ (arcParam θ₀) ⁻¹' F ⊆
      (fun t : ℝ ↦ θ₀ + 2 * π * t) ⁻¹' (unitCircleParam ⁻¹' S) := by
    intro t ht
    change unitCircleParam (θ₀ + 2 * π * t) ∈ S
    rw [← coe_arcParam]
    exact ⟨arcParam θ₀ t, ht.2, rfl⟩
  refine measure_mono_null hsub ?_
  have hcomp : (fun t : ℝ ↦ θ₀ + 2 * π * t) ⁻¹' (unitCircleParam ⁻¹' S) =
      (fun t : ℝ ↦ 2 * π * t) ⁻¹' ((fun u : ℝ ↦ θ₀ + u) ⁻¹' (unitCircleParam ⁻¹' S)) := rfl
  rw [hcomp, Real.volume_preimage_mul_left Real.two_pi_pos.ne',
    measure_preimage_add volume θ₀, hA0, mul_zero]

private lemma exists_atomic_poisson_of_finite {F : Set Circle}
    (hF_fin : F.Finite) (hF_ne : F.Nonempty) :
    ∃ (ξ : ℕ → Circle) (m : ℕ → ℝ),
      (∀ j, ξ j ∈ F) ∧ (∀ j, 0 ≤ m j) ∧ Summable m ∧ (∑' j, m j ≤ 1) ∧
      ∀ M : ℝ, ∃ R ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ico R 1, ∀ ζ ∈ F,
        M ≤ ∑' j, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) := by
  let s : Finset Circle := hF_fin.toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨ζ, hζ⟩ := hF_ne
    exact ⟨ζ, hF_fin.mem_toFinset.mpr hζ⟩
  let N : ℕ := s.card
  have hN_pos : 0 < N := Finset.card_pos.mpr hs_ne
  let e : Fin N ≃ {x // x ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let ζ₀ : Circle := hF_ne.some
  have hζ₀ : ζ₀ ∈ F := hF_ne.some_mem
  let ξ : ℕ → Circle := fun j ↦ if h : j < N then (e ⟨j, h⟩).val else ζ₀
  let m : ℕ → ℝ := fun j ↦ if j < N then (1 : ℝ) / (N : ℝ) else 0
  have hξ_mem : ∀ j, ξ j ∈ F := fun j ↦ by
    dsimp [ξ]
    split_ifs with h
    · exact hF_fin.mem_toFinset.mp (e ⟨j, h⟩).property
    · exact hζ₀
  have hm_nonneg : ∀ j, 0 ≤ m j := fun j ↦ by
    dsimp [m]; split_ifs <;> positivity
  have hm_sum : Summable m := by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
    simp only [Finset.mem_range, not_lt] at hj
    simp [m, not_lt.mpr hj]
  have hm_le : ∑' j, m j ≤ 1 := by
    rw [tsum_eq_sum (s := Finset.range N) (fun j hj ↦ by
      simp only [Finset.mem_range, not_lt] at hj; simp [m, not_lt.mpr hj])]
    have hsum : ∑ j ∈ Finset.range N, m j = ∑ _j ∈ Finset.range N, (1 : ℝ) / (N : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [m, Finset.mem_range.mp hj]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hN_pos.ne')]
  refine ⟨ξ, m, hξ_mem, hm_nonneg, hm_sum, hm_le, fun M ↦ ?_⟩
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let δ : ℝ := 1 / ((N : ℝ) * M' + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  let R : ℝ := max (1 / 2) (1 - δ)
  refine ⟨R, ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith)⟩, fun r hr ζ hζ ↦ ?_⟩
  have hr_ge : 1 - δ ≤ r := le_trans (le_max_right _ _) hr.1
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hr.1)
  have hr_lt : r < 1 := hr.2
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  let f : ℕ → ℝ := fun j ↦ m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2)
  have hf_sum : Summable f := by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
    simp only [Finset.mem_range, not_lt] at hj
    simp [f, m, not_lt.mpr hj]
  have hf_nonneg : ∀ j, 0 ≤ f j := fun j ↦ by
    dsimp [f]
    refine mul_nonneg (hm_nonneg j) (div_nonneg ?_ (sq_nonneg _))
    nlinarith
  let k : Fin N := e.symm ⟨ζ, hF_fin.mem_toFinset.mpr hζ⟩
  have hξk : ξ k.val = ζ := by
    simp [ξ, k.isLt, k]
  have hnorm : ‖(ξ k.val : ℂ) - (r : ℂ) * (ζ : ℂ)‖ = 1 - r := by
    rw [hξk, show (ζ : ℂ) - (r : ℂ) * (ζ : ℂ) = ((1 - r : ℝ) : ℂ) * (ζ : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mr.le, Circle.norm_coe, mul_one]
  have hterm : M ≤ f k.val := by
    have hfk : f k.val = (1 + r) / ((N : ℝ) * (1 - r)) := by
      simp only [f, m, k.isLt, ↓reduceIte, hnorm]
      have h1r2 : 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
      rw [h1r2]
      field_simp [h1mr.ne', hN_real.ne']
    rw [hfk]
    have h1 : (N : ℝ) * (1 - r) ≤ (N : ℝ) * δ :=
      mul_le_mul_of_nonneg_left (by linarith) hN_real.le
    have h2 : M' ≤ 1 / ((N : ℝ) * δ) := by
      rw [le_div_iff₀ (mul_pos hN_real hδ_pos)]
      have hden : 0 < (N : ℝ) * M' + 1 := by positivity
      dsimp [δ]
      rw [mul_one_div, mul_div_assoc', div_le_iff₀ hden]
      nlinarith
    calc
      M ≤ M' := le_max_left _ _
      _ ≤ 1 / ((N : ℝ) * δ) := h2
      _ ≤ 1 / ((N : ℝ) * (1 - r)) :=
        one_div_le_one_div_of_le (mul_pos hN_real h1mr) h1
      _ ≤ (1 + r) / ((N : ℝ) * (1 - r)) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos hN_real h1mr).le
  exact hterm.trans (hf_sum.le_tsum k.val fun j _ ↦ hf_nonneg j)

/-! #### Open Components of `(0, 1) \ K` and Divergent Multipliers -/

private lemma isOpen_connectedComponentIn_real {V : Set ℝ} (hV : IsOpen V) (x : ℝ) :
    IsOpen (connectedComponentIn V x) := by
  rw [Metric.isOpen_iff]
  intro y hy
  have hyV : y ∈ V := connectedComponentIn_subset V x hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV y hyV
  refine ⟨ε, hε, ?_⟩
  have hpre : IsPreconnected (Metric.ball y ε) := (convex_ball y ε).isPreconnected
  have hsub : Metric.ball y ε ⊆ connectedComponentIn V y :=
    hpre.subset_connectedComponentIn (Metric.mem_ball_self hε) hball
  rwa [← connectedComponentIn_eq hy] at hsub

private lemma connectedComponentIn_eq_Ioo {V : Set ℝ} (hV_open : IsOpen V)
    (hV_sub : V ⊆ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ V) :
    let C := connectedComponentIn V x
    C = Ioo (sInf C) (sSup C) ∧ 0 ≤ sInf C ∧ sInf C < sSup C ∧ sSup C ≤ 1 ∧
      sInf C ∉ V ∧ sSup C ∉ V := by
  intro C
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hC_ne : C.Nonempty := ⟨x, hxC⟩
  have hC_sub : C ⊆ Ioo 0 1 := (connectedComponentIn_subset V x).trans hV_sub
  have hC_bddBelow : BddBelow C := ⟨0, fun y hy ↦ (hC_sub hy).1.le⟩
  have hC_bddAbove : BddAbove C := ⟨1, fun y hy ↦ (hC_sub hy).2.le⟩
  have hC_open : IsOpen C := isOpen_connectedComponentIn_real hV_open x
  have hC_ord : C.OrdConnected :=
    isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
  set a := sInf C
  set b := sSup C
  have hC_eq : C = Ioo a b := by
    ext y
    constructor
    · intro hy
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open y hy
      rw [Real.ball_eq_Ioo] at hball
      have hyl : y - ε / 2 ∈ C := hball ⟨by linarith, by linarith⟩
      have hyr : y + ε / 2 ∈ C := hball ⟨by linarith, by linarith⟩
      exact ⟨lt_of_le_of_lt (csInf_le hC_bddBelow hyl) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup hC_bddAbove hyr)⟩
    · rintro ⟨hay, hyb⟩
      obtain ⟨u, huC, huy⟩ := exists_lt_of_csInf_lt hC_ne hay
      obtain ⟨v, hvC, hyv⟩ := exists_lt_of_lt_csSup hC_ne hyb
      exact hC_ord.out huC hvC ⟨huy.le, hyv.le⟩
  have ha0 : 0 ≤ a := le_csInf hC_ne fun y hy ↦ (hC_sub hy).1.le
  have hb1 : b ≤ 1 := csSup_le hC_ne fun y hy ↦ (hC_sub hy).2.le
  have hab : a < b := by
    have hxI : x ∈ Ioo a b := hC_eq ▸ hxC
    exact hxI.1.trans hxI.2
  have ha_not : a ∉ V := by
    intro haV
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open a haV
    rw [Real.ball_eq_Ioo] at hball
    have hz_mem : a + min (ε / 2) ((b - a) / 2) ∈ C := by
      rw [hC_eq]
      exact ⟨by linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))],
        by linarith [min_le_right (ε / 2) ((b - a) / 2)]⟩
    have hz_ball : a + min (ε / 2) ((b - a) / 2) ∈ Ioo (a - ε) (a + ε) :=
      ⟨by linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))],
        by linarith [min_le_left (ε / 2) ((b - a) / 2)]⟩
    have hsub_C : Ioo (a - ε) (a + ε) ⊆ C := by
      rw [show C = connectedComponentIn V (a + min (ε / 2) ((b - a) / 2)) from
        connectedComponentIn_eq hz_mem]
      exact isPreconnected_Ioo.subset_connectedComponentIn hz_ball hball
    have hal : a - ε / 2 ∈ C := hsub_C ⟨by linarith, by linarith⟩
    exact absurd (csInf_le hC_bddBelow hal) (by linarith)
  have hb_not : b ∉ V := by
    intro hbV
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open b hbV
    rw [Real.ball_eq_Ioo] at hball
    have hz_mem : b - min (ε / 2) ((b - a) / 2) ∈ C := by
      rw [hC_eq]
      exact ⟨by linarith [min_le_right (ε / 2) ((b - a) / 2)],
        by linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))]⟩
    have hz_ball : b - min (ε / 2) ((b - a) / 2) ∈ Ioo (b - ε) (b + ε) :=
      ⟨by linarith [min_le_left (ε / 2) ((b - a) / 2)],
        by linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))]⟩
    have hsub_C : Ioo (b - ε) (b + ε) ⊆ C := by
      rw [show C = connectedComponentIn V (b - min (ε / 2) ((b - a) / 2)) from
        connectedComponentIn_eq hz_mem]
      exact isPreconnected_Ioo.subset_connectedComponentIn hz_ball hball
    have hbr : b + ε / 2 ∈ C := hsub_C ⟨by linarith, by linarith⟩
    exact absurd (le_csSup hC_bddAbove hbr) (by linarith)
  exact ⟨hC_eq, ha0, hab, hb1, ha_not, hb_not⟩

private lemma exists_component_enumeration {K : Set ℝ} (hK_closed : IsClosed K)
    (hK_sub : K ⊆ Ioo (0 : ℝ) 1) (hK_null : volume K = 0) (hK_inf : K.Infinite) :
    ∃ (a b : ℕ → ℝ),
      (∀ j, 0 ≤ a j ∧ a j < b j ∧ b j ≤ 1) ∧
      (∀ j, a j = 0 ∨ a j ∈ K) ∧
      (∀ j, b j = 1 ∨ b j ∈ K) ∧
      Pairwise (Function.onFun Disjoint fun j ↦ Ioo (a j) (b j)) ∧
      Ioo (0 : ℝ) 1 \ K = ⋃ j, Ioo (a j) (b j) := by
  set V : Set ℝ := Ioo (0 : ℝ) 1 \ K
  have hV_open : IsOpen V := isOpen_Ioo.sdiff hK_closed
  have hV_sub : V ⊆ Ioo 0 1 := sdiff_subset
  set 𝒞 : Set (Set ℝ) := (fun x ↦ connectedComponentIn V x) '' V
  have h𝒞_prop : ∀ C ∈ 𝒞, C = Ioo (sInf C) (sSup C) ∧
      0 ≤ sInf C ∧ sInf C < sSup C ∧ sSup C ≤ 1 ∧ sInf C ∉ V ∧ sSup C ∉ V := by
    rintro C ⟨x, hxV, rfl⟩
    exact connectedComponentIn_eq_Ioo hV_open hV_sub hxV
  have h𝒞_disj : 𝒞.PairwiseDisjoint id := by
    rintro C₁ ⟨x₁, _, rfl⟩ C₂ ⟨x₂, _, rfl⟩ hne
    rw [Function.onFun, id, id, Set.disjoint_left]
    intro z hz₁ hz₂
    exact hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  have h𝒞_cov : ⋃ C ∈ 𝒞, C = V := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨C, ⟨y, _, rfl⟩, hxC⟩
      exact connectedComponentIn_subset V y hxC
    · intro hxV
      exact ⟨connectedComponentIn V x, ⟨x, hxV, rfl⟩, mem_connectedComponentIn hxV⟩
  have h𝒞_count : 𝒞.Countable := by
    have hq : ∀ C : 𝒞, ∃ q : ℚ, (q : ℝ) ∈ (C : Set ℝ) := fun C ↦ by
      have hp := h𝒞_prop C.val C.property
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp.2.2.1
      exact ⟨q, hp.1.symm ▸ ⟨hq1, hq2⟩⟩
    choose f hf using hq
    have hf_inj : Function.Injective f := by
      intro C₁ C₂ heq
      by_contra hne
      have hdisj := h𝒞_disj C₁.property C₂.property (Subtype.coe_ne_coe.mpr hne)
      exact Set.disjoint_left.mp hdisj (hf C₁) (heq ▸ hf C₂)
    exact hf_inj.countable
  have h𝒞_inf : 𝒞.Infinite := by
    intro hfin
    set P : Set ℝ := (sInf '' 𝒞) ∪ (sSup '' 𝒞)
    have hP_fin : P.Finite := (hfin.image sInf).union (hfin.image sSup)
    have hK_sub_P : K ⊆ P := by
      intro x hxK
      by_contra hxP
      have hopen : IsOpen (Ioo (0 : ℝ) 1 \ P) := isOpen_Ioo.sdiff hP_fin.isClosed
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hK_sub hxK, hxP⟩
      rw [Real.ball_eq_Ioo] at hball
      have hsub_K : Ioo (x - ε) (x + ε) ⊆ K := by
        intro y hy
        by_contra hyK
        have hyV : y ∈ V := ⟨(hball hy).1, hyK⟩
        obtain ⟨C, hC𝒞, hyC⟩ := mem_iUnion₂.mp (h𝒞_cov.symm ▸ hyV)
        have hp := h𝒞_prop C hC𝒞
        rw [hp.1] at hyC
        have hx_not : x ∉ Ioo (sInf C) (sSup C) := fun h ↦ by
          have : x ∈ V := h𝒞_cov ▸ mem_iUnion₂.mpr ⟨C, hC𝒞, hp.1.symm ▸ h⟩
          exact this.2 hxK
        rcases le_or_gt x (sInf C) with hxa | hax
        · have ha_mem : sInf C ∈ Ioo (x - ε) (x + ε) := ⟨by linarith, hyC.1.trans hy.2⟩
          exact (hball ha_mem).2 (Or.inl ⟨C, hC𝒞, rfl⟩)
        · have hbx : sSup C ≤ x := by
            by_contra hlt; exact hx_not ⟨hax, not_le.mp hlt⟩
          have hb_mem : sSup C ∈ Ioo (x - ε) (x + ε) := ⟨hy.1.trans hyC.2, by linarith⟩
          exact (hball hb_mem).2 (Or.inr ⟨C, hC𝒞, rfl⟩)
      have hvol_pos : (0 : ℝ≥0∞) < volume (Ioo (x - ε) (x + ε)) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      have hvol_le : volume (Ioo (x - ε) (x + ε)) ≤ 0 := hK_null ▸ measure_mono hsub_K
      exact not_lt_of_ge hvol_le hvol_pos
    exact hK_inf (hP_fin.subset hK_sub_P)
  have : Countable 𝒞 := h𝒞_count.to_subtype
  have : Infinite 𝒞 := h𝒞_inf.to_subtype
  let : Encodable 𝒞 := Encodable.ofCountable 𝒞
  let : Denumerable 𝒞 := Denumerable.ofEncodableOfInfinite 𝒞
  let e : ℕ ≃ 𝒞 := (Denumerable.eqv 𝒞).symm
  let a : ℕ → ℝ := fun j ↦ sInf (e j : Set ℝ)
  let b : ℕ → ℝ := fun j ↦ sSup (e j : Set ℝ)
  have heq : ∀ j, (e j : Set ℝ) = Ioo (a j) (b j) := fun j ↦ (h𝒞_prop (e j).val (e j).property).1
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hp := h𝒞_prop (e j).val (e j).property
    exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  · intro j
    have hp := h𝒞_prop (e j).val (e j).property
    rcases eq_or_lt_of_le hp.2.1 with h0 | hpos
    · exact Or.inl h0.symm
    · refine Or.inr ?_
      by_contra haK
      exact hp.2.2.2.2.1 ⟨⟨hpos, hp.2.2.1.trans_le hp.2.2.2.1⟩, haK⟩
  · intro j
    have hp := h𝒞_prop (e j).val (e j).property
    rcases eq_or_lt_of_le hp.2.2.2.1 with h1 | hlt
    · exact Or.inl h1
    · refine Or.inr ?_
      by_contra hbK
      exact hp.2.2.2.2.2 ⟨⟨hp.2.1.trans_lt hp.2.2.1, hlt⟩, hbK⟩
  · intro i j hij
    rw [Function.onFun, ← heq i, ← heq j]
    exact h𝒞_disj (e i).property (e j).property (Subtype.coe_ne_coe.mpr (e.injective.ne hij))
  · rw [← h𝒞_cov]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨C, hC, hxC⟩
      refine ⟨e.symm ⟨C, hC⟩, ?_⟩
      have h := heq (e.symm ⟨C, hC⟩)
      simp only [Equiv.apply_symm_apply] at h
      exact h ▸ hxC
    · rintro ⟨j, hxj⟩
      exact ⟨(e j).val, (e j).property, (heq j).symm ▸ hxj⟩

private lemma exists_divergent_multiplier {L : ℕ → ℝ} (hL_nonneg : ∀ j, 0 ≤ L j)
    (hL_sum : Summable L) :
    ∃ ε : ℕ → ℝ, (∀ j, 1 ≤ ε j) ∧ Tendsto ε atTop atTop ∧ Summable (fun j ↦ ε j * L j) := by
  set S : ℝ := ∑' j, L j
  have htend : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, L i) atTop (𝓝 S) :=
    hL_sum.hasSum.tendsto_sum_nat
  have hN_ex : ∀ k : ℕ, ∃ m : ℕ, S - ∑ i ∈ Finset.range m, L i ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hev := (Metric.tendsto_atTop.mp htend) ((1 / 2 : ℝ) ^ k) hpos
    obtain ⟨m, hm⟩ := hev
    refine ⟨m, ?_⟩
    have hdist := hm m le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact (le_abs_self _).trans hdist.le
  choose N hN using hN_ex
  let ε : ℕ → ℝ := fun j ↦ 1 + ∑ k ∈ Finset.range (j + 1), if N k ≤ j then (1 : ℝ) else 0
  have hε_ge : ∀ j, 1 ≤ ε j := fun j ↦ by
    dsimp [ε]
    have h0 : 0 ≤ ∑ k ∈ Finset.range (j + 1), if N k ≤ j then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num
    linarith
  have hε_tend : Tendsto ε atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨K, hK⟩ := exists_nat_ge B
    let J : ℕ := max K ((Finset.range K).sup N)
    refine ⟨J, fun j hj ↦ ?_⟩
    have hKj : K ≤ j := (le_max_left _ _).trans hj
    have hsub : Finset.range K ⊆ Finset.range (j + 1) :=
      Finset.range_mono (by omega)
    have hsum_ge : (K : ℝ) ≤ ∑ k ∈ Finset.range (j + 1), if N k ≤ j then (1 : ℝ) else 0 := by
      calc
        (K : ℝ) = ∑ _k ∈ Finset.range K, (1 : ℝ) := by simp
        _ = ∑ k ∈ Finset.range K, if N k ≤ j then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hNk : N k ≤ j := (Finset.le_sup (f := N) hk).trans ((le_max_right _ _).trans hj)
          simp only [hNk, ↓reduceIte]
        _ ≤ ∑ k ∈ Finset.range (j + 1), if N k ≤ j then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by split_ifs <;> norm_num
    dsimp [ε]
    linarith
  have hε_sum : Summable (fun j ↦ ε j * L j) := by
    refine summable_of_sum_le (c := S + 2)
      (fun j ↦ mul_nonneg (zero_le_one.trans (hε_ge j)) (hL_nonneg j)) fun s ↦ ?_
    let M : ℕ := s.sup id + 1
    have hs_sub : s ⊆ Finset.range M := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    calc
      ∑ j ∈ s, ε j * L j
        ≤ ∑ j ∈ Finset.range M, ε j * L j :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun j _ _ ↦
            mul_nonneg (zero_le_one.trans (hε_ge j)) (hL_nonneg j)
      _ = ∑ j ∈ Finset.range M, L j +
            ∑ j ∈ Finset.range M,
              (∑ k ∈ Finset.range (j + 1), if N k ≤ j then (1 : ℝ) else 0) * L j := by
          simp_rw [ε, add_mul, one_mul, Finset.sum_add_distrib]
      _ ≤ S + ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, if N k ≤ j then L j else 0 := by
          refine add_le_add (hL_sum.sum_le_tsum (Finset.range M) fun j _ ↦ hL_nonneg j) ?_
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.sum_mul]
          have hsub_k : Finset.range (j + 1) ⊆ Finset.range M :=
            Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
          calc
            ∑ k ∈ Finset.range (j + 1), (if N k ≤ j then (1 : ℝ) else 0) * L j
              = ∑ k ∈ Finset.range (j + 1), if N k ≤ j then L j else 0 :=
                Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
            _ ≤ ∑ k ∈ Finset.range M, if N k ≤ j then L j else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun k _ _ ↦ by
                  split_ifs
                  · exact hL_nonneg j
                  · exact le_rfl
      _ = S + ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M, if N k ≤ j then L j else 0 := by
          rw [Finset.sum_comm]
      _ ≤ S + ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
          let t : Finset ℕ := (Finset.range M).filter (fun j ↦ N k ≤ j)
          have hdisj : Disjoint (Finset.range (N k)) t := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [t, Finset.mem_filter, Finset.mem_range] at hi1 hi2
            omega
          have htot : ∑ i ∈ Finset.range (N k), L i + ∑ j ∈ t, L j ≤ S := by
            rw [← Finset.sum_union hdisj]
            exact hL_sum.sum_le_tsum _ fun i _ ↦ hL_nonneg i
          have ht_eq : ∑ j ∈ Finset.range M, (if N k ≤ j then L j else 0) = ∑ j ∈ t, L j := by
            rw [Finset.sum_filter]
          rw [ht_eq]
          linarith [hN k]
      _ ≤ S + 2 := by
          have hgeom : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k ≤ 2 := by
            have := (summable_geometric_two).sum_le_tsum (Finset.range M)
              (fun k _ ↦ by positivity)
            rwa [tsum_geometric_two] at this
          linarith
  exact ⟨ε, hε_ge, hε_tend, hε_sum⟩

private def evenOddEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun j ↦ 2 * j) (fun j ↦ 2 * j + 1)
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv x := by
    cases x with
    | inl j => simp [Nat.mul_mod_right, Nat.mul_div_right _ (by norm_num : 0 < 2)]
    | inr j =>
      have h2 : (2 * j + 1) / 2 = j := by omega
      simp [h2]
  right_inv n := by
    by_cases h : n % 2 = 0 <;> simp [h] <;> omega

private lemma summable_of_even_odd {f : ℕ → ℝ}
    (he : Summable (fun j ↦ f (2 * j))) (ho : Summable (fun j ↦ f (2 * j + 1))) :
    Summable f := by
  rw [← evenOddEquiv.summable_iff]
  exact Summable.sum (f := f ∘ evenOddEquiv) he ho

private lemma tsum_eq_even_add_odd {f : ℕ → ℝ}
    (he : Summable (fun j ↦ f (2 * j))) (ho : Summable (fun j ↦ f (2 * j + 1))) :
    (∑' j, f (2 * j)) + (∑' j, f (2 * j + 1)) = ∑' n, f n := by
  rw [← evenOddEquiv.tsum_eq f]
  exact (Summable.tsum_sum (f := f ∘ evenOddEquiv) he ho).symm

private def endpointPos (K : Set ℝ) (a b : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then @ite _ (a (n / 2) ∈ K) (Classical.propDecidable _) (a (n / 2)) x₀
  else @ite _ (b (n / 2) ∈ K) (Classical.propDecidable _) (b (n / 2)) x₀

private def endpointMass (K : Set ℝ) (a b ε : ℕ → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then
    @ite _ (a (n / 2) ∈ K) (Classical.propDecidable _)
      (c * ε (n / 2) * (b (n / 2) - a (n / 2))) 0
  else
    @ite _ (b (n / 2) ∈ K) (Classical.propDecidable _)
      (c * ε (n / 2) * (b (n / 2) - a (n / 2))) 0

private lemma endpointPos_mem {K : Set ℝ} {a b : ℕ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ K) (n : ℕ) :
    endpointPos K a b x₀ n ∈ K := by
  dsimp [endpointPos]
  split_ifs with h1 h2 h3
  · exact h2
  · exact hx₀
  · exact h3
  · exact hx₀

private lemma endpointPos_even_of_mem {K : Set ℝ} {a b : ℕ → ℝ} {x₀ : ℝ} {j : ℕ}
    (ha : a j ∈ K) : endpointPos K a b x₀ (2 * j) = a j := by
  have h1 : (2 * j) % 2 = 0 := Nat.mul_mod_right 2 j
  have h2 : (2 * j) / 2 = j := Nat.mul_div_right j (by norm_num)
  simp only [endpointPos, h1, ↓reduceIte, h2, ha]

private lemma endpointPos_odd_of_mem {K : Set ℝ} {a b : ℕ → ℝ} {x₀ : ℝ} {j : ℕ}
    (hb : b j ∈ K) : endpointPos K a b x₀ (2 * j + 1) = b j := by
  have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp only [endpointPos, h1, ↓reduceIte, h2, hb]

private lemma endpointMass_even_of_mem {K : Set ℝ} {a b ε : ℕ → ℝ} {c : ℝ} {j : ℕ}
    (ha : a j ∈ K) : endpointMass K a b ε c (2 * j) = c * ε j * (b j - a j) := by
  have h1 : (2 * j) % 2 = 0 := Nat.mul_mod_right 2 j
  have h2 : (2 * j) / 2 = j := Nat.mul_div_right j (by norm_num)
  simp only [endpointMass, h1, ↓reduceIte, h2, ha]

private lemma endpointMass_odd_of_mem {K : Set ℝ} {a b ε : ℕ → ℝ} {c : ℝ} {j : ℕ}
    (hb : b j ∈ K) : endpointMass K a b ε c (2 * j + 1) = c * ε j * (b j - a j) := by
  have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp only [endpointMass, h1, ↓reduceIte, h2, hb]

private lemma endpointMass_even_le {K : Set ℝ} {a b ε : ℕ → ℝ} {c : ℝ} {j : ℕ}
    (hnonneg : 0 ≤ c * (ε j * (b j - a j))) :
    endpointMass K a b ε c (2 * j) ≤ c * (ε j * (b j - a j)) := by
  have h1 : (2 * j) % 2 = 0 := Nat.mul_mod_right 2 j
  have h2 : (2 * j) / 2 = j := Nat.mul_div_right j (by norm_num)
  simp only [endpointMass, h1, ↓reduceIte, h2]
  split_ifs
  · rw [mul_assoc]
  · exact hnonneg

private lemma endpointMass_odd_le {K : Set ℝ} {a b ε : ℕ → ℝ} {c : ℝ} {j : ℕ}
    (hnonneg : 0 ≤ c * (ε j * (b j - a j))) :
    endpointMass K a b ε c (2 * j + 1) ≤ c * (ε j * (b j - a j)) := by
  have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp only [endpointMass, h1, ↓reduceIte, h2]
  split_ifs
  · rw [mul_assoc]
  · exact hnonneg

private lemma poisson_sum_ge_of_interval_mass {θ₀ x r M M₀ : ℝ} {y m : ℕ → ℝ}
    (hm_nonneg : ∀ n, 0 ≤ m n) (hm_sum : Summable m)
    (hr_pos : 0 < r) (hr_lt : r < 1) (hM_le : M ≤ M₀) (hM₀_pos : 0 < M₀)
    (hmass : 2 * ((2 * π + 1) ^ 2 * M₀) * (1 - r) ≤
      ∑' n, (y ⁻¹' Ioo (x - (1 - r)) (x + (1 - r))).indicator m n) :
    M ≤ ∑' n,
      m n * ((1 - r ^ 2) / ‖(arcParam θ₀ (y n) : ℂ) - (r : ℂ) * (arcParam θ₀ x : ℂ)‖ ^ 2) := by
  set h : ℝ := 1 - r
  have hh_pos : 0 < h := sub_pos.mpr hr_lt
  set C₀ : ℝ := 2 * π + 1
  have hC₀_pos : 0 < C₀ := by linarith [Real.two_pi_pos]
  set I : Set ℝ := Ioo (x - h) (x + h)
  let f : ℕ → ℝ := (y ⁻¹' I).indicator m
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦ indicator_nonneg (fun _ _ ↦ hm_nonneg _) n
  have hf_le_m : ∀ n, f n ≤ m n := fun n ↦ indicator_le_self' (fun _ _ ↦ hm_nonneg _) n
  have hf_sum : Summable f := hm_sum.of_nonneg_of_le hf_nonneg hf_le_m
  let g : ℕ → ℝ := fun n ↦
    m n * ((1 - r ^ 2) / ‖(arcParam θ₀ (y n) : ℂ) - (r : ℂ) * (arcParam θ₀ x : ℂ)‖ ^ 2)
  have hden_ge : ∀ n, h ≤ ‖(arcParam θ₀ (y n) : ℂ) - (r : ℂ) * (arcParam θ₀ x : ℂ)‖ := fun n ↦ by
    have hrev := abs_norm_sub_norm_le (arcParam θ₀ (y n) : ℂ) ((r : ℂ) * (arcParam θ₀ x : ℂ))
    rw [Circle.norm_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Circle.norm_coe, mul_one] at hrev
    exact (le_abs_self _).trans hrev
  have hg_sum : Summable g := by
    refine (hm_sum.mul_right ((1 - r ^ 2) / h ^ 2)).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    · exact mul_nonneg (hm_nonneg n) (div_nonneg (by nlinarith) (sq_nonneg _))
    · refine mul_le_mul_of_nonneg_left ?_ (hm_nonneg n)
      exact div_le_div_of_nonneg_left (by nlinarith) (sq_pos_of_pos hh_pos)
        (sq_le_sq' (by linarith [hden_ge n]) (hden_ge n))
  have hterm_g : ∀ n, f n * (1 / (C₀ ^ 2 * h)) ≤ g n := fun n ↦ by
    by_cases hn : n ∈ y ⁻¹' I
    · have hfn : f n = m n := indicator_of_mem hn m
      rw [hfn]
      dsimp [g]
      refine mul_le_mul_of_nonneg_left ?_ (hm_nonneg n)
      have hdist_le : ‖(arcParam θ₀ (y n) : ℂ) - (r : ℂ) * (arcParam θ₀ x : ℂ)‖ ≤ C₀ * h := by
        have hsplit : (arcParam θ₀ (y n) : ℂ) - (r : ℂ) * (arcParam θ₀ x : ℂ) =
            ((arcParam θ₀ (y n) : ℂ) - (arcParam θ₀ x : ℂ)) +
              ((1 - r : ℝ) : ℂ) * (arcParam θ₀ x : ℂ) := by
          push_cast; ring
        rw [hsplit]
        calc
          ‖((arcParam θ₀ (y n) : ℂ) - (arcParam θ₀ x : ℂ)) +
              ((1 - r : ℝ) : ℂ) * (arcParam θ₀ x : ℂ)‖
            ≤ ‖(arcParam θ₀ (y n) : ℂ) - (arcParam θ₀ x : ℂ)‖ +
                ‖((1 - r : ℝ) : ℂ) * (arcParam θ₀ x : ℂ)‖ := norm_add_le _ _
          _ ≤ 2 * π * |y n - x| + h := by
              have h1 := norm_arcParam_sub_le θ₀ (y n) x
              have h2 : ‖((1 - r : ℝ) : ℂ) * (arcParam θ₀ x : ℂ)‖ = h := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh_pos.le,
                  Circle.norm_coe, mul_one]
              linarith
          _ ≤ 2 * π * h + h := by
              have habs : |y n - x| ≤ h := abs_le.mpr ⟨by linarith [hn.1], by linarith [hn.2]⟩
              nlinarith [Real.two_pi_pos]
          _ = C₀ * h := by dsimp [C₀]; ring
      have hden_pos : 0 < ‖(arcParam θ₀ (y n) : ℂ) - (r : ℂ) * (arcParam θ₀ x : ℂ)‖ :=
        lt_of_lt_of_le hh_pos (hden_ge n)
      calc
        1 / (C₀ ^ 2 * h) ≤ (1 + r) / (C₀ ^ 2 * h) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (1 - r ^ 2) / (C₀ * h) ^ 2 := by
          have h1r2 : 1 - r ^ 2 = (1 + r) * h := by dsimp [h]; ring
          rw [h1r2]
          field_simp [hh_pos.ne', hC₀_pos.ne']
        _ ≤ (1 - r ^ 2) / ‖(arcParam θ₀ (y n) : ℂ) - (r : ℂ) * (arcParam θ₀ x : ℂ)‖ ^ 2 :=
          div_le_div_of_nonneg_left (by nlinarith) (sq_pos_of_pos hden_pos)
            (sq_le_sq' (by linarith) hdist_le)
    · have hfn : f n = 0 := indicator_of_notMem hn m
      rw [hfn, zero_mul]
      dsimp [g]
      exact mul_nonneg (hm_nonneg n) (div_nonneg (by nlinarith) (sq_nonneg _))
  calc
    M ≤ M₀ := hM_le
    _ ≤ 2 * M₀ := by linarith
    _ = (2 * (C₀ ^ 2 * M₀) * h) * (1 / (C₀ ^ 2 * h)) := by
        field_simp [hC₀_pos.ne', hh_pos.ne']
    _ ≤ (∑' n, f n) * (1 / (C₀ ^ 2 * h)) :=
        mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = ∑' n, f n * (1 / (C₀ ^ 2 * h)) := by rw [tsum_mul_right]
    _ ≤ ∑' n, g n := (hf_sum.mul_right _).tsum_le_tsum hterm_g hg_sum

private lemma interval_mass_lower_bound {K : Set ℝ} {a b ε : ℕ → ℝ} {c M' cN x h : ℝ}
    (x₀ : ℝ) {N : ℕ}
    (hK_null : volume K = 0)
    (hab : ∀ j, 0 ≤ a j ∧ a j < b j ∧ b j ≤ 1)
    (ha_end : ∀ j, a j = 0 ∨ a j ∈ K) (hb_end : ∀ j, b j = 1 ∨ b j ∈ K)
    (hdisj : Pairwise (Function.onFun Disjoint fun j ↦ Ioo (a j) (b j)))
    (hV_eq : Ioo (0 : ℝ) 1 \ K = ⋃ j, Ioo (a j) (b j))
    (hm_nonneg : ∀ n, 0 ≤ endpointMass K a b ε c n)
    (hm_sum : Summable (endpointMass K a b ε c))
    (hM'_pos : 0 < M') (hh_pos : 0 < h) (h2M : 2 * M' * h ≤ cN)
    (hN_ge : ∀ j, N ≤ j → M' ≤ c * ε j) (hcN_le : ∀ j < N, cN ≤ c * ε j * (b j - a j))
    (hxK : x ∈ K) (hI_sub : Ioo (x - h) (x + h) ⊆ Ioo 0 1) :
    2 * M' * h ≤ ∑' n,
      (endpointPos K a b x₀ ⁻¹' Ioo (x - h) (x + h)).indicator (endpointMass K a b ε c) n := by
  set I : Set ℝ := Ioo (x - h) (x + h)
  set V : Set ℝ := Ioo (0 : ℝ) 1 \ K
  let f : ℕ → ℝ := (endpointPos K a b x₀ ⁻¹' I).indicator (endpointMass K a b ε c)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦ indicator_nonneg (fun _ _ ↦ hm_nonneg _) n
  have hf_le_m : ∀ n, f n ≤ endpointMass K a b ε c n :=
    fun n ↦ indicator_le_self' (fun _ _ ↦ hm_nonneg _) n
  have hf_sum : Summable f := hm_sum.of_nonneg_of_le hf_nonneg hf_le_m
  by_cases hhit : ∃ j < N, (a j ∈ I ∧ a j ∈ K) ∨ (b j ∈ I ∧ b j ∈ K)
  · obtain ⟨j, hjN, hcase | hcase⟩ := hhit
    · have hmem : 2 * j ∈ endpointPos K a b x₀ ⁻¹' I := by
        change endpointPos K a b x₀ (2 * j) ∈ I
        rw [endpointPos_even_of_mem hcase.2]; exact hcase.1
      have hval : f (2 * j) = c * ε j * (b j - a j) := by
        rw [show f (2 * j) = endpointMass K a b ε c (2 * j) from indicator_of_mem hmem _,
          endpointMass_even_of_mem hcase.2]
      exact (h2M.trans (hcN_le j hjN)).trans
        (hval ▸ hf_sum.le_tsum (2 * j) fun _ _ ↦ hf_nonneg _)
    · have hmem : 2 * j + 1 ∈ endpointPos K a b x₀ ⁻¹' I := by
        change endpointPos K a b x₀ (2 * j + 1) ∈ I
        rw [endpointPos_odd_of_mem hcase.2]; exact hcase.1
      have hval : f (2 * j + 1) = c * ε j * (b j - a j) := by
        rw [show f (2 * j + 1) = endpointMass K a b ε c (2 * j + 1) from indicator_of_mem hmem _,
          endpointMass_odd_of_mem hcase.2]
      exact (h2M.trans (hcN_le j hjN)).trans
        (hval ▸ hf_sum.le_tsum (2 * j + 1) fun _ _ ↦ hf_nonneg _)
  · push Not at hhit
    have hend : ∀ j, (Ioo (a j) (b j) ∩ I).Nonempty →
        (a j ∈ I ∧ a j ∈ K) ∨ (b j ∈ I ∧ b j ∈ K) := by
      rintro j ⟨z, hz_ab, hzI⟩
      have hx_not : x ∉ Ioo (a j) (b j) := fun hx_ab ↦ by
        have hxV : x ∈ V := hV_eq.symm ▸ mem_iUnion.mpr ⟨j, hx_ab⟩
        exact hxV.2 hxK
      rcases le_or_gt x (a j) with hxa | hax
      · have haI : a j ∈ I := ⟨by linarith, hz_ab.1.trans hzI.2⟩
        have ha0 : a j ≠ 0 := (hI_sub haI).1.ne'
        exact Or.inl ⟨haI, (ha_end j).resolve_left ha0⟩
      · have hbx : b j ≤ x := by by_contra hlt; exact hx_not ⟨hax, not_le.mp hlt⟩
        have hbI : b j ∈ I := ⟨hzI.1.trans hz_ab.2, by linarith⟩
        have hb1 : b j ≠ 1 := (hI_sub hbI).2.ne
        exact Or.inr ⟨hbI, (hb_end j).resolve_left hb1⟩
    have hterm_le : ∀ j, M' * (volume (Ioo (a j) (b j) ∩ I)).toReal ≤
        f (2 * j) + f (2 * j + 1) := by
      intro j
      by_cases hne : (Ioo (a j) (b j) ∩ I).Nonempty
      · have hjN : N ≤ j := by
          by_contra hlt
          rcases hend j hne with ha | hb
          · exact (hhit j (not_le.mp hlt)).1 ha.1 ha.2
          · exact (hhit j (not_le.mp hlt)).2 hb.1 hb.2
        have hL_pos : 0 < b j - a j := sub_pos.mpr (hab j).2.1
        have hvol_le : (volume (Ioo (a j) (b j) ∩ I)).toReal ≤ b j - a j := by
          have hfin : volume (Ioo (a j) (b j)) ≠ ⊤ := by
            rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
          calc
            (volume (Ioo (a j) (b j) ∩ I)).toReal ≤ (volume (Ioo (a j) (b j))).toReal :=
              ENNReal.toReal_mono hfin (measure_mono inter_subset_left)
            _ = b j - a j := by rw [Real.volume_Ioo, ENNReal.toReal_ofReal hL_pos.le]
        have hM_le : M' * (b j - a j) ≤ c * ε j * (b j - a j) :=
          mul_le_mul_of_nonneg_right (hN_ge j hjN) hL_pos.le
        rcases hend j hne with ha | hb
        · have hmem : 2 * j ∈ endpointPos K a b x₀ ⁻¹' I := by
            change endpointPos K a b x₀ (2 * j) ∈ I
            rw [endpointPos_even_of_mem ha.2]; exact ha.1
          have hf2j : f (2 * j) = c * ε j * (b j - a j) := by
            rw [show f (2 * j) = endpointMass K a b ε c (2 * j) from indicator_of_mem hmem _,
              endpointMass_even_of_mem ha.2]
          have h1 : M' * (volume (Ioo (a j) (b j) ∩ I)).toReal ≤ f (2 * j) :=
            (mul_le_mul_of_nonneg_left hvol_le hM'_pos.le).trans (hM_le.trans hf2j.ge)
          linarith [hf_nonneg (2 * j + 1)]
        · have hmem : 2 * j + 1 ∈ endpointPos K a b x₀ ⁻¹' I := by
            change endpointPos K a b x₀ (2 * j + 1) ∈ I
            rw [endpointPos_odd_of_mem hb.2]; exact hb.1
          have hf2j1 : f (2 * j + 1) = c * ε j * (b j - a j) := by
            rw [show f (2 * j + 1) = endpointMass K a b ε c (2 * j + 1) from
              indicator_of_mem hmem _, endpointMass_odd_of_mem hb.2]
          have h1 : M' * (volume (Ioo (a j) (b j) ∩ I)).toReal ≤ f (2 * j + 1) :=
            (mul_le_mul_of_nonneg_left hvol_le hM'_pos.le).trans (hM_le.trans hf2j1.ge)
          linarith [hf_nonneg (2 * j)]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, ENNReal.toReal_zero, mul_zero]
        exact add_nonneg (hf_nonneg _) (hf_nonneg _)
    have hVI_eq : V ∩ I = ⋃ j, (Ioo (a j) (b j) ∩ I) := by rw [hV_eq, iUnion_inter]
    have hdisjI : Pairwise (Function.onFun Disjoint fun j ↦ Ioo (a j) (b j) ∩ I) :=
      fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left
    have hvol_VI : volume (V ∩ I) = ENNReal.ofReal (2 * h) := by
      have hI_split : I = (V ∩ I) ∪ (K ∩ I) := by
        ext u
        simp only [V, mem_union, mem_inter_iff, Set.mem_sdiff]
        constructor
        · intro hu
          by_cases huK : u ∈ K
          · exact Or.inr ⟨huK, hu⟩
          · exact Or.inl ⟨⟨hI_sub hu, huK⟩, hu⟩
        · exact fun h ↦ h.elim (fun h ↦ h.2) (fun h ↦ h.2)
      have hKI0 : volume (K ∩ I) = 0 := measure_mono_null inter_subset_left hK_null
      have hI_vol : volume I = ENNReal.ofReal (2 * h) := by
        rw [Real.volume_Ioo]; congr 1; ring
      have hle1 : volume (V ∩ I) ≤ volume I := measure_mono inter_subset_right
      have hle2 : volume I ≤ volume (V ∩ I) := by
        calc
          volume I = volume ((V ∩ I) ∪ (K ∩ I)) := by rw [← hI_split]
          _ ≤ volume (V ∩ I) + volume (K ∩ I) := measure_union_le _ _
          _ = volume (V ∩ I) := by rw [hKI0, add_zero]
      exact le_antisymm (hle1.trans_eq hI_vol) (hI_vol.symm.trans_le hle2)
    have htsum_vol : ∑' j, volume (Ioo (a j) (b j) ∩ I) = ENNReal.ofReal (2 * h) := by
      rw [← measure_iUnion hdisjI (fun _ ↦ measurableSet_Ioo.inter measurableSet_Ioo),
        ← hVI_eq, hvol_VI]
    have htsum_toReal : ∑' j, (volume (Ioo (a j) (b j) ∩ I)).toReal = 2 * h := by
      have hne_top : ∀ j, volume (Ioo (a j) (b j) ∩ I) ≠ ⊤ := fun j ↦
        ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          (measure_mono inter_subset_left)
      rw [← ENNReal.tsum_toReal_eq hne_top, htsum_vol, ENNReal.toReal_ofReal (by linarith)]
    have hsum_vol_real : Summable (fun j ↦ (volume (Ioo (a j) (b j) ∩ I)).toReal) :=
      ENNReal.summable_toReal (by rw [htsum_vol]; exact ENNReal.ofReal_ne_top)
    have hf_even : Summable (fun j ↦ f (2 * j)) :=
      hf_sum.comp_injective (fun _ _ h ↦ by omega)
    have hf_odd : Summable (fun j ↦ f (2 * j + 1)) :=
      hf_sum.comp_injective (fun _ _ h ↦ by omega)
    calc
      2 * M' * h = M' * (2 * h) := by ring
      _ = M' * ∑' j, (volume (Ioo (a j) (b j) ∩ I)).toReal := by rw [htsum_toReal]
      _ = ∑' j, M' * (volume (Ioo (a j) (b j) ∩ I)).toReal := by rw [tsum_mul_left]
      _ ≤ ∑' j, (f (2 * j) + f (2 * j + 1)) :=
        (hsum_vol_real.mul_left M').tsum_le_tsum hterm_le (hf_even.add hf_odd)
      _ = (∑' j, f (2 * j)) + (∑' j, f (2 * j + 1)) := hf_even.tsum_add hf_odd
      _ = ∑' n, f n := tsum_eq_even_add_odd hf_even hf_odd

private lemma exists_atomic_poisson_of_infinite {F : Set Circle}
    (hF_closed : IsClosed F) (hF_ne : F.Nonempty) (hF_inf : F.Infinite)
    (hF_null : unitCircleMeasure (((↑) : Circle → ℂ) '' F) = 0) :
    ∃ (ξ : ℕ → Circle) (m : ℕ → ℝ),
      (∀ j, ξ j ∈ F) ∧ (∀ j, 0 ≤ m j) ∧ Summable m ∧ (∑' j, m j ≤ 1) ∧
      ∀ M : ℝ, ∃ R ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ico R 1, ∀ ζ ∈ F,
        M ≤ ∑' j, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) := by
  obtain ⟨ζ₀, hζ₀⟩ := exists_not_mem_of_unitCircleMeasure_eq_zero hF_null
  set θ₀ : ℝ := arg (ζ₀ : ℂ)
  have hζ₀_exp : Circle.exp θ₀ = ζ₀ := by
    apply Subtype.ext
    rw [Circle.coe_exp]
    have h := Complex.norm_mul_exp_arg_mul_I (ζ₀ : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  set K : Set ℝ := Ioo (0 : ℝ) 1 ∩ (arcParam θ₀) ⁻¹' F
  have hK_sub : K ⊆ Ioo 0 1 := inter_subset_left
  have hK_img : arcParam θ₀ '' K = F := by
    ext ζ
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht.2
    · intro hζF
      have hne : ζ ≠ ζ₀ := fun heq ↦ hζ₀ (heq ▸ hζF)
      obtain ⟨t, ht, hteq⟩ := exists_arcParam_eq_of_ne hne
      exact ⟨t, ⟨ht, by change arcParam θ₀ t ∈ F; rw [hteq]; exact hζF⟩, hteq⟩
  have hK_eq_Icc : K = Icc (0 : ℝ) 1 ∩ (arcParam θ₀) ⁻¹' F := by
    ext t
    simp only [K, mem_inter_iff, mem_Ioo, mem_Icc, mem_preimage]
    refine ⟨fun ⟨⟨h0, h1⟩, htF⟩ ↦ ⟨⟨h0.le, h1.le⟩, htF⟩, fun ⟨⟨h0, h1⟩, htF⟩ ↦ ⟨⟨?_, ?_⟩, htF⟩⟩
    · refine lt_of_le_of_ne h0 fun heq ↦ hζ₀ ?_
      rw [← hζ₀_exp, ← arcParam_zero θ₀, heq]; exact htF
    · refine lt_of_le_of_ne h1 fun heq ↦ hζ₀ ?_
      rw [← hζ₀_exp, ← arcParam_one θ₀, ← heq]; exact htF
  have hK_closed : IsClosed K := by
    rw [hK_eq_Icc]; exact isClosed_Icc.inter (hF_closed.preimage (continuous_arcParam θ₀))
  have hK_ne : K.Nonempty := by
    obtain ⟨ζ, hζ⟩ := hF_ne
    obtain ⟨t, ht, _⟩ := hK_img.symm ▸ hζ
    exact ⟨t, ht⟩
  have hK_inf : K.Infinite := fun hfin ↦ hF_inf (hK_img ▸ hfin.image _)
  have hK_null : volume K = 0 := volume_pullback_eq_zero hF_closed hF_null θ₀
  obtain ⟨a, b, hab, ha_end, hb_end, hdisj, hV_eq⟩ :=
    exists_component_enumeration hK_closed hK_sub hK_null hK_inf
  have hL_pos : ∀ j, 0 < b j - a j := fun j ↦ sub_pos.mpr (hab j).2.1
  have hL_sum : Summable (fun j ↦ b j - a j) := by
    refine summable_of_sum_le (c := 1) (fun j ↦ (hL_pos j).le) fun s ↦ ?_
    have hmeas_union : volume (⋃ j ∈ s, Ioo (a j) (b j)) ≤ volume (Ioo (0 : ℝ) 1) := by
      refine measure_mono fun x hx ↦ ?_
      obtain ⟨j, _, hxj⟩ := mem_iUnion₂.mp hx
      have hxV : x ∈ Ioo (0 : ℝ) 1 \ K := hV_eq.symm ▸ mem_iUnion.mpr ⟨j, hxj⟩
      exact hxV.1
    have hsum_vol : ∑ j ∈ s, volume (Ioo (a j) (b j)) = volume (⋃ j ∈ s, Ioo (a j) (b j)) := by
      rw [measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun _ _ ↦ measurableSet_Ioo)]
    have hle1 : ∑ j ∈ s, ENNReal.ofReal (b j - a j) ≤ ENNReal.ofReal 1 := by
      simpa [Real.volume_Ioo] using hsum_vol.le.trans hmeas_union
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (hL_pos j).le)] at hle1
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle1
  obtain ⟨ε, hε_ge, hε_tend, hεL_sum⟩ :=
    exists_divergent_multiplier (fun j ↦ (hL_pos j).le) hL_sum
  set T : ℝ := ∑' j, ε j * (b j - a j)
  have hT_pos : 0 < T := by
    have h0 : 0 < ε 0 * (b 0 - a 0) :=
      mul_pos (lt_of_lt_of_le zero_lt_one (hε_ge 0)) (hL_pos 0)
    exact h0.trans_le (hεL_sum.le_tsum 0 fun j _ ↦
      mul_nonneg (zero_le_one.trans (hε_ge j)) (hL_pos j).le)
  set c : ℝ := (2 * T)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  set x₀ : ℝ := hK_ne.some
  have hx₀ : x₀ ∈ K := hK_ne.some_mem
  let y : ℕ → ℝ := endpointPos K a b x₀
  let ξ : ℕ → Circle := fun n ↦ arcParam θ₀ (y n)
  let m : ℕ → ℝ := endpointMass K a b ε c
  have hξ_mem : ∀ n, ξ n ∈ F := fun n ↦ hK_img ▸ ⟨y n, endpointPos_mem hx₀ n, rfl⟩
  have hm_nonneg : ∀ n, 0 ≤ m n := fun n ↦ by
    dsimp [m, endpointMass]
    split_ifs
    · exact mul_nonneg (mul_nonneg hc_pos.le (zero_le_one.trans (hε_ge _))) (hL_pos _).le
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg hc_pos.le (zero_le_one.trans (hε_ge _))) (hL_pos _).le
    · exact le_rfl
  have hcm_sum : Summable (fun j ↦ c * (ε j * (b j - a j))) := hεL_sum.mul_left c
  have hm_even_le : ∀ j, m (2 * j) ≤ c * (ε j * (b j - a j)) := fun j ↦
    endpointMass_even_le (mul_nonneg hc_pos.le (mul_nonneg (zero_le_one.trans (hε_ge j))
      (hL_pos j).le))
  have hm_odd_le : ∀ j, m (2 * j + 1) ≤ c * (ε j * (b j - a j)) := fun j ↦
    endpointMass_odd_le (mul_nonneg hc_pos.le (mul_nonneg (zero_le_one.trans (hε_ge j))
      (hL_pos j).le))
  have hm_even_sum : Summable (fun j ↦ m (2 * j)) :=
    hcm_sum.of_nonneg_of_le (fun j ↦ hm_nonneg _) hm_even_le
  have hm_odd_sum : Summable (fun j ↦ m (2 * j + 1)) :=
    hcm_sum.of_nonneg_of_le (fun j ↦ hm_nonneg _) hm_odd_le
  have hm_sum : Summable m := summable_of_even_odd hm_even_sum hm_odd_sum
  have hm_le_one : ∑' n, m n ≤ 1 := by
    rw [← tsum_eq_even_add_odd hm_even_sum hm_odd_sum]
    have h1 : ∑' j, m (2 * j) ≤ c * T := by
      simpa [tsum_mul_left, T] using hm_even_sum.tsum_le_tsum hm_even_le hcm_sum
    have h2 : ∑' j, m (2 * j + 1) ≤ c * T := by
      simpa [tsum_mul_left, T] using hm_odd_sum.tsum_le_tsum hm_odd_le hcm_sum
    have h2cT : 2 * c * T = 1 := by dsimp [c]; field_simp [hT_pos.ne']
    linarith
  refine ⟨ξ, m, hξ_mem, hm_nonneg, hm_sum, hm_le_one, fun M ↦ ?_⟩
  set M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set M' : ℝ := (2 * π + 1) ^ 2 * M₀
  have hM'_pos : 0 < M' := by positivity
  have hcε_tend : Tendsto (fun j ↦ c * ε j) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos hε_tend
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp hcε_tend) M'
  set N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_ge : ∀ j, N ≤ j → M' ≤ c * ε j := fun j hj ↦ hN₀ j (by omega)
  let cN : ℝ := (Finset.range N).inf' (Finset.nonempty_range_iff.mpr hN_pos.ne')
    (fun j ↦ c * ε j * (b j - a j))
  have hcN_pos : 0 < cN := by
    rw [Finset.lt_inf'_iff]
    intro j _
    exact mul_pos (mul_pos hc_pos (lt_of_lt_of_le zero_lt_one (hε_ge j))) (hL_pos j)
  have hcN_le : ∀ j < N, cN ≤ c * ε j * (b j - a j) := fun j hj ↦
    Finset.inf'_le _ (Finset.mem_range.mpr hj)
  have ha_min_mem : sInf K ∈ K := hK_closed.csInf_mem hK_ne ⟨0, fun x hx ↦ (hK_sub hx).1.le⟩
  have hb_max_mem : sSup K ∈ K := hK_closed.csSup_mem hK_ne ⟨1, fun x hx ↦ (hK_sub hx).2.le⟩
  set h₀ : ℝ := min (min (sInf K) (1 - sSup K)) (cN / (2 * M'))
  have hh₀_pos : 0 < h₀ :=
    lt_min (lt_min (hK_sub ha_min_mem).1 (sub_pos.mpr (hK_sub hb_max_mem).2)) (by positivity)
  set R : ℝ := max (1 / 2) (1 - h₀)
  refine ⟨R, ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith)⟩, fun r hr ζ hζF ↦ ?_⟩
  obtain ⟨x, hxK, rfl⟩ := hK_img.symm ▸ hζF
  have hh_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have hh_le : 1 - r ≤ h₀ := by linarith [le_trans (le_max_right _ _) hr.1]
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hr.1)
  have hI_sub : Ioo (x - (1 - r)) (x + (1 - r)) ⊆ Ioo 0 1 := by
    intro u hu
    have hx_lo : sInf K ≤ x := csInf_le ⟨0, fun v hv ↦ (hK_sub hv).1.le⟩ hxK
    have hx_hi : x ≤ sSup K := le_csSup ⟨1, fun v hv ↦ (hK_sub hv).2.le⟩ hxK
    have h1 : h₀ ≤ sInf K := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : h₀ ≤ 1 - sSup K := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h2M : 2 * M' * (1 - r) ≤ cN := by
    have hh_cN : 1 - r ≤ cN / (2 * M') := hh_le.trans (min_le_right _ _)
    exact (le_div_iff₀ (by positivity)).mp hh_cN |> fun h' ↦ by linarith
  have hmass := interval_mass_lower_bound x₀ hK_null hab ha_end hb_end hdisj hV_eq
    hm_nonneg hm_sum hM'_pos hh_pos h2M hN_ge hcN_le hxK hI_sub
  exact poisson_sum_ge_of_interval_mass hm_nonneg hm_sum hr_pos hr.2 (le_max_left M 1) hM₀_pos hmass

end AtomicPoisson

/-- Every nonempty closed null subset `F` of the unit circle supports an atomic measure of total
mass at most `1` whose Poisson integral diverges uniformly to `+∞` on `F` as `r → 1⁻`. -/
theorem exists_atomic_poisson_tendsto_atTop_uniform_of_isCompact_null {F : Set Circle}
    (hF_closed : IsClosed F) (hF_ne : F.Nonempty)
    (hF_null : unitCircleMeasure (((↑) : Circle → ℂ) '' F) = 0) :
    ∃ (ξ : ℕ → Circle) (m : ℕ → ℝ),
      (∀ j, ξ j ∈ F) ∧ (∀ j, 0 ≤ m j) ∧ Summable m ∧ (∑' j, m j ≤ 1) ∧
      ∀ M : ℝ, ∃ R ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ico R 1, ∀ ζ ∈ F,
        M ≤ ∑' j, m j * ((1 - r ^ 2) / ‖(ξ j : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2) := by
  by_cases hF_fin : F.Finite
  · exact exists_atomic_poisson_of_finite hF_fin hF_ne
  · exact exists_atomic_poisson_of_infinite hF_closed hF_ne hF_fin hF_null

end PaperLib.Complex
