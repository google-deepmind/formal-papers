/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.AsymptoticRayleigh
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.MaximalInfinityEigenfunction
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.MorreyZero
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.PQAsymptoticPDE
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.PQEigenfunction
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.SublinearInfinityComparison
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakToViscosity

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Metric `p`-Laplace Flux, Square-Root Conjugation, and Linear Pullbacks

This module collects the pointwise algebra and linear change-of-variables theory for the
metric `p`-Laplace flux vector `metricPLaplaceVec p T ξ = ⟪T ξ, ξ⟫^((p - 2) / 2) • T ξ`
associated with a symmetric positive-definite linear operator `T : E →L[ℝ] E`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### 1. Metric `p`-Laplace Flux, Positive Square Root, and Perturbation Bounds -/

section MetricFlux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The metric `p`-Laplace flux vector `⟪T ξ, ξ⟫^((p - 2) / 2) • T ξ`. -/
def metricPLaplaceVec (p : ℝ) (T : E →L[ℝ] E) (ξ : E) : E :=
  ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) • T ξ

theorem metricPLaplaceVec_def (p : ℝ) (T : E →L[ℝ] E) (ξ : E) :
    metricPLaplaceVec p T ξ = ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) • T ξ := by
  rfl

@[simp]
theorem metricPLaplaceVec_zero (p : ℝ) (T : E →L[ℝ] E) : metricPLaplaceVec p T 0 = 0 := by
  simp [metricPLaplaceVec]

/-- Measurability of `x ↦ metricPLaplaceVec p (G x) (v x)` for any real exponent `p`. -/
theorem aestronglyMeasurable_metricPLaplaceVec {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p : ℝ} {G : α → (E →L[ℝ] E)} {v : α → E}
    (hG : AEStronglyMeasurable G ν) (hv : AEStronglyMeasurable v ν) :
    AEStronglyMeasurable (fun x ↦ metricPLaplaceVec p (G x) (v x)) ν := by
  have hGv : AEStronglyMeasurable (fun x ↦ G x (v x)) ν :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hG.prodMk hv)
  have hq : AEStronglyMeasurable
      (fun x ↦ ⟪G x (v x), v x⟫_ℝ ^ ((p - 2) / 2)) ν :=
    ((hGv.inner hv).aemeasurable.pow_const ((p - 2) / 2)).aestronglyMeasurable
  exact hq.smul hGv

/-- For a symmetric positive-definite operator `T` with quadratic-form bounds `m_G, M_G`, there
exists a symmetric continuous linear equivalence `R : E ≃L[ℝ] E` with `R² = T` that conjugates
`metricPLaplaceVec p T` to the Euclidean `pLaplaceVec p`. -/
theorem exists_symm_sqrt_equiv [FiniteDimensional ℝ E]
    {T : E →L[ℝ] E} {m_G M_G : ℝ} (hm : 0 < m_G)
    (hSym : T.toLinearMap.IsSymmetric)
    (hlo : ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪T ξ, ξ⟫_ℝ)
    (hhi : ∀ ξ, ⟪T ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) :
    ∃ R : E ≃L[ℝ] E,
      (∀ ξ η, ⟪R ξ, η⟫_ℝ = ⟪ξ, R η⟫_ℝ) ∧
      (∀ ξ, R (R ξ) = T ξ) ∧
      (∀ ξ, ‖R ξ‖ ^ 2 = ⟪T ξ, ξ⟫_ℝ) ∧
      (∀ ξ, √m_G * ‖ξ‖ ≤ ‖R ξ‖ ∧ ‖R ξ‖ ≤ √M_G * ‖ξ‖) ∧
      (∀ {p : ℝ}, 1 < p → ∀ ξ, metricPLaplaceVec p T ξ = R (pLaplaceVec p (R ξ))) ∧
      (∀ {p : ℝ}, 1 < p → ∀ ξ η,
        ⟪metricPLaplaceVec p T ξ, η⟫_ℝ = ⟪pLaplaceVec p (R ξ), R η⟫_ℝ) := by
  have hPos : T.toLinearMap.IsPositive :=
    ⟨hSym, fun ξ ↦ by
      simp only [RCLike.re_to_real]
      exact (mul_nonneg hm.le (sq_nonneg _)).trans (hlo ξ)⟩
  set S : E →ₗ[ℝ] E := hPos.sqrt
  have hS_sym : ∀ ξ η, ⟪S ξ, η⟫_ℝ = ⟪ξ, S η⟫_ℝ := fun ξ η ↦
    hPos.sqrt_isSymmetric ξ η
  have hS_sq : ∀ ξ, S (S ξ) = T ξ := fun ξ ↦ by
    change (S ∘ₗ S) ξ = T ξ
    rw [show S ∘ₗ S = T.toLinearMap from hPos.sqrt_sq]
    rfl
  have hS_norm_sq : ∀ ξ, ‖S ξ‖ ^ 2 = ⟪T ξ, ξ⟫_ℝ := fun ξ ↦ by
    simpa [RCLike.re_to_real] using hPos.norm_sqrt_apply_sq ξ
  have hS_inj : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).mpr fun ξ hξ ↦ ?_
    have h0 : ⟪T ξ, ξ⟫_ℝ = 0 := by
      rw [← hS_norm_sq ξ, hξ, norm_zero, zero_pow two_ne_zero]
    have hle : m_G * ‖ξ‖ ^ 2 ≤ 0 := (hlo ξ).trans_eq h0
    have hnorm0 : ‖ξ‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hm) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hS_bij : Function.Bijective S := ⟨hS_inj, LinearMap.injective_iff_surjective.mp hS_inj⟩
  let R : E ≃L[ℝ] E := (LinearEquiv.ofBijective S hS_bij).toContinuousLinearEquiv
  have hR_sym : ∀ ξ η, ⟪R ξ, η⟫_ℝ = ⟪ξ, R η⟫_ℝ := fun ξ η ↦ hS_sym ξ η
  have hR_sq : ∀ ξ, R (R ξ) = T ξ := fun ξ ↦ hS_sq ξ
  have hR_norm_sq : ∀ ξ, ‖R ξ‖ ^ 2 = ⟪T ξ, ξ⟫_ℝ := fun ξ ↦ hS_norm_sq ξ
  refine ⟨R, hR_sym, hR_sq, hR_norm_sq, ?_, ?_, ?_⟩
  · intro ξ
    constructor
    · have h1 : (√m_G * ‖ξ‖) ^ 2 ≤ ‖R ξ‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm.le, hR_norm_sq]
        exact hlo ξ
      exact le_of_sq_le_sq h1 (norm_nonneg _)
    · have h1 : ‖R ξ‖ ^ 2 ≤ M_G * ‖ξ‖ ^ 2 := by rw [hR_norm_sq]; exact hhi ξ
      rcases eq_or_ne ξ 0 with rfl | hξ
      · simp
      · have hM_pos : 0 ≤ M_G := by
          have hpos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
          exact nonneg_of_mul_nonneg_left ((sq_nonneg (‖R ξ‖)).trans h1) hpos
        have h2 : ‖R ξ‖ ^ 2 ≤ (√M_G * ‖ξ‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hM_pos]; exact h1
        exact le_of_sq_le_sq h2 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  · intro p _ ξ
    rw [metricPLaplaceVec, pLaplaceVec_def]
    rw [← hR_norm_sq ξ, ← Real.rpow_natCast ‖R ξ‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℕ) * ((p - 2) / 2) = p - 2 by push_cast; ring, map_smul, hR_sq]
  · intro p _ ξ η
    have h1 : metricPLaplaceVec p T ξ = R (pLaplaceVec p (R ξ)) := by
      rw [metricPLaplaceVec, pLaplaceVec_def]
      rw [← hR_norm_sq ξ, ← Real.rpow_natCast ‖R ξ‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show (2 : ℕ) * ((p - 2) / 2) = p - 2 by push_cast; ring, map_smul, hR_sq]
    rw [h1, hR_sym]

/-- Pointwise `(p - 1)`-growth of `metricPLaplaceVec p T ξ` under SPD bounds. -/
theorem norm_metricPLaplaceVec_le [FiniteDimensional ℝ E] {p m_G M_G : ℝ} (hp : 1 < p)
    (hm : 0 < m_G) (hM : 0 ≤ M_G) {T : E →L[ℝ] E} (hSym : T.toLinearMap.IsSymmetric)
    (hlo : ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪T ξ, ξ⟫_ℝ)
    (hhi : ∀ ξ, ⟪T ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) (ξ : E) :
    ‖metricPLaplaceVec p T ξ‖ ≤ M_G ^ (p / 2) * ‖ξ‖ ^ (p - 1) := by
  obtain ⟨R, _, _, _, hR_bnd, hR_flux, _⟩ := exists_symm_sqrt_equiv hm hSym hlo hhi
  have hp1 : 0 ≤ p - 1 := (sub_pos.mpr hp).le
  have h1 : ‖metricPLaplaceVec p T ξ‖ ≤ √M_G * ‖pLaplaceVec p (R ξ)‖ := by
    rw [hR_flux hp ξ]; exact (hR_bnd _).2
  rw [norm_pLaplaceVec hp] at h1
  have h2 : ‖R ξ‖ ^ (p - 1) ≤ (√M_G * ‖ξ‖) ^ (p - 1) :=
    Real.rpow_le_rpow (norm_nonneg _) (hR_bnd ξ).2 hp1
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)] at h2
  have hsqrt_pow : √M_G * (√M_G) ^ (p - 1) = M_G ^ (p / 2) := by
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · simp [Real.zero_rpow (by linarith : p / 2 ≠ 0)]
    · have hs : 0 < √M_G := Real.sqrt_pos.mpr hM_pos
      rw [mul_comm, ← Real.rpow_add_one hs.ne', sub_add_cancel, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hM_pos.le]
      congr 1; ring
  calc ‖metricPLaplaceVec p T ξ‖
      ≤ √M_G * ((√M_G) ^ (p - 1) * ‖ξ‖ ^ (p - 1)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    _ = (√M_G * (√M_G) ^ (p - 1)) * ‖ξ‖ ^ (p - 1) := by ring
    _ = M_G ^ (p / 2) * ‖ξ‖ ^ (p - 1) := by rw [hsqrt_pow]

/-- Operator-norm bound `‖T ξ‖ ≤ M_G * ‖ξ‖` for symmetric SPD `T`. -/
private lemma norm_apply_le_of_symm_quad_le [FiniteDimensional ℝ E] {m_G M_G : ℝ}
    (hm : 0 < m_G) {T : E →L[ℝ] E} (hSym : T.toLinearMap.IsSymmetric)
    (hlo : ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪T ξ, ξ⟫_ℝ)
    (hhi : ∀ ξ, ⟪T ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) (ξ : E) :
    ‖T ξ‖ ≤ M_G * ‖ξ‖ := by
  obtain ⟨R, _, hR_sq, _, hR_bnd, _, _⟩ := exists_symm_sqrt_equiv hm hSym hlo hhi
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hM_nn : 0 ≤ M_G := by
      have hpos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
      exact nonneg_of_mul_nonneg_left
        ((mul_nonneg hm.le hpos.le).trans ((hlo ξ).trans (hhi ξ))) hpos
    calc ‖T ξ‖ = ‖R (R ξ)‖ := by rw [hR_sq]
      _ ≤ √M_G * ‖R ξ‖ := (hR_bnd _).2
      _ ≤ √M_G * (√M_G * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (hR_bnd ξ).2 (Real.sqrt_nonneg _)
      _ = M_G * ‖ξ‖ := by rw [← mul_assoc, Real.mul_self_sqrt hM_nn]

/-- Mean-value Lipschitz bound for `t ↦ t^s` on `[a, b]` with `0 < a ≤ b`. -/
private lemma abs_rpow_sub_rpow_le_on_Icc {s a b x y : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |x ^ s - y ^ s| ≤ |s| * max (a ^ (s - 1)) (b ^ (s - 1)) * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (x ^ s), abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ s) (Icc x y) := fun t ht ↦
      (Real.continuousAt_rpow_const t s
        (Or.inl (ha.trans_le (hx.1.trans ht.1)).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Ioo x y, HasDerivAt (fun r : ℝ ↦ r ^ s) (s * t ^ (s - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le (hx.1.trans ht.1.le)).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ s)
      (fun t ↦ s * t ^ (s - 1)) hlt hcont hderiv
    have hc_pos : 0 < c := ha.trans_le (hx.1.trans hc.1.le)
    have hca : a ≤ c := hx.1.trans hc.1.le
    have hcb : c ≤ b := hc.2.le.trans hy.2
    have hc_pow : c ^ (s - 1) ≤ max (a ^ (s - 1)) (b ^ (s - 1)) := by
      rcases le_or_gt 0 (s - 1) with hs | hs
      · exact (Real.rpow_le_rpow hc_pos.le hcb hs).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos ha hca hs.le).trans (le_max_left _ _)
    have hdiff : y ^ s - x ^ s = s * c ^ (s - 1) * (y - x) := by
      have hne : y - x ≠ 0 := (sub_pos.mpr hlt).ne'
      field_simp [hne] at hslope
      linarith
    rw [abs_sub_comm (x ^ s), abs_sub_comm x, hdiff, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hc_pos.le _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc_pow (abs_nonneg _)) (abs_nonneg _)

/-- Uniform perturbation estimate for weighted metric `p`-Laplace fluxes:
`‖a₁ • A_{T₁}(ξ) - a₂ • A_{T₂}(ξ)‖` is bounded by
`C_lip * (|a₁ - a₂| + ‖T₁ - T₂‖) * ‖ξ‖^(p - 1)`. -/
theorem norm_smul_metricPLaplaceVec_sub_le [FiniteDimensional ℝ E] {p m_G M_G M_ρ : ℝ}
    (hp : 1 < p) (hm : 0 < m_G) (hM : m_G ≤ M_G) (hMρ : 0 ≤ M_ρ) :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ {a₁ a₂ : ℝ} {T₁ T₂ : E →L[ℝ] E},
        |a₁| ≤ M_ρ → |a₂| ≤ M_ρ →
        T₁.toLinearMap.IsSymmetric → T₂.toLinearMap.IsSymmetric →
        (∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪T₁ ξ, ξ⟫_ℝ) →
        (∀ ξ, ⟪T₁ ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) →
        (∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪T₂ ξ, ξ⟫_ℝ) →
        (∀ ξ, ⟪T₂ ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) →
        ∀ ξ : E,
          ‖a₁ • metricPLaplaceVec p T₁ ξ - a₂ • metricPLaplaceVec p T₂ ξ‖ ≤
            C_lip * (|a₁ - a₂| + ‖T₁ - T₂‖) * ‖ξ‖ ^ (p - 1) := by
  have hM_pos : 0 < M_G := hm.trans_le hM
  set s : ℝ := (p - 2) / 2
  set K₁ : ℝ := M_G ^ (p / 2)
  set K₂ : ℝ := M_ρ * (|s| * max (m_G ^ (s - 1)) (M_G ^ (s - 1)) * M_G +
    max (m_G ^ s) (M_G ^ s))
  set C_lip : ℝ := max K₁ K₂ + 1
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₂_nn : 0 ≤ K₂ := by
    refine mul_nonneg hMρ (add_nonneg ?_ (le_max_of_le_left (Real.rpow_nonneg hm.le _)))
    exact mul_nonneg (mul_nonneg (abs_nonneg _)
      (le_max_of_le_left (Real.rpow_nonneg hm.le _))) hM_pos.le
  refine ⟨C_lip, by linarith [le_max_left K₁ K₂],
    fun {a₁ a₂ T₁ T₂} _ ha₂ hSym₁ hSym₂ hlo₁ hhi₁ hlo₂ hhi₂ ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hξ2_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hξ_pos
    set q₁ := ⟪T₁ ξ, ξ⟫_ℝ / ‖ξ‖ ^ 2
    set q₂ := ⟪T₂ ξ, ξ⟫_ℝ / ‖ξ‖ ^ 2
    have hq₁ : q₁ ∈ Icc m_G M_G :=
      ⟨(le_div_iff₀ hξ2_pos).mpr (hlo₁ ξ), (div_le_iff₀ hξ2_pos).mpr (hhi₁ ξ)⟩
    have hq₂ : q₂ ∈ Icc m_G M_G :=
      ⟨(le_div_iff₀ hξ2_pos).mpr (hlo₂ ξ), (div_le_iff₀ hξ2_pos).mpr (hhi₂ ξ)⟩
    have hq_diff : |q₁ - q₂| ≤ ‖T₁ - T₂‖ := by
      have heq : q₁ - q₂ = ⟪(T₁ - T₂) ξ, ξ⟫_ℝ / ‖ξ‖ ^ 2 := by
        dsimp only [q₁, q₂]
        rw [← sub_div, sub_apply, inner_sub_left]
      rw [heq, abs_div, abs_of_pos hξ2_pos]
      refine (div_le_iff₀ hξ2_pos).mpr ?_
      calc |⟪(T₁ - T₂) ξ, ξ⟫_ℝ|
          ≤ ‖(T₁ - T₂) ξ‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖T₁ - T₂‖ * ‖ξ‖) * ‖ξ‖ :=
            mul_le_mul_of_nonneg_right ((T₁ - T₂).le_opNorm ξ) hξ_pos.le
        _ = ‖T₁ - T₂‖ * ‖ξ‖ ^ 2 := by ring
    have hpow_fac : ∀ {T : E →L[ℝ] E} {q : ℝ},
        0 < q → ⟪T ξ, ξ⟫_ℝ = q * ‖ξ‖ ^ 2 →
        ⟪T ξ, ξ⟫_ℝ ^ s = q ^ s * ‖ξ‖ ^ (p - 2) := fun {T q} hq hEq ↦ by
      rw [hEq, Real.mul_rpow hq.le hξ2_pos.le, ← Real.rpow_natCast ‖ξ‖ 2,
        ← Real.rpow_mul hξ_pos.le]
      congr 2; dsimp only [s]; push_cast; ring
    have hp1_eq : ‖ξ‖ ^ (p - 2) * ‖ξ‖ = ‖ξ‖ ^ (p - 1) := by
      rw [← Real.rpow_add_one hξ_pos.ne']; congr 1; ring
    have hT₁_norm : ‖T₁ ξ‖ ≤ M_G * ‖ξ‖ :=
      norm_apply_le_of_symm_quad_le hm hSym₁ hlo₁ hhi₁ ξ
    have hq₂_pow : q₂ ^ s ≤ max (m_G ^ s) (M_G ^ s) := by
      rcases le_or_gt 0 s with hs | hs
      · exact (Real.rpow_le_rpow (hm.trans_le hq₂.1).le hq₂.2 hs).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hm hq₂.1 hs.le).trans (le_max_left _ _)
    have hflux_diff : ‖metricPLaplaceVec p T₁ ξ - metricPLaplaceVec p T₂ ξ‖ ≤
        (|s| * max (m_G ^ (s - 1)) (M_G ^ (s - 1)) * M_G + max (m_G ^ s) (M_G ^ s)) *
          ‖T₁ - T₂‖ * ‖ξ‖ ^ (p - 1) := by
      have hdecomp : metricPLaplaceVec p T₁ ξ - metricPLaplaceVec p T₂ ξ =
          (⟪T₁ ξ, ξ⟫_ℝ ^ s - ⟪T₂ ξ, ξ⟫_ℝ ^ s) • T₁ ξ +
            ⟪T₂ ξ, ξ⟫_ℝ ^ s • (T₁ - T₂) ξ := by
        simp only [metricPLaplaceVec, s, sub_smul, sub_apply, smul_sub]
        abel
      rw [hdecomp]
      have hpart1 : ‖(⟪T₁ ξ, ξ⟫_ℝ ^ s - ⟪T₂ ξ, ξ⟫_ℝ ^ s) • T₁ ξ‖ ≤
          (|s| * max (m_G ^ (s - 1)) (M_G ^ (s - 1)) * M_G) *
            ‖T₁ - T₂‖ * ‖ξ‖ ^ (p - 1) := by
        rw [norm_smul, Real.norm_eq_abs,
          hpow_fac (hm.trans_le hq₁.1) (div_mul_cancel₀ _ hξ2_pos.ne').symm,
          hpow_fac (hm.trans_le hq₂.1) (div_mul_cancel₀ _ hξ2_pos.ne').symm,
          ← sub_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hξ_pos.le _)]
        have hmv := abs_rpow_sub_rpow_le_on_Icc (s := s) hm hM hq₁ hq₂
        calc |q₁ ^ s - q₂ ^ s| * ‖ξ‖ ^ (p - 2) * ‖T₁ ξ‖
            ≤ (|s| * max (m_G ^ (s - 1)) (M_G ^ (s - 1)) * |q₁ - q₂|) *
                ‖ξ‖ ^ (p - 2) * (M_G * ‖ξ‖) := by gcongr
          _ ≤ (|s| * max (m_G ^ (s - 1)) (M_G ^ (s - 1)) * ‖T₁ - T₂‖) *
                ‖ξ‖ ^ (p - 2) * (M_G * ‖ξ‖) := by gcongr
          _ = (|s| * max (m_G ^ (s - 1)) (M_G ^ (s - 1)) * M_G) * ‖T₁ - T₂‖ *
                (‖ξ‖ ^ (p - 2) * ‖ξ‖) := by ring
          _ = (|s| * max (m_G ^ (s - 1)) (M_G ^ (s - 1)) * M_G) *
                ‖T₁ - T₂‖ * ‖ξ‖ ^ (p - 1) := by rw [hp1_eq]
      have hpart2 : ‖⟪T₂ ξ, ξ⟫_ℝ ^ s • (T₁ - T₂) ξ‖ ≤
          max (m_G ^ s) (M_G ^ s) * ‖T₁ - T₂‖ * ‖ξ‖ ^ (p - 1) := by
        rw [norm_smul, Real.norm_eq_abs,
          hpow_fac (hm.trans_le hq₂.1) (div_mul_cancel₀ _ hξ2_pos.ne').symm,
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hm.trans_le hq₂.1).le _)
            (Real.rpow_nonneg hξ_pos.le _))]
        calc q₂ ^ s * ‖ξ‖ ^ (p - 2) * ‖(T₁ - T₂) ξ‖
            ≤ max (m_G ^ s) (M_G ^ s) * ‖ξ‖ ^ (p - 2) * (‖T₁ - T₂‖ * ‖ξ‖) := by
              gcongr; exact (T₁ - T₂).le_opNorm ξ
          _ = max (m_G ^ s) (M_G ^ s) * ‖T₁ - T₂‖ *
                (‖ξ‖ ^ (p - 2) * ‖ξ‖) := by ring
          _ = max (m_G ^ s) (M_G ^ s) * ‖T₁ - T₂‖ * ‖ξ‖ ^ (p - 1) := by rw [hp1_eq]
      exact (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))
    have hsplit : a₁ • metricPLaplaceVec p T₁ ξ - a₂ • metricPLaplaceVec p T₂ ξ =
        (a₁ - a₂) • metricPLaplaceVec p T₁ ξ +
          a₂ • (metricPLaplaceVec p T₁ ξ - metricPLaplaceVec p T₂ ξ) := by
      rw [sub_smul, smul_sub]; abel
    rw [hsplit]
    have ht1 : ‖(a₁ - a₂) • metricPLaplaceVec p T₁ ξ‖ ≤
        K₁ * |a₁ - a₂| * ‖ξ‖ ^ (p - 1) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |a₁ - a₂| * ‖metricPLaplaceVec p T₁ ξ‖
          ≤ |a₁ - a₂| * (K₁ * ‖ξ‖ ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left
              (norm_metricPLaplaceVec_le hp hm hM_pos.le hSym₁ hlo₁ hhi₁ ξ) (abs_nonneg _)
        _ = K₁ * |a₁ - a₂| * ‖ξ‖ ^ (p - 1) := by ring
    have ht2 : ‖a₂ • (metricPLaplaceVec p T₁ ξ - metricPLaplaceVec p T₂ ξ)‖ ≤
        K₂ * ‖T₁ - T₂‖ * ‖ξ‖ ^ (p - 1) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |a₂| * ‖metricPLaplaceVec p T₁ ξ - metricPLaplaceVec p T₂ ξ‖
          ≤ M_ρ * ((|s| * max (m_G ^ (s - 1)) (M_G ^ (s - 1)) * M_G + max (m_G ^ s) (M_G ^ s)) *
              ‖T₁ - T₂‖ * ‖ξ‖ ^ (p - 1)) :=
            mul_le_mul ha₂ hflux_diff (norm_nonneg _) hMρ
        _ = K₂ * ‖T₁ - T₂‖ * ‖ξ‖ ^ (p - 1) := by dsimp only [K₂]; ring
    have hK₁_le : K₁ ≤ C_lip := (le_max_left K₁ K₂).trans (by linarith)
    have hK₂_le : K₂ ≤ C_lip := (le_max_right K₁ K₂).trans (by linarith)
    calc ‖(a₁ - a₂) • metricPLaplaceVec p T₁ ξ +
            a₂ • (metricPLaplaceVec p T₁ ξ - metricPLaplaceVec p T₂ ξ)‖
        ≤ K₁ * |a₁ - a₂| * ‖ξ‖ ^ (p - 1) +
            K₂ * ‖T₁ - T₂‖ * ‖ξ‖ ^ (p - 1) :=
          (norm_add_le _ _).trans (add_le_add ht1 ht2)
      _ ≤ C_lip * |a₁ - a₂| * ‖ξ‖ ^ (p - 1) +
            C_lip * ‖T₁ - T₂‖ * ‖ξ‖ ^ (p - 1) := by gcongr
      _ = C_lip * (|a₁ - a₂| + ‖T₁ - T₂‖) * ‖ξ‖ ^ (p - 1) := by ring

end MetricFlux

/-! ### 2. Linear Change of Variables for Integrals and `W^{1,p}` -/

section LinearPullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The determinant of a continuous linear equivalence is nonzero. -/
private lemma det_continuousLinearEquiv_ne_zero (R : E ≃L[ℝ] E) :
    LinearMap.det (R : E →ₗ[ℝ] E) ≠ 0 := by
  intro h
  have hcomp : ((R.symm : E →ₗ[ℝ] E).comp (R : E →ₗ[ℝ] E)) = LinearMap.id := by
    ext x; simp
  have h1 : LinearMap.det ((R.symm : E →ₗ[ℝ] E).comp (R : E →ₗ[ℝ] E)) = 1 := by
    rw [hcomp, LinearMap.det_id]
  rw [LinearMap.det_comp, h, mul_zero] at h1
  exact zero_ne_one h1

/-- Change of variables for a set integral under a continuous linear equivalence `R : E ≃L[ℝ] E`
and an additive Haar measure `mu`. -/
theorem setIntegral_comp_continuousLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (R : E ≃L[ℝ] E) (s : Set E) (f : E → F) :
    |LinearMap.det (R : E →ₗ[ℝ] E)| • ∫ y in R ⁻¹' s, f (R y) ∂mu =
      ∫ x in s, f x ∂mu := by
  have hdet : LinearMap.det (R : E →ₗ[ℝ] E) ≠ 0 := det_continuousLinearEquiv_ne_zero R
  have hmap : Measure.map R mu =
      ENNReal.ofReal |(LinearMap.det (R : E →ₗ[ℝ] E))⁻¹| • mu :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar mu hdet
  have h1 := setIntegral_map_equiv (μ := mu) R.toHomeomorph.toMeasurableEquiv f s
  change ∫ x in s, f x ∂Measure.map R mu = ∫ y in R ⁻¹' s, f (R y) ∂mu at h1
  rw [hmap, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at h1
  have habs_ne : |LinearMap.det (R : E →ₗ[ℝ] E)| ≠ 0 := abs_ne_zero.mpr hdet
  rw [← h1, smul_smul, mul_inv_cancel₀ habs_ne, one_smul]

/-- Real-valued form of `setIntegral_comp_continuousLinearEquiv`. -/
private lemma setIntegral_comp_continuousLinearEquiv_real (R : E ≃L[ℝ] E) (s : Set E)
    (f : E → ℝ) :
    |LinearMap.det (R : E →ₗ[ℝ] E)| * ∫ y in R ⁻¹' s, f (R y) ∂mu =
      ∫ x in s, f x ∂mu := by
  simpa only [smul_eq_mul] using setIntegral_comp_continuousLinearEquiv (mu := mu) R s f

/-- Preimage open set `R ⁻¹' V` under a continuous linear equivalence `R`. -/
def preimageOpens (R : E ≃L[ℝ] E) (V : Opens E) : Opens E :=
  ⟨R ⁻¹' (V : Set E), V.isOpen.preimage R.continuous⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem coe_preimageOpens (R : E ≃L[ℝ] E) (V : Opens E) :
    (preimageOpens R V : Set E) = R ⁻¹' (V : Set E) := by
  rfl

/-- Pullback operator `W^{1,p}(V) →L[ℝ] W^{1,p}(R⁻¹ V)` induced by a continuous linear
equivalence `R : E ≃L[ℝ] E`. -/
def w1pCompEquiv {V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (R : E ≃L[ℝ] E) : W1p mu V p →L[ℝ] W1p mu (preimageOpens R V) p :=
  W1p.compL (mu := mu) (U := preimageOpens R V) (V := V) (p := p)
    (R : E → E) hp_top
    (fun x _ ↦ R.hasFDerivAt.differentiableAt.differentiableWithinAt)
    (fun _ _ _ _ h ↦ R.injective h)
    (fun _ hx ↦ hx)
    (L := ‖(R : E →L[ℝ] E)‖) (fun x _ ↦ by rw [ContinuousLinearEquiv.fderiv])
    (c := |LinearMap.det (R : E →ₗ[ℝ] E)|)
    (abs_pos.mpr (det_continuousLinearEquiv_ne_zero R))
    (fun x _ ↦ by rw [ContinuousLinearEquiv.fderiv]; exact le_rfl)

/-- Inverse pullback operator `W^{1,p}(R⁻¹ V) →L[ℝ] W^{1,p}(V)` induced by `R.symm`. -/
def w1pCompEquivInv {V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (R : E ≃L[ℝ] E) : W1p mu (preimageOpens R V) p →L[ℝ] W1p mu V p :=
  W1p.compL (mu := mu) (U := V) (V := preimageOpens R V) (p := p)
    (R.symm : E → E) hp_top
    (fun x _ ↦ R.symm.hasFDerivAt.differentiableAt.differentiableWithinAt)
    (fun _ _ _ _ h ↦ R.symm.injective h)
    (fun x hx ↦ by change R (R.symm x) ∈ (V : Set E); rwa [R.apply_symm_apply])
    (L := ‖(R.symm : E →L[ℝ] E)‖) (fun x _ ↦ by rw [ContinuousLinearEquiv.fderiv])
    (c := |LinearMap.det (R.symm : E →ₗ[ℝ] E)|)
    (abs_pos.mpr (det_continuousLinearEquiv_ne_zero R.symm))
    (fun x _ ↦ by rw [ContinuousLinearEquiv.fderiv]; exact le_rfl)

theorem value_w1pCompEquiv_ae {V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (R : E ≃L[ℝ] E) (u : W1p mu V p) :
    W1p.value (w1pCompEquiv (mu := mu) hp_top R u) =ᵐ[mu.restrict (preimageOpens R V)]
      fun y ↦ W1p.value u (R y) :=
  W1p.value_compL_ae _ _ _ _ _ _ _ _ u

theorem value_w1pCompEquivInv_ae {V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (R : E ≃L[ℝ] E) (u : W1p mu (preimageOpens R V) p) :
    W1p.value (w1pCompEquivInv (mu := mu) hp_top R u) =ᵐ[mu.restrict V]
      fun x ↦ W1p.value u (R.symm x) :=
  W1p.value_compL_ae _ _ _ _ _ _ _ _ u

theorem gradient_w1pCompEquiv_ae_of_symm {V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (R : E ≃L[ℝ] E)
    (hSym : ∀ ξ η, ⟪R ξ, η⟫_ℝ = ⟪ξ, R η⟫_ℝ) (u : W1p mu V p) :
    W1p.gradient (w1pCompEquiv (mu := mu) hp_top R u) =ᵐ[mu.restrict (preimageOpens R V)]
      fun y ↦ R (W1p.gradient u (R y)) := by
  have hadj : (R : E →L[ℝ] E).adjoint = (R : E →L[ℝ] E) := by
    ext ξ
    refine ext_inner_right ℝ fun η ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (hSym ξ η).symm
  filter_upwards [W1p.gradient_compL_ae (mu := mu) (U := preimageOpens R V) (V := V) (p := p)
    (R : E → E) hp_top
    (fun x _ ↦ R.hasFDerivAt.differentiableAt.differentiableWithinAt)
    (fun _ _ _ _ h ↦ R.injective h)
    (fun _ hx ↦ hx)
    (fun x _ ↦ by rw [ContinuousLinearEquiv.fderiv])
    (abs_pos.mpr (det_continuousLinearEquiv_ne_zero R))
    (fun x _ ↦ by rw [ContinuousLinearEquiv.fderiv]; exact le_rfl) u] with y hy
  dsimp only [w1pCompEquiv]
  rw [hy, ContinuousLinearEquiv.fderiv, hadj]
  rfl

theorem w1pCompEquiv_mem_w1p0Submodule {V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (R : E ≃L[ℝ] E) {u : W1p mu V p} (hu : u ∈ w1p0Submodule mu V p) :
    w1pCompEquiv (mu := mu) hp_top R u ∈ w1p0Submodule mu (preimageOpens R V) p :=
  W1p.compL_mem_w1p0Submodule_of_leftInvOn (Ψ := R.symm) _ _ _ _ _ _ _ _
    R.symm.continuous.continuousOn
    (fun x hx ↦ by change R (R.symm x) ∈ (V : Set E); rwa [R.apply_symm_apply])
    (fun y _ ↦ R.symm_apply_apply y) hu

theorem w1pCompEquivInv_mem_w1p0Submodule {V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (R : E ≃L[ℝ] E) {u : W1p mu (preimageOpens R V) p}
    (hu : u ∈ w1p0Submodule mu (preimageOpens R V) p) :
    w1pCompEquivInv (mu := mu) hp_top R u ∈ w1p0Submodule mu V p :=
  W1p.compL_mem_w1p0Submodule_of_leftInvOn (Ψ := R) _ _ _ _ _ _ _ _
    R.continuous.continuousOn (fun _ hx ↦ hx) (fun y _ ↦ R.apply_symm_apply y) hu

theorem w1pCompEquiv_w1pCompEquivInv {V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (R : E ≃L[ℝ] E) (u : W1p mu (preimageOpens R V) p) :
    w1pCompEquiv (mu := mu) hp_top R (w1pCompEquivInv (mu := mu) hp_top R u) = u := by
  have hdet_pos : 0 < |LinearMap.det (R : E →ₗ[ℝ] E)| :=
    abs_pos.mpr (det_continuousLinearEquiv_ne_zero R)
  refine W1p.ext_value (Lp.ext ?_)
  have hmap : (mu.restrict (preimageOpens R V)).map R ≤
      (ENNReal.ofReal |LinearMap.det (R : E →ₗ[ℝ] E)|)⁻¹ • mu.restrict V := by
    have hmapR : Measure.map (R : E → E) mu =
        ENNReal.ofReal |(LinearMap.det (R : E →ₗ[ℝ] E))⁻¹| • mu :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar mu (det_continuousLinearEquiv_ne_zero R)
    have heq : (mu.restrict (preimageOpens R V)).map R =
        ENNReal.ofReal |(LinearMap.det (R : E →ₗ[ℝ] E))⁻¹| • mu.restrict V := by
      change (mu.restrict (R ⁻¹' (V : Set E))).map R = _
      rw [← Measure.restrict_map R.continuous.measurable V.isOpen.measurableSet,
        hmapR, Measure.restrict_smul]
    rw [heq, abs_inv, ENNReal.ofReal_inv_of_pos hdet_pos]
  filter_upwards [value_w1pCompEquiv_ae (mu := mu) hp_top R
      (w1pCompEquivInv (mu := mu) hp_top R u),
    ae_comp_of_map_absolutelyContinuous R.continuous.aemeasurable
      (Measure.absolutelyContinuous_of_le_smul hmap)
      (value_w1pCompEquivInv_ae (mu := mu) hp_top R u)] with y h1 h2
  rw [h1, h2, R.symm_apply_apply]

theorem w1pCompEquivInv_w1pCompEquiv {V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (R : E ≃L[ℝ] E) (u : W1p mu V p) :
    w1pCompEquivInv (mu := mu) hp_top R (w1pCompEquiv (mu := mu) hp_top R u) = u := by
  have hdet_pos : 0 < |LinearMap.det (R.symm : E →ₗ[ℝ] E)| :=
    abs_pos.mpr (det_continuousLinearEquiv_ne_zero R.symm)
  refine W1p.ext_value (Lp.ext ?_)
  have hmap : (mu.restrict V).map R.symm ≤
      (ENNReal.ofReal |LinearMap.det (R.symm : E →ₗ[ℝ] E)|)⁻¹ •
        mu.restrict (preimageOpens R V) := by
    have hmapR : Measure.map (R.symm : E → E) mu =
        ENNReal.ofReal |(LinearMap.det (R.symm : E →ₗ[ℝ] E))⁻¹| • mu :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar mu (det_continuousLinearEquiv_ne_zero R.symm)
    have hpre : R.symm ⁻¹' (preimageOpens R V : Set E) = (V : Set E) := by
      ext x; simp [preimageOpens]
    have heq : (mu.restrict V).map R.symm =
        ENNReal.ofReal |(LinearMap.det (R.symm : E →ₗ[ℝ] E))⁻¹| •
          mu.restrict (preimageOpens R V) := by
      rw [← hpre, ← Measure.restrict_map R.symm.continuous.measurable
        (preimageOpens R V).isOpen.measurableSet, hmapR, Measure.restrict_smul]
    rw [heq, abs_inv, ENNReal.ofReal_inv_of_pos hdet_pos]
  filter_upwards [value_w1pCompEquivInv_ae (mu := mu) hp_top R
      (w1pCompEquiv (mu := mu) hp_top R u),
    ae_comp_of_map_absolutelyContinuous R.symm.continuous.aemeasurable
      (Measure.absolutelyContinuous_of_le_smul hmap)
      (value_w1pCompEquiv_ae (mu := mu) hp_top R u)] with x h1 h2
  rw [h1, h2, R.apply_symm_apply]

/-- Transport of weak `p`-harmonicity across a symmetric continuous linear equivalence `R`:
`h ∈ W^{1,p}(V)` is `T`-`p`-harmonic (`T = R²`) iff `h ∘ R ∈ W^{1,p}(R⁻¹ V)` is Euclidean
weak `p`-harmonic. -/
theorem isWeakPHarmonic_w1pCompEquiv_iff {V : Opens E} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {T : E →L[ℝ] E} (R : E ≃L[ℝ] E)
    (hSym : ∀ ξ η, ⟪R ξ, η⟫_ℝ = ⟪ξ, R η⟫_ℝ)
    (hR_flux : ∀ ξ η,
      ⟪metricPLaplaceVec p T ξ, η⟫_ℝ = ⟪pLaplaceVec p (R ξ), R η⟫_ℝ)
    (h : W1p mu V (ENNReal.ofReal p)) :
    IsWeakPHarmonic (w1pCompEquiv (mu := mu) ENNReal.ofReal_ne_top R h) ↔
      ∀ φ : W1p0 mu V (ENNReal.ofReal p),
        ∫ x in V, ⟪metricPLaplaceVec p T (W1p.gradient h x),
          W1p.gradient (φ : W1p mu V (ENNReal.ofReal p)) x⟫_ℝ ∂mu = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hdet_pos : 0 < |LinearMap.det (R : E →ₗ[ℝ] E)| :=
    abs_pos.mpr (det_continuousLinearEquiv_ne_zero R)
  set U := preimageOpens R V
  have hpair_eq : ∀ φ : W1p mu V (ENNReal.ofReal p),
      |LinearMap.det (R : E →ₗ[ℝ] E)| *
        pLaplacePairing (w1pCompEquiv (mu := mu) ENNReal.ofReal_ne_top R h)
          (w1pCompEquiv (mu := mu) ENNReal.ofReal_ne_top R φ) =
      ∫ x in V, ⟪metricPLaplaceVec p T (W1p.gradient h x), W1p.gradient φ x⟫_ℝ ∂mu := by
    intro φ
    rw [pLaplacePairing_def, ENNReal.toReal_ofReal hp0.le]
    have hae : (fun y ↦ ⟪pLaplaceVec p
            (W1p.gradient (w1pCompEquiv (mu := mu) ENNReal.ofReal_ne_top R h) y),
          W1p.gradient (w1pCompEquiv (mu := mu) ENNReal.ofReal_ne_top R φ) y⟫_ℝ)
        =ᵐ[mu.restrict U]
        fun y ↦ ⟪metricPLaplaceVec p T (W1p.gradient h (R y)),
          W1p.gradient φ (R y)⟫_ℝ := by
      filter_upwards [gradient_w1pCompEquiv_ae_of_symm (mu := mu) ENNReal.ofReal_ne_top R hSym h,
        gradient_w1pCompEquiv_ae_of_symm (mu := mu) ENNReal.ofReal_ne_top R hSym φ] with y hh hφ
      rw [hh, hφ, ← hR_flux]
    rw [integral_congr_ae hae]
    exact setIntegral_comp_continuousLinearEquiv_real (mu := mu) R (V : Set E)
      (fun x ↦ ⟪metricPLaplaceVec p T (W1p.gradient h x), W1p.gradient φ x⟫_ℝ)
  constructor
  · intro hHarm φ
    have hψ_mem := w1pCompEquiv_mem_w1p0Submodule (mu := mu) ENNReal.ofReal_ne_top R φ.property
    have h0 : pLaplacePairing (w1pCompEquiv (mu := mu) ENNReal.ofReal_ne_top R h)
        (w1pCompEquiv (mu := mu) ENNReal.ofReal_ne_top R (φ : W1p mu V (ENNReal.ofReal p))) = 0 :=
      (isWeakPHarmonic_iff.mp hHarm) ⟨_, hψ_mem⟩
    rw [← hpair_eq (φ : W1p mu V (ENNReal.ofReal p)), h0, mul_zero]
  · intro hMet
    refine isWeakPHarmonic_iff.mpr fun ψ ↦ ?_
    let φ : W1p mu V (ENNReal.ofReal p) :=
      w1pCompEquivInv (mu := mu) ENNReal.ofReal_ne_top R (ψ : W1p mu U (ENNReal.ofReal p))
    have hφ_mem : φ ∈ w1p0Submodule mu V (ENNReal.ofReal p) :=
      w1pCompEquivInv_mem_w1p0Submodule (mu := mu) ENNReal.ofReal_ne_top R ψ.property
    have h0 := hMet ⟨φ, hφ_mem⟩
    rw [← hpair_eq φ, w1pCompEquiv_w1pCompEquivInv] at h0
    exact (mul_eq_zero.mp h0).resolve_left hdet_pos.ne'

end LinearPullback

end TauCeti.PDE

end
