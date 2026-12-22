/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.GaussianWick

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Resolvent Operators and Circular Gaussian Integration by Parts

This module constructs the canonical resolvent `(A + s I)⁻¹` (`TauCeti.posResolvent`) of a positive
operator `A` on a finite-dimensional complex Hilbert space at parameter `s > 0`, establishes its
inverse, norm, spectral, and differentiation identities, and proves the circular complex Gaussian
resolvent trace integration-by-parts identity (`TauCeti.integral_resolvent_pow_trace_eq`).

For `x : ι → V →L[ℂ] V`, `S(g) = ∑ i, γ_i x_i`, `A = S† S`, and `B = S S†`, circular complex
Gaussian integration by parts at fixed `s > 0` and integer `k ≥ 0` expresses
`𝔼 tr(A^{k+2} (A + s I)⁻¹)` in terms of `A`, `B`, `(A + s I)⁻¹`, and `(B + s I)⁻¹`, providing the
resolvent kernel identity underlying the real-exponent (`2 ≤ p < ∞`) noncommutative Khintchine
inequality in `PaperLib.Analysis.GammaRadonifying.RealKhintchine`.

## Main declarations

* `TauCeti.posResolvent`: canonical resolvent `(A + s I)⁻¹` for a positive operator `A` on a
  finite-dimensional complex Hilbert space and `s > 0`.
* `TauCeti.posResolvent_comp_left`, `TauCeti.posResolvent_comp_right`,
  `TauCeti.norm_posResolvent_le`, `TauCeti.posResolvent_apply_eigen`,
  `TauCeti.posResolvent_comm_self`, `TauCeti.posResolvent_comm_pow`,
  `TauCeti.adjoint_posResolvent`: algebraic, norm, spectral, and self-adjointness properties of
  `TauCeti.posResolvent`.
* `TauCeti.integral_resolvent_pow_trace_eq`: circular complex Gaussian integration-by-parts trace
  identity for `A^{k+2} (A + s I)⁻¹`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

/-! ### Section 1: Resolvent Inverse and Derivative on Positive Operators -/

section ResolventDeriv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- For a positive operator `A` on a finite-dimensional complex Hilbert space `V` and `s > 0`,
`A + s I` is invertible with continuous inverse satisfying `‖(A + s I)⁻¹‖ ≤ s⁻¹`. -/
private lemma exists_pos_resolvent {A : V →L[ℂ] V} (hA : A.IsPositive) {s : ℝ} (hs : 0 < s) :
    ∃ R : V →L[ℂ] V,
      R.comp (A + (s : ℂ) • ContinuousLinearMap.id ℂ V) = ContinuousLinearMap.id ℂ V ∧
      (A + (s : ℂ) • ContinuousLinearMap.id ℂ V).comp R = ContinuousLinearMap.id ℂ V ∧
      ‖R‖ ≤ s⁻¹ := by
  set M : V →L[ℂ] V := A + (s : ℂ) • ContinuousLinearMap.id ℂ V
  have hlower (u : V) : s * ‖u‖ ≤ ‖M u‖ := by
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
      have hre : s * ‖u‖ ^ 2 ≤ (⟪u, M u⟫_ℂ).re := by
        simp only [M, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
          Complex.add_re, inner_smul_right, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
        have hAu : 0 ≤ (⟪u, A u⟫_ℂ).re := by
          simpa [RCLike.re_eq_complex_re] using hA.re_inner_nonneg_right u
        linarith
      have hcs : (⟪u, M u⟫_ℂ).re ≤ ‖u‖ * ‖M u‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm u (M u))
      have hmul : s * ‖u‖ * ‖u‖ ≤ ‖M u‖ * ‖u‖ := by nlinarith
      exact le_of_mul_le_mul_right hmul hu_pos
  have hinj : Function.Injective (M : V →ₗ[ℂ] V) := by
    intro u₁ u₂ h
    have h0 : M (u₁ - u₂) = 0 := by rw [map_sub, show M u₁ = M u₂ from h, sub_self]
    have hle := hlower (u₁ - u₂)
    rw [h0, norm_zero] at hle
    exact sub_eq_zero.1 (norm_eq_zero.1
      (le_antisymm (nonpos_of_mul_nonpos_right hle hs) (norm_nonneg _)))
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective (M : V →ₗ[ℂ] V)
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  let R : V →L[ℂ] V := e.symm.toLinearMap.toContinuousLinearMap
  have hRL : R.comp M = ContinuousLinearMap.id ℂ V := by ext u; exact e.symm_apply_apply u
  have hLR : M.comp R = ContinuousLinearMap.id ℂ V := by ext u; exact e.apply_symm_apply u
  refine ⟨R, hRL, hLR, ContinuousLinearMap.opNorm_le_bound R (inv_nonneg.2 hs.le) fun u ↦ ?_⟩
  have h1 := hlower (R u)
  rw [show M (R u) = u from congrArg (fun T : V →L[ℂ] V ↦ T u) hLR] at h1
  calc ‖R u‖ = s⁻¹ * (s * ‖R u‖) := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    _ ≤ s⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hs.le)

/-- Canonical resolvent `(A + s I)⁻¹` for a positive operator `A` on finite-dimensional `V`
and `s > 0` (and `0` outside that domain). -/
def posResolvent (A : V →L[ℂ] V) (s : ℝ) : V →L[ℂ] V := by
  classical
  exact if h : A.IsPositive ∧ 0 < s then (exists_pos_resolvent h.1 h.2).choose else 0

/-- Left inverse identity `(A + s I)⁻¹ (A + s I) = I` for `posResolvent`. -/
theorem posResolvent_comp_left {A : V →L[ℂ] V} (hA : A.IsPositive) {s : ℝ} (hs : 0 < s) :
    (posResolvent A s).comp (A + (s : ℂ) • ContinuousLinearMap.id ℂ V) =
      ContinuousLinearMap.id ℂ V := by
  classical
  rw [posResolvent, dite_eq_left ⟨hA, hs⟩]
  exact (exists_pos_resolvent hA hs).choose_spec.1

/-- Right inverse identity `(A + s I) (A + s I)⁻¹ = I` for `posResolvent`. -/
theorem posResolvent_comp_right {A : V →L[ℂ] V} (hA : A.IsPositive) {s : ℝ} (hs : 0 < s) :
    (A + (s : ℂ) • ContinuousLinearMap.id ℂ V).comp (posResolvent A s) =
      ContinuousLinearMap.id ℂ V := by
  classical
  rw [posResolvent, dite_eq_left ⟨hA, hs⟩]
  exact (exists_pos_resolvent hA hs).choose_spec.2.1

/-- Operator-norm bound `‖(A + s I)⁻¹‖ ≤ s⁻¹` for `posResolvent`. -/
theorem norm_posResolvent_le {A : V →L[ℂ] V} (hA : A.IsPositive) {s : ℝ} (hs : 0 < s) :
    ‖posResolvent A s‖ ≤ s⁻¹ := by
  classical
  rw [posResolvent, dite_eq_left ⟨hA, hs⟩]
  exact (exists_pos_resolvent hA hs).choose_spec.2.2

@[simp]
theorem posResolvent_of_nonpos (A : V →L[ℂ] V) {s : ℝ} (hs : s ≤ 0) :
    posResolvent A s = 0 := by
  classical
  rw [posResolvent, dite_eq_right]
  rintro ⟨_, hs'⟩
  linarith

private lemma posResolvent_sub {A₁ A₂ : V →L[ℂ] V} (h₁ : A₁.IsPositive) (h₂ : A₂.IsPositive)
    {s : ℝ} (hs : 0 < s) :
    posResolvent A₁ s - posResolvent A₂ s =
      -((posResolvent A₁ s).comp (A₁ - A₂)).comp (posResolvent A₂ s) := by
  have hL := posResolvent_comp_left h₁ hs
  have hR := posResolvent_comp_right h₂ hs
  have h1 : (posResolvent A₁ s).comp ((A₂ + (s : ℂ) • ContinuousLinearMap.id ℂ V) -
      (A₁ + (s : ℂ) • ContinuousLinearMap.id ℂ V)) =
      (posResolvent A₁ s).comp (A₂ - A₁) := by
    congr 1; ext u; simp
  have h2 : ((posResolvent A₁ s).comp (A₂ - A₁)).comp (posResolvent A₂ s) =
      posResolvent A₁ s - posResolvent A₂ s := by
    rw [← h1, comp_sub, sub_comp, comp_assoc, hR, comp_id, hL, id_comp]
  rw [← h2]
  ext u; simp [sub_eq_add_neg]

private lemma norm_posResolvent_sub_le {A₁ A₂ : V →L[ℂ] V} (h₁ : A₁.IsPositive)
    (h₂ : A₂.IsPositive) {s : ℝ} (hs : 0 < s) :
    ‖posResolvent A₁ s - posResolvent A₂ s‖ ≤ s⁻¹ ^ 2 * ‖A₁ - A₂‖ := by
  rw [posResolvent_sub h₁ h₂ hs, norm_neg]
  calc ‖((posResolvent A₁ s).comp (A₁ - A₂)).comp (posResolvent A₂ s)‖
      ≤ ‖(posResolvent A₁ s).comp (A₁ - A₂)‖ * ‖posResolvent A₂ s‖ := opNorm_comp_le _ _
    _ ≤ (‖posResolvent A₁ s‖ * ‖A₁ - A₂‖) * ‖posResolvent A₂ s‖ :=
        mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (s⁻¹ * ‖A₁ - A₂‖) * s⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_right (norm_posResolvent_le h₁ hs) (norm_nonneg _))
          (norm_posResolvent_le h₂ hs) (norm_nonneg _) (by positivity)
    _ = s⁻¹ ^ 2 * ‖A₁ - A₂‖ := by ring

private lemma continuous_posResolvent_comp {X : Type*} [PseudoMetricSpace X] {f : X → V →L[ℂ] V}
    (hf : Continuous f) (hpos : ∀ x, (f x).IsPositive) {s : ℝ} (hs : 0 < s) :
    Continuous (fun x ↦ posResolvent (f x) s) := by
  refine Metric.continuous_iff.2 fun x₀ ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hf x₀ (ε / (s⁻¹ ^ 2 + 1)) (by positivity)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  rw [dist_eq_norm]
  calc ‖posResolvent (f x) s - posResolvent (f x₀) s‖
      ≤ s⁻¹ ^ 2 * ‖f x - f x₀‖ := norm_posResolvent_sub_le (hpos x) (hpos x₀) hs
    _ ≤ (s⁻¹ ^ 2 + 1) * ‖f x - f x₀‖ := by nlinarith [norm_nonneg (f x - f x₀)]
    _ < (s⁻¹ ^ 2 + 1) * (ε / (s⁻¹ ^ 2 + 1)) :=
        mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using h x hx) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

private lemma hasDerivAt_posResolvent {f : ℝ → V →L[ℂ] V} {f' : V →L[ℂ] V} {t₀ s : ℝ}
    (hs : 0 < s) (hpos : ∀ t, (f t).IsPositive) (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t ↦ posResolvent (f t) s)
      (-((posResolvent (f t₀) s).comp f').comp (posResolvent (f t₀) s)) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont_R : ContinuousAt (fun t ↦ posResolvent (f t) s) t₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ :=
      Metric.continuousAt_iff.1 hf.continuousAt (ε / (s⁻¹ ^ 2 + 1)) (by positivity)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub := norm_posResolvent_sub_le (hpos t) (hpos t₀) hs
    have hlt : ‖f t - f t₀‖ < ε / (s⁻¹ ^ 2 + 1) := by simpa [dist_eq_norm] using h ht
    have h1 : (s⁻¹ ^ 2 + 1) * ‖f t - f t₀‖ < ε :=
      (mul_lt_mul_of_pos_left hlt (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    nlinarith [norm_nonneg (f t - f t₀)]
  have hslope_f : Tendsto (slope f t₀) (𝓝[≠] t₀) (𝓝 f') := hasDerivAt_iff_tendsto_slope.1 hf
  have hslope_R_eq : ∀ t ≠ t₀,
      slope (fun u ↦ posResolvent (f u) s) t₀ t =
        -((posResolvent (f t) s).comp (slope f t₀ t)).comp (posResolvent (f t₀) s) := by
    intro t _
    simp only [slope, vsub_eq_sub, posResolvent_sub (hpos t) (hpos t₀) hs]
    ext u
    rw [smul_neg, neg_apply, neg_apply, smul_apply, comp_apply, comp_apply, comp_apply, comp_apply]
    change -((t - t₀)⁻¹ • (posResolvent (f t) s) (((f t - f t₀) (posResolvent (f t₀) s u)))) =
      -(posResolvent (f t) s (((t - t₀)⁻¹ • (f t - f t₀)) (posResolvent (f t₀) s u)))
    rw [smul_apply, ContinuousLinearMap.map_smul_of_tower]
  have hcompL : Continuous (fun p : (V →L[ℂ] V) × (V →L[ℂ] V) ↦ p.1.comp p.2) :=
    (ContinuousLinearMap.compL ℂ V V V).continuous₂
  have h1 : Tendsto (fun t ↦ (posResolvent (f t) s, slope f t₀ t)) (𝓝[≠] t₀)
      (𝓝 (posResolvent (f t₀) s, f')) :=
    (hcont_R.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hslope_f
  have h3 : Continuous (fun T : V →L[ℂ] V ↦ -(T.comp (posResolvent (f t₀) s))) :=
    ((ContinuousLinearMap.compL ℂ V V V).flip (posResolvent (f t₀) s)).continuous.neg
  refine ((h3.tendsto _).comp ((hcompL.tendsto _).comp h1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hslope_R_eq t ht).symm

/-- Action of `posResolvent A s` on an eigenvector `A u = lam • u` (`lam ≥ 0`, `s > 0`). -/
theorem posResolvent_apply_eigen {A : V →L[ℂ] V} (hA : A.IsPositive) {s lam : ℝ}
    (hs : 0 < s) (hlam : 0 ≤ lam) {u : V} (hu : A u = (lam : ℂ) • u) :
    posResolvent A s u = (((lam + s)⁻¹ : ℝ) : ℂ) • u := by
  have hM : (A + (s : ℂ) • ContinuousLinearMap.id ℂ V) u = ((lam + s : ℝ) : ℂ) • u := by
    simp [hu, add_smul, Complex.ofReal_add]
  have hRL := congrArg (fun T : V →L[ℂ] V ↦ T u) (posResolvent_comp_left hA hs)
  simp only [comp_apply, ContinuousLinearMap.id_apply, hM, map_smul] at hRL
  have hmul := congrArg (fun w : V ↦ (((lam + s)⁻¹ : ℝ) : ℂ) • w) hRL
  simp only [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (show lam + s ≠ 0 by linarith),
    Complex.ofReal_one, one_smul] at hmul
  exact hmul

/-- `posResolvent A s` commutes with `A`. -/
theorem posResolvent_comm_self {A : V →L[ℂ] V} (hA : A.IsPositive) {s : ℝ} (hs : 0 < s) :
    (posResolvent A s).comp A = A.comp (posResolvent A s) := by
  have hdiff : (posResolvent A s).comp (A + (s : ℂ) • ContinuousLinearMap.id ℂ V) =
      (A + (s : ℂ) • ContinuousLinearMap.id ℂ V).comp (posResolvent A s) :=
    (posResolvent_comp_left hA hs).trans (posResolvent_comp_right hA hs).symm
  ext u
  have hu := congrArg (fun T : V →L[ℂ] V ↦ T u) hdiff
  simp only [comp_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add,
    map_smul] at hu
  exact add_right_cancel hu

/-- `posResolvent A s` commutes with every power `A ^ k`. -/
theorem posResolvent_comm_pow {A : V →L[ℂ] V} (hA : A.IsPositive) {s : ℝ} (hs : 0 < s)
    (k : ℕ) : (posResolvent A s).comp (A ^ k) = (A ^ k).comp (posResolvent A s) := by
  induction k with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ← comp_assoc, posResolvent_comm_self hA hs,
      comp_assoc, ih, ← comp_assoc]

/-- `posResolvent A s` is self-adjoint when `A` is positive and `s > 0`. -/
theorem adjoint_posResolvent [CompleteSpace V] {A : V →L[ℂ] V} (hA : A.IsPositive) {s : ℝ}
    (hs : 0 < s) : adjoint (posResolvent A s) = posResolvent A s := by
  have hM_adj : adjoint (A + (s : ℂ) • ContinuousLinearMap.id ℂ V) =
      A + (s : ℂ) • ContinuousLinearMap.id ℂ V := by
    rw [map_add, hA.isSelfAdjoint.adjoint_eq, map_smulₛₗ, Complex.conj_ofReal,
      ContinuousLinearMap.adjoint_id]
  have h1 : (adjoint (posResolvent A s)).comp (A + (s : ℂ) • ContinuousLinearMap.id ℂ V) =
      ContinuousLinearMap.id ℂ V := by
    rw [← hM_adj, ← adjoint_comp, posResolvent_comp_right hA hs, ContinuousLinearMap.adjoint_id]
  calc adjoint (posResolvent A s)
      = (adjoint (posResolvent A s)).comp (ContinuousLinearMap.id ℂ V) := (comp_id _).symm
    _ = (adjoint (posResolvent A s)).comp
          ((A + (s : ℂ) • ContinuousLinearMap.id ℂ V).comp (posResolvent A s)) := by
        rw [posResolvent_comp_right hA hs]
    _ = ((adjoint (posResolvent A s)).comp
          (A + (s : ℂ) • ContinuousLinearMap.id ℂ V)).comp (posResolvent A s) :=
        (comp_assoc _ _ _).symm
    _ = posResolvent A s := by rw [h1, id_comp]

private lemma posResolvent_comp_adjoint_self [CompleteSpace V] {S : V →L[ℂ] V} {s : ℝ}
    (hs : 0 < s) :
    S.comp (posResolvent ((adjoint S).comp S) s) =
      (posResolvent (S.comp (adjoint S)) s).comp S := by
  set A := (adjoint S).comp S
  set B := S.comp (adjoint S)
  have hA : A.IsPositive := isPositive_adjoint_comp_self S
  have hB : B.IsPositive := by
    simp [B]
  have hinter : (B + (s : ℂ) • ContinuousLinearMap.id ℂ V).comp S =
      S.comp (A + (s : ℂ) • ContinuousLinearMap.id ℂ V) := by
    ext u; simp [A, B]
  calc S.comp (posResolvent A s)
      = (ContinuousLinearMap.id ℂ V).comp (S.comp (posResolvent A s)) := (id_comp _).symm
    _ = ((posResolvent B s).comp (B + (s : ℂ) • ContinuousLinearMap.id ℂ V)).comp
          (S.comp (posResolvent A s)) := by rw [posResolvent_comp_left hB hs]
    _ = (posResolvent B s).comp (((B + (s : ℂ) • ContinuousLinearMap.id ℂ V).comp S).comp
          (posResolvent A s)) := by simp only [comp_assoc]
    _ = (posResolvent B s).comp ((S.comp (A + (s : ℂ) • ContinuousLinearMap.id ℂ V)).comp
          (posResolvent A s)) := by rw [hinter]
    _ = (posResolvent B s).comp (S.comp ((A + (s : ℂ) • ContinuousLinearMap.id ℂ V).comp
          (posResolvent A s))) := by simp only [comp_assoc]
    _ = (posResolvent B s).comp S := by rw [posResolvent_comp_right hA hs, comp_id]

omit [FiniteDimensional ℂ V] in
private lemma hasDerivAt_comp_clm {f g : ℝ → V →L[ℂ] V} {f' g' : V →L[ℂ] V} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t ↦ (f t).comp (g t)) (f'.comp (g t₀) + (f t₀).comp g') t₀ := by
  let toR : (V →L[ℂ] V) →L[ℝ] (V →L[ℝ] V) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ T.restrictScalars ℝ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 (fun T ↦ by simp only [one_mul]; exact (T.norm_restrictScalars (𝕜' := ℝ)).le)
  have hcomp := (toR.hasFDerivAt.comp_hasDerivAt t₀ hf).clm_comp
    (toR.hasFDerivAt.comp_hasDerivAt t₀ hg)
  rw [hasDerivAt_iff_tendsto_slope] at hcomp ⊢
  refine Metric.tendsto_nhds.2 fun ε hε ↦ (Metric.tendsto_nhds.1 hcomp ε hε).mono fun t ht ↦ ?_
  rw [dist_eq_norm] at ht ⊢
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    fun u ↦ ?_) ht
  have hslope_eq : (slope (fun s ↦ (f s).comp (g s)) t₀ t -
      (f'.comp (g t₀) + (f t₀).comp g')) u =
      (slope (fun s ↦ (toR ∘ f) s ∘SL (toR ∘ g) s) t₀ t -
        (toR f' ∘SL (toR ∘ g) t₀ + (toR ∘ f) t₀ ∘SL toR g')) u := by
    simp only [slope, vsub_eq_sub, sub_apply, smul_apply, add_apply, comp_apply,
      Function.comp_apply, toR, LinearMap.mkContinuous_apply]
    rfl
  rw [hslope_eq]
  exact ContinuousLinearMap.le_opNorm _ u

omit [FiniteDimensional ℂ V] in
private lemma hasDerivAt_pow_clm {f : ℝ → V →L[ℂ] V} {f' : V →L[ℂ] V} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (n : ℕ) :
    HasDerivAt (fun t ↦ f t ^ n)
      (∑ r ∈ Finset.range n, ((f t₀ ^ r).comp f').comp (f t₀ ^ (n - 1 - r))) t₀ := by
  induction n with
  | zero =>
    simpa only [pow_zero, Finset.range_zero, Finset.sum_empty] using
      hasDerivAt_const t₀ (1 : V →L[ℂ] V)
  | succ n ih =>
    have hmul := hasDerivAt_comp_clm ih hf
    have hrew : (fun t ↦ f t ^ (n + 1)) = fun t ↦ (f t ^ n).comp (f t) := by
      ext t; rw [pow_succ, ContinuousLinearMap.mul_def]
    rw [hrew]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      ContinuousLinearMap.one_def, comp_id]
    congr 1
    ext u
    simp only [comp_apply, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r < n := Finset.mem_range.1 hr
    have hsub : n - r = (n - 1 - r) + 1 := by omega
    rw [hsub, pow_succ, ContinuousLinearMap.mul_def, comp_apply]

/-- Continuous `ℂ`-linear trace functional on `V →L[ℂ] V` (`FiniteDimensional ℂ V`). -/
private def finTraceCLM [CompleteSpace V] : (V →L[ℂ] V) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ T.operatorTrace
      map_add' := fun T₁ T₂ ↦ by
        have h1 : T₁ ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge V V).finiteSubmodule := by
          rw [← OperatorIdealFamily.schatten_one]
          exact mem_schatten_of_finiteRank 1 le_rfl inferInstance
        have h2 : T₂ ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge V V).finiteSubmodule := by
          rw [← OperatorIdealFamily.schatten_one]
          exact mem_schatten_of_finiteRank 1 le_rfl inferInstance
        exact ContinuousLinearMap.operatorTrace_add
          (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass h1 _)
          (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass h2 _)
      map_smul' := fun c T ↦ ContinuousLinearMap.operatorTrace_smul c T }

private lemma finTraceCLM_apply [CompleteSpace V] (T : V →L[ℂ] V) :
    finTraceCLM T = T.operatorTrace := rfl

private lemma operatorTrace_comp_comm_fin [CompleteSpace V] (S T : V →L[ℂ] V) :
    (S.comp T).operatorTrace = (T.comp S).operatorTrace := by
  have hS : S ∈ ((OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge V V).finiteSubmodule :=
    mem_schatten_of_finiteRank 2 one_le_two inferInstance
  have hT : T ∈ ((OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge V V).finiteSubmodule :=
    mem_schatten_of_finiteRank 2 one_le_two inferInstance
  exact operatorTrace_comp_comm_of_holder one_le_two one_le_two (by norm_num) hS hT

end ResolventDeriv

/-! ### Section 2: Resolvent Gaussian Integration by Parts on Finite-Dimensional Hilbert Spaces -/

section ResolventGaussianIBP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]

/-- **Circular complex Gaussian integration by parts for a `ℂ`-valued smooth function** on
`EuclideanSpace ℝ (ι × Fin 2)`: if `F` is differentiable along every coordinate with integrable
`g q • F g` and partial derivatives `D_q F g`, then
`𝔼[conj(γ_j) F] = 𝔼[(1/√2) ∂_{j,0} F - (i/√2) ∂_{j,1} F]`. -/
private lemma integral_conj_circGauss_mul_eq_wirtinger {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (F : EuclideanSpace ℝ (ι × Fin 2) → ℂ)
    (D0 D1 : EuclideanSpace ℝ (ι × Fin 2) → ℂ)
    (hD0 : ∀ (x : (ι × Fin 2) → ℝ),
      HasDerivAt (fun r : ℝ ↦ F (WithLp.toLp 2 (Function.update x (j, 0) r)))
        (D0 (WithLp.toLp 2 x)) (x (j, 0)))
    (hD1 : ∀ (x : (ι × Fin 2) → ℝ),
      HasDerivAt (fun r : ℝ ↦ F (WithLp.toLp 2 (Function.update x (j, 1) r)))
        (D1 (WithLp.toLp 2 x)) (x (j, 1)))
    (hF0 : Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ (g (j, 0) : ℂ) * F g)
      (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))))
    (hF1 : Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ (g (j, 1) : ℂ) * F g)
      (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))))
    (hInt0 : Integrable D0 (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))))
    (hInt1 : Integrable D1 (stdGaussian (EuclideanSpace ℝ (ι × Fin 2)))) :
    let μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
    ∫ g, conj (circGauss g j) * F g ∂μ =
      (1 / √2 : ℂ) * (∫ g, D0 g ∂μ) - (Complex.I / √2) * (∫ g, D1 g ∂μ) := by
  classical
  intro μ
  set ν : Measure ((ι × Fin 2) → ℝ) := Measure.pi fun _ : ι × Fin 2 ↦ gaussianReal 0 1
  have hmap : ν.map (WithLp.toLp 2) = μ := map_pi_eq_stdGaussian
  have hmeas_toLp :
      AEMeasurable (WithLp.toLp 2 : ((ι × Fin 2) → ℝ) → EuclideanSpace ℝ (ι × Fin 2)) ν :=
    (PiLp.continuous_toLp 2 _).aemeasurable
  have hcoord (q : ι × Fin 2) (Dq : EuclideanSpace ℝ (ι × Fin 2) → ℂ)
      (hDq : ∀ x : (ι × Fin 2) → ℝ,
        HasDerivAt (fun r : ℝ ↦ F (WithLp.toLp 2 (Function.update x q r)))
          (Dq (WithLp.toLp 2 x)) (x q))
      (hFq : Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ (g q : ℂ) * F g) μ)
      (hIntq : Integrable Dq μ) :
      ∫ g, (g q : ℂ) * F g ∂μ = ∫ g, Dq g ∂μ := by
    have hL : ∫ g, (g q : ℂ) * F g ∂μ = ∫ x, (x q : ℂ) * F (WithLp.toLp 2 x) ∂ν := by
      rw [← hmap, integral_map hmeas_toLp (hmap ▸ hFq.aestronglyMeasurable)]
    have hR : ∫ g, Dq g ∂μ = ∫ x, Dq (WithLp.toLp 2 x) ∂ν := by
      rw [← hmap, integral_map hmeas_toLp (hmap ▸ hIntq.aestronglyMeasurable)]
    rw [hL, hR]
    have hint_xF : Integrable (fun x : (ι × Fin 2) → ℝ ↦ (x q : ℂ) * F (WithLp.toLp 2 x)) ν :=
      ((integrable_map_measure (hmap ▸ hFq.aestronglyMeasurable) hmeas_toLp).1 (hmap ▸ hFq)).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hint_D : Integrable (fun x : (ι × Fin 2) → ℝ ↦ Dq (WithLp.toLp 2 x)) ν :=
      ((integrable_map_measure (hmap ▸ hIntq.aestronglyMeasurable) hmeas_toLp).1
        (hmap ▸ hIntq)).congr (Eventually.of_forall fun _ ↦ rfl)
    let p_pred : ι × Fin 2 → Prop := (· = q)
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι × Fin 2 ↦ ℝ) p_pred
    have hmp := measurePreserving_piEquivPiSubtypeProd
      (fun _ : ι × Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)) p_pred
    let _ : Unique (Subtype p_pred) :=
      { default := ⟨q, rfl⟩, uniq := fun ⟨_, h⟩ ↦ Subtype.ext h }
    let e1 : (Subtype p_pred → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Subtype p_pred) ℝ
    have hmp1 := measurePreserving_funUnique (gaussianReal 0 1 : Measure ℝ) (Subtype p_pred)
    have hpi_eq : @Measure.pi (Subtype p_pred) (fun _ ↦ ℝ) (Subtype.fintype p_pred) _
        (fun _ ↦ (gaussianReal 0 1 : Measure ℝ)) =
        @Measure.pi (Subtype p_pred) (fun _ ↦ ℝ) _ _
          (fun _ ↦ (gaussianReal 0 1 : Measure ℝ)) := by
      congr 1; exact Subsingleton.elim _ _
    rw [hpi_eq] at hmp
    set μ_rest : Measure ({q' : ι × Fin 2 // ¬ p_pred q'} → ℝ) :=
      Measure.pi fun _ ↦ (gaussianReal 0 1 : Measure ℝ)
    let E_full : ((ι × Fin 2) → ℝ) ≃ᵐ ℝ × ({q' : ι × Fin 2 // ¬ p_pred q'} → ℝ) :=
      e.trans (e1.prodCongr (MeasurableEquiv.refl _))
    have hmp_full : MeasurePreserving E_full ν ((gaussianReal 0 1).prod μ_rest) :=
      (hmp1.prod (MeasurePreserving.id μ_rest)).comp hmp
    have hmp_symm : MeasurePreserving E_full.symm ((gaussianReal 0 1).prod μ_rest) ν :=
      hmp_full.symm E_full
    have hsymm_at_q (r : ℝ) (y : {q' : ι × Fin 2 // ¬ p_pred q'} → ℝ) :
        E_full.symm (r, y) q = r := by
      change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι × Fin 2 ↦ ℝ) p_pred).symm
        ((MeasurableEquiv.funUnique (Subtype p_pred) ℝ).symm r, y) q = r
      simp [p_pred]
    have hsymm_update (r : ℝ) (y : {q' : ι × Fin 2 // ¬ p_pred q'} → ℝ) (r' : ℝ) :
        Function.update (E_full.symm (r, y)) q r' = E_full.symm (r', y) := by
      ext q'
      by_cases hq' : q' = q
      · subst hq'; rw [Function.update_self, hsymm_at_q]
      · rw [Function.update_of_ne hq']
        change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι × Fin 2 ↦ ℝ) p_pred).symm
          ((MeasurableEquiv.funUnique (Subtype p_pred) ℝ).symm r, y) q' =
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι × Fin 2 ↦ ℝ) p_pred).symm
            ((MeasurableEquiv.funUnique (Subtype p_pred) ℝ).symm r', y) q'
        simp [p_pred, hq']
    have hint_xF_prod : Integrable
        (fun p : ℝ × ({q' : ι × Fin 2 // ¬ p_pred q'} → ℝ) ↦
          p.1 • F (WithLp.toLp 2 (E_full.symm p))) ((gaussianReal 0 1).prod μ_rest) := by
      have h := hmp_symm.integrable_comp_of_integrable hint_xF
      exact h.congr (Eventually.of_forall fun ⟨r, y⟩ ↦ by
        dsimp only [Function.comp_def]; rw [hsymm_at_q, Complex.real_smul])
    have hint_D_prod : Integrable
        (fun p : ℝ × ({q' : ι × Fin 2 // ¬ p_pred q'} → ℝ) ↦
          Dq (WithLp.toLp 2 (E_full.symm p))) ((gaussianReal 0 1).prod μ_rest) :=
      hmp_symm.integrable_comp_of_integrable hint_D
    rw [← hmp_symm.integral_comp', ← hmp_symm.integral_comp']
    have hL_eq : (∫ p, ((E_full.symm p) q : ℂ) * F (WithLp.toLp 2 (E_full.symm p))
        ∂(gaussianReal 0 1).prod μ_rest) =
        ∫ y, (∫ r, r • F (WithLp.toLp 2 (E_full.symm (r, y))) ∂gaussianReal 0 1) ∂μ_rest := by
      have hcongr : (fun p : ℝ × _ ↦ ((E_full.symm p) q : ℂ) * F (WithLp.toLp 2 (E_full.symm p))) =
          (fun p ↦ p.1 • F (WithLp.toLp 2 (E_full.symm p))) := by
        ext ⟨r, y⟩; rw [hsymm_at_q, Complex.real_smul]
      rw [hcongr, integral_prod_symm _ hint_xF_prod]
    have hR_eq : (∫ p, Dq (WithLp.toLp 2 (E_full.symm p)) ∂(gaussianReal 0 1).prod μ_rest) =
        ∫ y, (∫ r, Dq (WithLp.toLp 2 (E_full.symm (r, y))) ∂gaussianReal 0 1) ∂μ_rest :=
      integral_prod_symm _ hint_D_prod
    rw [hL_eq, hR_eq]
    have hae_xF : ∀ᵐ y ∂μ_rest,
        Integrable (fun r : ℝ ↦ (r - 0) • F (WithLp.toLp 2 (E_full.symm (r, y))))
          (gaussianReal 0 1) :=
      (Integrable.prod_left_ae hint_xF_prod).mono fun y hy ↦ by simpa only [sub_zero] using hy
    have hae_D : ∀ᵐ y ∂μ_rest,
        Integrable (fun r : ℝ ↦ Dq (WithLp.toLp 2 (E_full.symm (r, y)))) (gaussianReal 0 1) :=
      Integrable.prod_left_ae hint_D_prod
    refine integral_congr_ae ((hae_xF.and hae_D).mono fun y ⟨hy_xF, hy_D⟩ ↦ ?_)
    have hdiff_y : Differentiable ℝ (fun r : ℝ ↦ F (WithLp.toLp 2 (E_full.symm (r, y)))) :=
      fun r ↦ by
        have hd := hDq (E_full.symm (r, y))
        rw [hsymm_at_q] at hd
        exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun r' ↦ by
          dsimp only; rw [hsymm_update])).differentiableAt
    have hder_eq : deriv (fun r : ℝ ↦ F (WithLp.toLp 2 (E_full.symm (r, y)))) =
        fun r ↦ Dq (WithLp.toLp 2 (E_full.symm (r, y))) := by
      ext r
      have hd := hDq (E_full.symm (r, y))
      rw [hsymm_at_q] at hd
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun r' ↦ by
        dsimp only; rw [hsymm_update])).deriv
    have hibp := TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
      0 1 (fun r : ℝ ↦ F (WithLp.toLp 2 (E_full.symm (r, y)))) hdiff_y hy_xF (hder_eq ▸ hy_D)
    simpa [hder_eq] using hibp
  have hcomb : ∫ g, conj (circGauss g j) * F g ∂μ =
      (1 / √2 : ℂ) * (∫ g, (g (j, 0) : ℂ) * F g ∂μ) -
        (Complex.I / √2) * (∫ g, (g (j, 1) : ℂ) * F g ∂μ) := by
    have hpt (g : EuclideanSpace ℝ (ι × Fin 2)) :
        conj (circGauss g j) * F g =
          (1 / √2 : ℂ) * ((g (j, 0) : ℂ) * F g) - (Complex.I / √2) * ((g (j, 1) : ℂ) * F g) := by
      simp only [circGauss_def, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    simp_rw [hpt]
    rw [integral_sub (hF0.const_mul _) (hF1.const_mul _), integral_const_mul, integral_const_mul]
  rw [hcomb, hcoord (j, 0) D0 hD0 hF0 hInt0, hcoord (j, 1) D1 hD1 hF1 hInt1]

private lemma norm_circGauss_le {ι : Type*} [Fintype ι] (g : EuclideanSpace ℝ (ι × Fin 2))
    (i : ι) : ‖circGauss g i‖ ≤ ‖g‖ := by
  have h0 : |g (i, 0)| ≤ ‖g‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le g (i, (0 : Fin 2))
  have h1 : |g (i, 1)| ≤ ‖g‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le g (i, (1 : Fin 2))
  have hsq : ‖circGauss g i‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [circGauss_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show ‖(g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)‖ ^ 2 =
        g (i, 0) ^ 2 + g (i, 1) ^ 2 by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]]
    have hs0 : g (i, 0) ^ 2 ≤ ‖g‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hs1 : g (i, 1) ^ 2 ≤ ‖g‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg g)

private lemma integrable_stdGaussian_of_poly {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ (ι × Fin 2) → ℂ} (hf_cont : Continuous f) (N : ℕ) (C : ℝ)
    (hbound : ∀ g, ‖f g‖ ≤ C * ‖g‖ ^ N) :
    Integrable f (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) := by
  have hint_pow : Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ ‖g‖ ^ N)
      (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) := by
    by_cases hN : N = 0
    · subst hN; simp
    · exact (IsGaussian.memLp_id _ N (ENNReal.natCast_ne_top _)).integrable_norm_pow hN
  exact (hint_pow.const_mul C).mono' hf_cont.aestronglyMeasurable (Eventually.of_forall hbound)

private lemma integrable_stdGaussian_of_two_poly {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ (ι × Fin 2) → ℂ} (hf_cont : Continuous f) (N₁ N₂ : ℕ) (C : ℝ)
    (hbound : ∀ g, ‖f g‖ ≤ C * (‖g‖ ^ N₁ + ‖g‖ ^ N₂)) :
    Integrable f (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) := by
  have hint_pow (N : ℕ) : Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ ‖g‖ ^ N)
      (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) := by
    by_cases hN : N = 0
    · subst hN; simp
    · exact (IsGaussian.memLp_id _ N (ENNReal.natCast_ne_top _)).integrable_norm_pow hN
  exact (((hint_pow N₁).add (hint_pow N₂)).const_mul C).mono' hf_cont.aestronglyMeasurable
    (Eventually.of_forall hbound)

omit [CompleteSpace V] [FiniteDimensional ℂ V] in
private lemma norm_pow_clm_le_of_sq {T : V →L[ℂ] V} {C r : ℝ}
    (hT : ‖T‖ ≤ C ^ 2 * r ^ 2) (n : ℕ) :
    ‖T ^ n‖ ≤ C ^ (2 * n) * r ^ (2 * n) := by
  by_cases hn : n = 0
  · subst hn
    simp only [pow_zero, mul_zero, mul_one, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  · calc ‖T ^ n‖ ≤ ‖T‖ ^ n := norm_pow_le' _ (Nat.pos_of_ne_zero hn)
      _ ≤ (C ^ 2 * r ^ 2) ^ n := pow_le_pow_left₀ (norm_nonneg _) hT n
      _ = C ^ (2 * n) * r ^ (2 * n) := by rw [mul_pow, ← pow_mul, ← pow_mul]

/-- Pointwise cyclic trace rearrangement of the Wirtinger derivative sum in
`integral_resolvent_pow_trace_eq`. -/
private lemma sum_wirtinger_resolvent_trace_eq {ι : Type*} [Fintype ι]
    (x : ι → V →L[ℂ] V) (S : V →L[ℂ] V) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    let A := (adjoint S).comp S
    let B := S.comp (adjoint S)
    let RAg := posResolvent A s
    let RBg := posResolvent B s
    ∑ j : ι, finTraceCLM
      (((((adjoint (x j)).comp (x j)).comp (A ^ (k + 1))).comp RAg) +
        (∑ r ∈ Finset.range (k + 1),
          ((((adjoint (x j)).comp S).comp
            (((A ^ r).comp ((adjoint S).comp (x j))).comp (A ^ (k - r)))).comp RAg)) -
        ((((adjoint (x j)).comp S).comp (A ^ (k + 1))).comp
          (((RAg.comp ((adjoint S).comp (x j))).comp RAg)))) =
      ((∑ r ∈ Finset.range (k + 1),
          ((A ^ (k - r)).comp
            (∑ j, ((adjoint (x j)).comp (B ^ (r + 1))).comp (x j))).comp RAg) +
        (((A ^ (k + 1)).comp RAg).comp (∑ j, (adjoint (x j)).comp (x j))) -
        (RAg.comp (∑ j, ((adjoint (x j)).comp ((B ^ (k + 2)).comp RBg)).comp
          (x j)))).operatorTrace := by
  intro A B RAg RBg
  have hA_pos : A.IsPositive := isPositive_adjoint_comp_self S
  have hB_pos : B.IsPositive := by
    simp [B]
  have hcommA (n : ℕ) : RAg.comp (A ^ n) = (A ^ n).comp RAg :=
    posResolvent_comm_pow hA_pos hs n
  have hinter_pow (n : ℕ) : S.comp (A ^ n) = (B ^ n).comp S := by
    induction n with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ n ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ← comp_assoc, show S.comp A = B.comp S from by ext u; simp [A, B],
        comp_assoc, ih, ← comp_assoc]
  have hinter_R : S.comp RAg = RBg.comp S := posResolvent_comp_adjoint_self hs
  have hterm_j (j : ι) :
      finTraceCLM
        (((((adjoint (x j)).comp (x j)).comp (A ^ (k + 1))).comp RAg) +
          (∑ r ∈ Finset.range (k + 1),
            ((((adjoint (x j)).comp S).comp
              (((A ^ r).comp ((adjoint S).comp (x j))).comp (A ^ (k - r)))).comp RAg)) -
          ((((adjoint (x j)).comp S).comp (A ^ (k + 1))).comp
            (((RAg.comp ((adjoint S).comp (x j))).comp RAg)))) =
        (∑ r ∈ Finset.range (k + 1),
          finTraceCLM (((A ^ (k - r)).comp
            (((adjoint (x j)).comp (B ^ (r + 1))).comp (x j))).comp RAg)) +
        finTraceCLM (((A ^ (k + 1)).comp RAg).comp ((adjoint (x j)).comp (x j))) -
        finTraceCLM (RAg.comp (((adjoint (x j)).comp ((B ^ (k + 2)).comp RBg)).comp (x j))) := by
    have ht1 : finTraceCLM ((((adjoint (x j)).comp (x j)).comp (A ^ (k + 1))).comp RAg) =
        finTraceCLM (((A ^ (k + 1)).comp RAg).comp ((adjoint (x j)).comp (x j))) := by
      simp only [finTraceCLM_apply, comp_assoc]
      exact operatorTrace_comp_comm_fin ((adjoint (x j)).comp (x j)) ((A ^ (k + 1)).comp RAg)
    have ht2 (r : ℕ) :
        finTraceCLM ((((adjoint (x j)).comp S).comp
          (((A ^ r).comp ((adjoint S).comp (x j))).comp (A ^ (k - r)))).comp RAg) =
        finTraceCLM (((A ^ (k - r)).comp
          (((adjoint (x j)).comp (B ^ (r + 1))).comp (x j))).comp RAg) := by
      simp only [finTraceCLM_apply]
      have hmid : S.comp ((A ^ r).comp (adjoint S)) = B ^ (r + 1) := by
        rw [← comp_assoc, hinter_pow r, comp_assoc]
        change (B ^ r).comp B = B ^ (r + 1)
        rw [pow_succ, ContinuousLinearMap.mul_def]
      have hLHS : (((adjoint (x j)).comp S).comp
            (((A ^ r).comp ((adjoint S).comp (x j))).comp (A ^ (k - r)))).comp RAg =
          (((adjoint (x j)).comp (B ^ (r + 1))).comp (x j)).comp ((A ^ (k - r)).comp RAg) := by
        rw [← hmid]; simp only [comp_assoc]
      rw [hLHS, operatorTrace_comp_comm_fin,
        show ((A ^ (k - r)).comp RAg).comp (((adjoint (x j)).comp (B ^ (r + 1))).comp (x j)) =
          RAg.comp ((A ^ (k - r)).comp (((adjoint (x j)).comp (B ^ (r + 1))).comp (x j)))
          from by rw [← hcommA (k - r), comp_assoc]]
      exact operatorTrace_comp_comm_fin RAg _
    have ht3 :
        finTraceCLM ((((adjoint (x j)).comp S).comp (A ^ (k + 1))).comp
          (((RAg.comp ((adjoint S).comp (x j))).comp RAg))) =
        finTraceCLM (RAg.comp
          (((adjoint (x j)).comp ((B ^ (k + 2)).comp RBg)).comp (x j))) := by
      simp only [finTraceCLM_apply]
      have hBpow : (B ^ (k + 1)).comp B = B ^ (k + 2) := by
        change B ^ (k + 1) * B = B ^ ((k + 1) + 1)
        exact (pow_succ B (k + 1)).symm
      have hmid : S.comp ((A ^ (k + 1)).comp (RAg.comp (adjoint S))) = (B ^ (k + 2)).comp RBg := by
        rw [← comp_assoc, hinter_pow (k + 1), comp_assoc, ← comp_assoc S RAg, hinter_R, comp_assoc]
        change (B ^ (k + 1)).comp (RBg.comp B) = (B ^ (k + 2)).comp RBg
        rw [posResolvent_comm_self hB_pos hs, ← comp_assoc, hBpow]
      have hLHS : (((adjoint (x j)).comp S).comp (A ^ (k + 1))).comp
            ((RAg.comp ((adjoint S).comp (x j))).comp RAg) =
          (((adjoint (x j)).comp ((B ^ (k + 2)).comp RBg)).comp (x j)).comp RAg := by
        rw [← hmid]; simp only [comp_assoc]
      rw [hLHS, operatorTrace_comp_comm_fin]
    rw [map_sub, map_add, map_sum, ht1, ht3,
      Finset.sum_congr rfl (fun r _ ↦ ht2 r : ∀ r ∈ Finset.range (k + 1), _)]
    ring
  simp_rw [hterm_j]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← finTraceCLM_apply,
    map_sub, map_add, map_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← map_sum]
      congr 1; ext u; simp only [comp_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
    · rw [← map_sum]
      congr 1; ext u; simp only [comp_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
  · rw [← map_sum]
    congr 1; ext u; simp only [comp_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]

omit [CompleteSpace V] [FiniteDimensional ℂ V] in
private lemma norm_add_sub_le (T₁ T₂ T₃ : V →L[ℂ] V) :
    ‖T₁ + T₂ - T₃‖ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ :=
  (norm_sub_le (T₁ + T₂) T₃).trans (add_le_add (norm_add_le T₁ T₂) le_rfl)

omit [CompleteSpace V] [FiniteDimensional ℂ V] in
private lemma norm_add3_le (T₁ T₂ T₃ : V →L[ℂ] V) :
    ‖T₁ + T₂ + T₃‖ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ :=
  (norm_add_le (T₁ + T₂) T₃).trans (add_le_add (norm_add_le T₁ T₂) le_rfl)

omit [CompleteSpace V] [FiniteDimensional ℂ V] in
private lemma norm_comp4_le (T₁ T₂ T₃ T₄ : V →L[ℂ] V) :
    ‖((T₁.comp T₂).comp T₃).comp T₄‖ ≤ ‖T₁‖ * ‖T₂‖ * ‖T₃‖ * ‖T₄‖ :=
  (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
    ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      (opNorm_comp_le _ _) (norm_nonneg _))) (norm_nonneg _))

private def wirtingerCC (b : Fin 2) : ℂ :=
  if b = 0 then (1 / √2 : ℂ) else Complex.I / √2

private def wirtingerCCB (b : Fin 2) : ℂ :=
  if b = 0 then (1 / √2 : ℂ) else -(Complex.I / √2)

private lemma wirtingerCC_comb :
    (1 / √2 : ℂ) * wirtingerCC 0 - (Complex.I / √2) * wirtingerCC 1 = 1 ∧
      (1 / √2 : ℂ) * wirtingerCCB 0 - (Complex.I / √2) * wirtingerCCB 1 = 0 := by
  have hsqrt2_sq : (√2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsqrt2_ne : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  dsimp only [wirtingerCC, wirtingerCCB]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  constructor
  · field_simp [hsqrt2_ne]; rw [hsqrt2_sq]; ring_nf; rw [Complex.I_sq]; ring
  · field_simp [hsqrt2_ne]; rw [hsqrt2_sq]; ring_nf; rw [Complex.I_sq]; ring

omit [FiniteDimensional ℂ V] in
private lemma wirtinger_resolvent_op_comb (Xj xj Sg Ak1 RAg : V →L[ℂ] V)
    (A_pow : ℕ → V →L[ℂ] V) (k : ℕ) :
    let dAs (b : Fin 2) : V →L[ℂ] V :=
      (wirtingerCCB b • Xj).comp Sg + (adjoint Sg).comp (wirtingerCC b • xj)
    let D_op (b : Fin 2) : V →L[ℂ] V :=
      ((Xj.comp (wirtingerCC b • xj)).comp Ak1).comp RAg +
      ((Xj.comp Sg).comp
        (∑ r ∈ Finset.range (k + 1), ((A_pow r).comp (dAs b)).comp (A_pow (k - r)))).comp RAg +
      ((Xj.comp Sg).comp Ak1).comp (-((RAg.comp (dAs b)).comp RAg))
    (1 / √2 : ℂ) • D_op 0 - (Complex.I / √2) • D_op 1 =
      ((Xj.comp xj).comp Ak1).comp RAg +
      (∑ r ∈ Finset.range (k + 1),
        (((Xj.comp Sg).comp
          (((A_pow r).comp ((adjoint Sg).comp xj)).comp (A_pow (k - r)))).comp RAg)) -
      ((Xj.comp Sg).comp Ak1).comp ((RAg.comp ((adjoint Sg).comp xj)).comp RAg) := by
  intro dAs D_op
  set c0 : ℂ := (1 / √2 : ℂ)
  set c1 : ℂ := Complex.I / √2
  obtain ⟨hc_pos, hc_neg⟩ := wirtingerCC_comb
  have hdS_comb : c0 • (wirtingerCC 0 • xj) - c1 • (wirtingerCC 1 • xj) = xj := by
    rw [smul_smul, smul_smul, ← sub_smul, hc_pos, one_smul]
  have hdAs_comb : c0 • dAs 0 - c1 • dAs 1 = (adjoint Sg).comp xj := by
    ext u; simp only [dAs, sub_apply, smul_apply, add_apply, comp_apply, map_smul, smul_add,
      smul_smul]
    rw [show (c0 * wirtingerCCB 0) • Xj (Sg u) + (c0 * wirtingerCC 0) • (adjoint Sg) (xj u) -
      ((c1 * wirtingerCCB 1) • Xj (Sg u) + (c1 * wirtingerCC 1) • (adjoint Sg) (xj u)) =
      (c0 * wirtingerCCB 0 - c1 * wirtingerCCB 1) • Xj (Sg u) +
      (c0 * wirtingerCC 0 - c1 * wirtingerCC 1) • (adjoint Sg) (xj u) by
        rw [sub_smul, sub_smul]; abel, hc_neg, hc_pos, zero_smul, one_smul, zero_add]
  have hlin_sum : c0 • (∑ r ∈ Finset.range (k + 1), ((A_pow r).comp (dAs 0)).comp (A_pow (k - r))) -
      c1 • (∑ r ∈ Finset.range (k + 1), ((A_pow r).comp (dAs 1)).comp (A_pow (k - r))) =
      ∑ r ∈ Finset.range (k + 1), ((A_pow r).comp ((adjoint Sg).comp xj)).comp (A_pow (k - r)) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← hdAs_comb]; ext u; simp only [sub_apply, smul_apply, comp_apply, map_sub, map_smul]
  dsimp only [D_op]
  rw [smul_add, smul_add, smul_add, smul_add,
    show ∀ a₁ a₂ a₃ b₁ b₂ b₃ : V →L[ℂ] V,
      (a₁ + a₂ + a₃) - (b₁ + b₂ + b₃) = (a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) from fun _ _ _ _ _ _ ↦
      by abel]
  have hp1 : c0 • (((Xj.comp (wirtingerCC 0 • xj)).comp Ak1).comp RAg) -
      c1 • (((Xj.comp (wirtingerCC 1 • xj)).comp Ak1).comp RAg) =
      ((Xj.comp xj).comp Ak1).comp RAg := by
    ext u; have hu := congrArg (fun T : V →L[ℂ] V ↦ Xj (T (Ak1 (RAg u)))) hdS_comb
    simp only [sub_apply, smul_apply, comp_apply, map_sub, map_smul] at hu ⊢; exact hu
  have hp2 : c0 • (((Xj.comp Sg).comp
        (∑ r ∈ Finset.range (k + 1), ((A_pow r).comp (dAs 0)).comp (A_pow (k - r)))).comp RAg) -
      c1 • (((Xj.comp Sg).comp
        (∑ r ∈ Finset.range (k + 1), ((A_pow r).comp (dAs 1)).comp (A_pow (k - r)))).comp RAg) =
      ∑ r ∈ Finset.range (k + 1),
        (((Xj.comp Sg).comp
          (((A_pow r).comp ((adjoint Sg).comp xj)).comp (A_pow (k - r)))).comp RAg) := by
    ext u; have hu := congrArg (fun T : V →L[ℂ] V ↦ Xj (Sg (T (RAg u)))) hlin_sum
    simp only [sub_apply, smul_apply, comp_apply, FunLike.coe_sum, Finset.sum_apply, map_sub,
      map_smul, map_sum] at hu ⊢; exact hu
  have hp3 : c0 • (((Xj.comp Sg).comp Ak1).comp (-((RAg.comp (dAs 0)).comp RAg))) -
      c1 • (((Xj.comp Sg).comp Ak1).comp (-((RAg.comp (dAs 1)).comp RAg))) =
      -(((Xj.comp Sg).comp Ak1).comp ((RAg.comp ((adjoint Sg).comp xj)).comp RAg)) := by
    rw [← hdAs_comb]; ext u
    simp only [sub_apply, smul_apply, neg_apply, comp_apply, map_sub, map_smul, map_neg, smul_neg]
    abel
  rw [hp1, hp2, hp3, ← sub_eq_add_neg]

private def resolventIBPTermF {ι : Type*} [Fintype ι]
    (x : ι → V →L[ℂ] V) (k : ℕ) (s : ℝ) (j : ι) (g : EuclideanSpace ℝ (ι × Fin 2)) : ℂ :=
  let S := ∑ i, circGauss g i • x i
  let A := (adjoint S).comp S
  finTraceCLM ((((adjoint (x j)).comp S).comp (A ^ (k + 1))).comp (posResolvent A s))

private def resolventIBPTermDw {ι : Type*} [Fintype ι]
    (x : ι → V →L[ℂ] V) (k : ℕ) (s : ℝ) (j : ι)
    (g : EuclideanSpace ℝ (ι × Fin 2)) : V →L[ℂ] V :=
  let S := ∑ i, circGauss g i • x i
  let A := (adjoint S).comp S
  ((((adjoint (x j)).comp (x j)).comp (A ^ (k + 1))).comp (posResolvent A s)) +
  (∑ r ∈ Finset.range (k + 1),
    ((((adjoint (x j)).comp S).comp
      (((A ^ r).comp ((adjoint S).comp (x j))).comp (A ^ (k - r)))).comp (posResolvent A s))) -
  ((((adjoint (x j)).comp S).comp (A ^ (k + 1))).comp
    (((posResolvent A s).comp ((adjoint S).comp (x j))).comp (posResolvent A s)))

private def resolventIBPTermDop {ι : Type*} [Fintype ι]
    (x : ι → V →L[ℂ] V) (k : ℕ) (s : ℝ) (j : ι) (b : Fin 2)
    (g : EuclideanSpace ℝ (ι × Fin 2)) : V →L[ℂ] V :=
  let S := ∑ i, circGauss g i • x i
  let A := (adjoint S).comp S
  let RAg := posResolvent A s
  let dAs := (wirtingerCCB b • adjoint (x j)).comp S + (adjoint S).comp (wirtingerCC b • x j)
  ((((adjoint (x j)).comp (wirtingerCC b • x j)).comp (A ^ (k + 1))).comp RAg) +
  ((((adjoint (x j)).comp S).comp
    (∑ r ∈ Finset.range (k + 1), ((A ^ r).comp dAs).comp (A ^ (k - r)))).comp RAg) +
  ((((adjoint (x j)).comp S).comp (A ^ (k + 1))).comp (-((RAg.comp dAs).comp RAg)))

/-- Coordinate real derivative of `resolventIBPTermF` along `(j, b)`. -/
private lemma hasDerivAt_resolventIBPTermF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → V →L[ℂ] V) (k : ℕ) {s : ℝ} (hs : 0 < s) (j : ι) (b : Fin 2)
    (y : (ι × Fin 2) → ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ resolventIBPTermF x k s j (WithLp.toLp 2 (Function.update y (j, b) r)))
      (finTraceCLM (resolventIBPTermDop x k s j b (WithLp.toLp 2 y))) (y (j, b)) := by
  let S (g : EuclideanSpace ℝ (ι × Fin 2)) : V →L[ℂ] V := ∑ i, circGauss g i • x i
  let A (g : EuclideanSpace ℝ (ι × Fin 2)) : V →L[ℂ] V := (adjoint (S g)).comp (S g)
  let adjR : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ adjoint T
        map_add' := fun T₁ T₂ ↦ map_add _ _ _
        map_smul' := fun c T ↦ by
          rw [RingHom.id_apply, ← Complex.coe_smul c T, map_smulₛₗ, Complex.conj_ofReal,
            Complex.coe_smul] }
      1 (fun T ↦ by simp only [one_mul]; exact (ContinuousLinearMap.adjoint.norm_map T).le)
  let finTraceR : (V →L[ℂ] V) →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ finTraceCLM T
        map_add' := fun T₁ T₂ ↦ map_add finTraceCLM T₁ T₂
        map_smul' := fun c T ↦ by
          rw [RingHom.id_apply, ← Complex.coe_smul c T, map_smul, Complex.real_smul,
            smul_eq_mul] }
      ‖finTraceCLM (V := V)‖ (fun T ↦ (finTraceCLM (V := V)).le_opNorm T)
  have hdS : HasDerivAt (fun r : ℝ ↦ S (WithLp.toLp 2 (Function.update y (j, b) r)))
      (wirtingerCC b • x j) (y (j, b)) := by
    have hterm (i : ι) :
        HasDerivAt (fun r : ℝ ↦ circGauss (WithLp.toLp 2 (Function.update y (j, b) r)) i • x i)
          ((if i = j then wirtingerCC b else 0) • x i) (y (j, b)) := by
      have hsc : HasDerivAt
          (fun r : ℝ ↦ circGauss (WithLp.toLp 2 (Function.update y (j, b) r)) i)
          (if i = j then wirtingerCC b else 0) (y (j, b)) := by
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl]
          by_cases hb0 : b = 0
          · subst hb0
            dsimp only [wirtingerCC]
            rw [ite_eq_left rfl]
            have hfn : (fun r : ℝ ↦ circGauss (WithLp.toLp 2 (Function.update y (i, 0) r)) i) =
                fun r : ℝ ↦ ((r : ℂ) + Complex.I * (y (i, 1) : ℂ)) / √2 := by
              ext r; simp [circGauss_def]
            rw [hfn]
            simpa [div_eq_mul_inv] using
              ((Complex.ofRealCLM.hasDerivAt).add_const
                (Complex.I * (y (i, 1) : ℂ))).div_const (√2 : ℂ)
          · have hb1 : b = 1 := by fin_cases b <;> first | contradiction | rfl
            subst hb1
            dsimp only [wirtingerCC]
            rw [ite_eq_right hb0]
            have hfn : (fun r : ℝ ↦ circGauss (WithLp.toLp 2 (Function.update y (i, 1) r)) i) =
                fun r : ℝ ↦ ((y (i, 0) : ℂ) + Complex.I * (r : ℂ)) / √2 := by
              ext r; simp [circGauss_def]
            rw [hfn]
            simpa [div_eq_mul_inv, mul_one] using
              (((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I).const_add
                (y (i, 0) : ℂ)).div_const (√2 : ℂ)
        · rw [ite_eq_right hij]
          have hfn : (fun r : ℝ ↦ circGauss (WithLp.toLp 2 (Function.update y (j, b) r)) i) =
              fun _ ↦ circGauss (WithLp.toLp 2 y) i := by
            ext r
            have h0 : (i, (0 : Fin 2)) ≠ (j, b) := fun h ↦ hij (congrArg Prod.fst h)
            have h1 : (i, (1 : Fin 2)) ≠ (j, b) := fun h ↦ hij (congrArg Prod.fst h)
            simp [circGauss_def, Function.update_of_ne h0, Function.update_of_ne h1]
          rw [hfn]; exact hasDerivAt_const _ _
      exact hsc.smul_const (x i)
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).congr_deriv ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdAdj : HasDerivAt (fun r : ℝ ↦ adjoint (S (WithLp.toLp 2 (Function.update y (j, b) r))))
      (wirtingerCCB b • adjoint (x j)) (y (j, b)) := by
    refine (adjR.hasFDerivAt.comp_hasDerivAt (y (j, b)) hdS).congr_deriv ?_
    change adjoint (wirtingerCC b • x j) = wirtingerCCB b • adjoint (x j)
    rw [map_smulₛₗ]
    by_cases hb0 : b = 0
    · subst hb0; simp [wirtingerCC, wirtingerCCB, Complex.conj_ofReal]
    · have hb1 : b = 1 := by fin_cases b <;> first | contradiction | rfl
      subst hb1; simp [wirtingerCC, wirtingerCCB, map_div₀, Complex.conj_ofReal, Complex.conj_I,
        neg_div]
  set g0 : EuclideanSpace ℝ (ι × Fin 2) := WithLp.toLp 2 y
  have hupd : WithLp.toLp 2 (Function.update y (j, b) (y (j, b))) = g0 := by
    simp [g0, Function.update_eq_self]
  set dAs : V →L[ℂ] V :=
    (wirtingerCCB b • adjoint (x j)).comp (S g0) + (adjoint (S g0)).comp (wirtingerCC b • x j)
  have hdA : HasDerivAt (fun r : ℝ ↦ A (WithLp.toLp 2 (Function.update y (j, b) r)))
      dAs (y (j, b)) := by
    simpa only [A, dAs, hupd] using hasDerivAt_comp_clm hdAdj hdS
  have hdApow : HasDerivAt
      (fun r : ℝ ↦ A (WithLp.toLp 2 (Function.update y (j, b) r)) ^ (k + 1))
      (∑ r ∈ Finset.range (k + 1), ((A g0 ^ r).comp dAs).comp (A g0 ^ (k - r))) (y (j, b)) := by
    simpa only [hupd, Nat.add_sub_cancel] using hasDerivAt_pow_clm hdA (k + 1)
  have hdRA : HasDerivAt
      (fun r : ℝ ↦ posResolvent (A (WithLp.toLp 2 (Function.update y (j, b) r))) s)
      (-(((posResolvent (A g0) s).comp dAs).comp (posResolvent (A g0) s))) (y (j, b)) := by
    simpa only [hupd] using
      hasDerivAt_posResolvent hs (fun r ↦ isPositive_adjoint_comp_self _) hdA
  have hdXS : HasDerivAt
      (fun r : ℝ ↦ (adjoint (x j)).comp (S (WithLp.toLp 2 (Function.update y (j, b) r))))
      ((adjoint (x j)).comp (wirtingerCC b • x j)) (y (j, b)) := by
    simpa only [zero_comp, zero_add] using
      hasDerivAt_comp_clm (hasDerivAt_const (y (j, b)) (adjoint (x j))) hdS
  have hd2 := hasDerivAt_comp_clm (hasDerivAt_comp_clm hdXS hdApow) hdRA
  refine (finTraceR.hasFDerivAt.comp_hasDerivAt (y (j, b)) hd2).congr_deriv ?_
  change finTraceCLM _ = finTraceCLM (resolventIBPTermDop x k s j b g0)
  congr 1
  simp only [resolventIBPTermDop, S, A, dAs, hupd, add_comp, add_assoc]

/-- Single-coordinate circular Gaussian IBP step for `resolventIBPTermF`. -/
private lemma integral_conj_circGauss_mul_resolvent_term {ι : Type*} [Fintype ι]
    (x : ι → V →L[ℂ] V) (k : ℕ) {s : ℝ} (hs : 0 < s) (j : ι) :
    let μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
    Integrable (fun g ↦ conj (circGauss g j) * resolventIBPTermF x k s j g) μ ∧
      Integrable (fun g ↦ finTraceCLM (resolventIBPTermDw x k s j g)) μ ∧
      ∫ g, conj (circGauss g j) * resolventIBPTermF x k s j g ∂μ =
        ∫ g, finTraceCLM (resolventIBPTermDw x k s j g) ∂μ := by
  classical
  intro μ
  let S (g : EuclideanSpace ℝ (ι × Fin 2)) : V →L[ℂ] V := ∑ i, circGauss g i • x i
  let A (g : EuclideanSpace ℝ (ι × Fin 2)) : V →L[ℂ] V := (adjoint (S g)).comp (S g)
  have hA_pos (g : EuclideanSpace ℝ (ι × Fin 2)) : (A g).IsPositive :=
    isPositive_adjoint_comp_self (S g)
  have hcomp := (ContinuousLinearMap.compL ℂ V V V).continuous₂
  have hadj : Continuous (fun T : V →L[ℂ] V ↦ adjoint T) :=
    (ContinuousLinearMap.adjoint (E := V) (F := V)).continuous
  have hS_cont : Continuous S := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hc : Continuous (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ circGauss g i) := by
      simp only [circGauss_def]; fun_prop
    exact hc.smul continuous_const
  have hA_cont : Continuous A := hcomp.comp ((hadj.comp hS_cont).prodMk hS_cont)
  have hRA_cont : Continuous (fun g ↦ posResolvent (A g) s) :=
    continuous_posResolvent_comp hA_cont hA_pos hs
  set C_S : ℝ := ∑ i : ι, ‖x i‖
  have hCS_nn : 0 ≤ C_S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS_bound (g : EuclideanSpace ℝ (ι × Fin 2)) : ‖S g‖ ≤ C_S * ‖g‖ := by
    calc ‖S g‖ ≤ ∑ i : ι, ‖circGauss g i • x i‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖circGauss g i‖ * ‖x i‖ := Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
      _ ≤ ∑ i : ι, ‖g‖ * ‖x i‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (norm_circGauss_le g i)
            (norm_nonneg _)
      _ = C_S * ‖g‖ := by rw [← Finset.mul_sum, mul_comm]
  have hA_bound (g : EuclideanSpace ℝ (ι × Fin 2)) : ‖A g‖ ≤ C_S ^ 2 * ‖g‖ ^ 2 := by
    calc ‖A g‖ ≤ ‖adjoint (S g)‖ * ‖S g‖ := opNorm_comp_le _ _
      _ = ‖S g‖ * ‖S g‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ (C_S * ‖g‖) * (C_S * ‖g‖) :=
          mul_le_mul (hS_bound g) (hS_bound g) (norm_nonneg _) (mul_nonneg hCS_nn (norm_nonneg _))
      _ = C_S ^ 2 * ‖g‖ ^ 2 := by ring
  have hApow_le (g : EuclideanSpace ℝ (ι × Fin 2)) (n : ℕ) :
      ‖A g ^ n‖ ≤ C_S ^ (2 * n) * ‖g‖ ^ (2 * n) :=
    norm_pow_clm_le_of_sq (hA_bound g) n
  set trNorm : ℝ := ‖finTraceCLM (V := V)‖
  have htr_nonneg : 0 ≤ trNorm := norm_nonneg _
  have htr_le (T : V →L[ℂ] V) : ‖finTraceCLM T‖ ≤ trNorm * ‖T‖ :=
    (finTraceCLM (V := V)).le_opNorm T
  have hF_cont : Continuous (resolventIBPTermF x k s j) := by
    have h1 : Continuous (fun g ↦ (adjoint (x j)).comp (S g)) :=
      hcomp.comp (continuous_const.prodMk hS_cont)
    have h3 : Continuous (fun g ↦ ((adjoint (x j)).comp (S g)).comp (A g ^ (k + 1))) :=
      hcomp.comp (h1.prodMk (hA_cont.pow (k + 1)))
    exact (finTraceCLM (V := V)).continuous.comp (hcomp.comp (h3.prodMk hRA_cont))
  have hF_bound (g : EuclideanSpace ℝ (ι × Fin 2)) :
      ‖resolventIBPTermF x k s j g‖ ≤
        trNorm * ‖x j‖ * C_S ^ (2 * k + 3) * s⁻¹ * ‖g‖ ^ (2 * k + 3) := by
    have hRA_le := norm_posResolvent_le (hA_pos g) hs
    calc ‖resolventIBPTermF x k s j g‖
        ≤ trNorm * ((‖adjoint (x j)‖ * ‖S g‖) * ‖A g ^ (k + 1)‖ * ‖posResolvent (A g) s‖) :=
          (htr_le _).trans (mul_le_mul_of_nonneg_left (norm_comp4_le _ _ _ _) htr_nonneg)
      _ ≤ trNorm *
            ((‖x j‖ * (C_S * ‖g‖)) * (C_S ^ (2 * (k + 1)) * ‖g‖ ^ (2 * (k + 1))) * s⁻¹) := by
          rw [ContinuousLinearMap.adjoint.norm_map]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hS_bound g) (norm_nonneg _))
              (hApow_le g (k + 1)) (norm_nonneg _) (by positivity))
              hRA_le (norm_nonneg _) (by positivity)) htr_nonneg
      _ = trNorm * ‖x j‖ * C_S ^ (2 * k + 3) * s⁻¹ * ‖g‖ ^ (2 * k + 3) := by
          rw [mul_add, mul_one]; ring
  have hint_Fj : Integrable (fun g ↦ conj (circGauss g j) * resolventIBPTermF x k s j g) μ := by
    have hcc_cont : Continuous (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ conj (circGauss g j)) := by
      have hc : Continuous (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ circGauss g j) := by
        simp only [circGauss_def]; fun_prop
      exact Complex.conjCLE.continuous.comp hc
    refine integrable_stdGaussian_of_poly (hcc_cont.mul hF_cont) (2 * k + 4)
      (trNorm * ‖x j‖ * C_S ^ (2 * k + 3) * s⁻¹) fun g ↦ ?_
    rw [norm_mul, Complex.norm_conj]
    calc ‖circGauss g j‖ * ‖resolventIBPTermF x k s j g‖
        ≤ ‖g‖ * (trNorm * ‖x j‖ * C_S ^ (2 * k + 3) * s⁻¹ * ‖g‖ ^ (2 * k + 3)) :=
          mul_le_mul (norm_circGauss_le g j) (hF_bound g) (norm_nonneg _) (norm_nonneg _)
      _ = trNorm * ‖x j‖ * C_S ^ (2 * k + 3) * s⁻¹ * ‖g‖ ^ (2 * k + 4) := by ring
  have hint_Dw : Integrable (fun g ↦ finTraceCLM (resolventIBPTermDw x k s j g)) μ := by
    have h1 : Continuous (fun g ↦
        (((adjoint (x j)).comp (x j)).comp (A g ^ (k + 1))).comp (posResolvent (A g) s)) :=
      hcomp.comp ((hcomp.comp (continuous_const.prodMk (hA_cont.pow (k + 1)))).prodMk hRA_cont)
    have h2 : Continuous (fun g ↦ ∑ r ∈ Finset.range (k + 1),
        ((((adjoint (x j)).comp (S g)).comp
          (((A g ^ r).comp ((adjoint (S g)).comp (x j))).comp (A g ^ (k - r)))).comp
            (posResolvent (A g) s))) :=
      continuous_finsetSum _ fun r _ ↦
        hcomp.comp ((hcomp.comp ((hcomp.comp (continuous_const.prodMk hS_cont)).prodMk
          (hcomp.comp ((hcomp.comp ((hA_cont.pow r).prodMk
            (hcomp.comp ((hadj.comp hS_cont).prodMk continuous_const)))).prodMk
              (hA_cont.pow (k - r)))))).prodMk hRA_cont)
    have h3 : Continuous (fun g ↦
        (((adjoint (x j)).comp (S g)).comp (A g ^ (k + 1))).comp
          (((posResolvent (A g) s).comp ((adjoint (S g)).comp (x j))).comp
            (posResolvent (A g) s))) :=
      hcomp.comp ((hcomp.comp ((hcomp.comp (continuous_const.prodMk hS_cont)).prodMk
        (hA_cont.pow (k + 1)))).prodMk
        (hcomp.comp ((hcomp.comp (hRA_cont.prodMk
          (hcomp.comp ((hadj.comp hS_cont).prodMk continuous_const)))).prodMk hRA_cont)))
    have hDw_cont : Continuous (fun g ↦ finTraceCLM (resolventIBPTermDw x k s j g)) :=
      (finTraceCLM (V := V)).continuous.comp ((h1.add h2).sub h3)
    set C1 : ℝ := trNorm * (‖x j‖ ^ 2 * C_S ^ (2 * k + 2) * s⁻¹ +
      ((k + 1 : ℕ) : ℝ) * ‖x j‖ ^ 2 * C_S ^ (2 * k + 2) * s⁻¹)
    set C2 : ℝ := trNorm * (‖x j‖ ^ 2 * C_S ^ (2 * k + 4) * s⁻¹ ^ 2)
    refine integrable_stdGaussian_of_two_poly hDw_cont (2 * k + 2) (2 * k + 4) (max C1 C2)
      fun g ↦ ?_
    have hRA_le := norm_posResolvent_le (hA_pos g) hs
    have h1_le : ‖(((adjoint (x j)).comp (x j)).comp (A g ^ (k + 1))).comp (posResolvent (A g) s)‖ ≤
        ‖x j‖ ^ 2 * C_S ^ (2 * k + 2) * s⁻¹ * ‖g‖ ^ (2 * k + 2) := by
      calc _ ≤ ‖adjoint (x j)‖ * ‖x j‖ * ‖A g ^ (k + 1)‖ * ‖posResolvent (A g) s‖ :=
            norm_comp4_le _ _ _ _
        _ ≤ ‖x j‖ * ‖x j‖ * (C_S ^ (2 * (k + 1)) * ‖g‖ ^ (2 * (k + 1))) * s⁻¹ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hApow_le g (k + 1)) (by positivity))
              hRA_le (norm_nonneg _) (by positivity)
        _ = ‖x j‖ ^ 2 * C_S ^ (2 * k + 2) * s⁻¹ * ‖g‖ ^ (2 * k + 2) := by
            rw [mul_add, mul_one]; ring
    have h2_le : ‖∑ r ∈ Finset.range (k + 1),
        ((((adjoint (x j)).comp (S g)).comp
          (((A g ^ r).comp ((adjoint (S g)).comp (x j))).comp (A g ^ (k - r)))).comp
            (posResolvent (A g) s))‖ ≤
        ((k + 1 : ℕ) : ℝ) * ‖x j‖ ^ 2 * C_S ^ (2 * k + 2) * s⁻¹ * ‖g‖ ^ (2 * k + 2) := by
      calc _ ≤ ∑ r ∈ Finset.range (k + 1),
            ‖((((adjoint (x j)).comp (S g)).comp
              (((A g ^ r).comp ((adjoint (S g)).comp (x j))).comp (A g ^ (k - r)))).comp
                (posResolvent (A g) s))‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.range (k + 1),
              (‖x j‖ ^ 2 * C_S ^ (2 * k + 2) * s⁻¹ * ‖g‖ ^ (2 * k + 2)) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hrk : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
            have hpowC : C_S ^ (2 * r) * C_S ^ (2 * (k - r)) = C_S ^ (2 * k) := by
              rw [← pow_add, ← mul_add, Nat.add_sub_of_le hrk]
            have hpowg : ‖g‖ ^ (2 * r) * ‖g‖ ^ (2 * (k - r)) = ‖g‖ ^ (2 * k) := by
              rw [← pow_add, ← mul_add, Nat.add_sub_of_le hrk]
            calc _ ≤ ‖adjoint (x j)‖ * ‖S g‖ *
                  ‖((A g ^ r).comp ((adjoint (S g)).comp (x j))).comp (A g ^ (k - r))‖ *
                  ‖posResolvent (A g) s‖ := norm_comp4_le _ _ _ _
              _ ≤ ‖adjoint (x j)‖ * ‖S g‖ *
                  (‖A g ^ r‖ * (‖adjoint (S g)‖ * ‖x j‖) * ‖A g ^ (k - r)‖) *
                  ‖posResolvent (A g) s‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
                    ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
                      (opNorm_comp_le _ _) (norm_nonneg _))) (norm_nonneg _)))
                  (by positivity)) (norm_nonneg _)
              _ ≤ ‖x j‖ * (C_S * ‖g‖) *
                  ((C_S ^ (2 * r) * ‖g‖ ^ (2 * r)) * ((C_S * ‖g‖) * ‖x j‖) *
                    (C_S ^ (2 * (k - r)) * ‖g‖ ^ (2 * (k - r)))) * s⁻¹ := by
                  rw [ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint.norm_map]
                  exact mul_le_mul (mul_le_mul
                    (mul_le_mul_of_nonneg_left (hS_bound g) (norm_nonneg _))
                    (mul_le_mul (mul_le_mul (hApow_le g r)
                      (mul_le_mul_of_nonneg_right (hS_bound g) (norm_nonneg _))
                      (by positivity) (by positivity))
                      (hApow_le g (k - r)) (norm_nonneg _) (by positivity))
                    (by positivity) (by positivity)) hRA_le (norm_nonneg _) (by positivity)
              _ = ‖x j‖ ^ 2 * (C_S ^ (2 * r) * C_S ^ (2 * (k - r))) * C_S ^ 2 * s⁻¹ *
                    (‖g‖ ^ (2 * r) * ‖g‖ ^ (2 * (k - r))) * ‖g‖ ^ 2 := by ring
              _ = ‖x j‖ ^ 2 * C_S ^ (2 * k + 2) * s⁻¹ * ‖g‖ ^ (2 * k + 2) := by
                  rw [hpowC, hpowg]; ring
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have h3_le : ‖(((adjoint (x j)).comp (S g)).comp (A g ^ (k + 1))).comp
          (((posResolvent (A g) s).comp ((adjoint (S g)).comp (x j))).comp
            (posResolvent (A g) s))‖ ≤
        ‖x j‖ ^ 2 * C_S ^ (2 * k + 4) * s⁻¹ ^ 2 * ‖g‖ ^ (2 * k + 4) := by
      calc _ ≤ ‖adjoint (x j)‖ * ‖S g‖ * ‖A g ^ (k + 1)‖ *
            ‖((posResolvent (A g) s).comp ((adjoint (S g)).comp (x j))).comp
              (posResolvent (A g) s)‖ := norm_comp4_le _ _ _ _
        _ ≤ ‖adjoint (x j)‖ * ‖S g‖ * ‖A g ^ (k + 1)‖ *
            ((‖posResolvent (A g) s‖ * (‖adjoint (S g)‖ * ‖x j‖)) * ‖posResolvent (A g) s‖) :=
          mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
            ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
              (norm_nonneg _))) (norm_nonneg _))) (by positivity)
        _ ≤ ‖x j‖ * (C_S * ‖g‖) * (C_S ^ (2 * (k + 1)) * ‖g‖ ^ (2 * (k + 1))) *
            ((s⁻¹ * ((C_S * ‖g‖) * ‖x j‖)) * s⁻¹) := by
            rw [ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint.norm_map]
            exact mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left (hS_bound g) (norm_nonneg _))
                (hApow_le g (k + 1)) (norm_nonneg _) (by positivity))
              (mul_le_mul (mul_le_mul hRA_le
                (mul_le_mul_of_nonneg_right (hS_bound g) (norm_nonneg _))
                (by positivity) (by positivity)) hRA_le (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = ‖x j‖ ^ 2 * C_S ^ (2 * k + 4) * s⁻¹ ^ 2 * ‖g‖ ^ (2 * k + 4) := by
            rw [mul_add, mul_one]; ring
    have htri : ‖resolventIBPTermDw x k s j g‖ ≤
        (‖x j‖ ^ 2 * C_S ^ (2 * k + 2) * s⁻¹ +
          ((k + 1 : ℕ) : ℝ) * ‖x j‖ ^ 2 * C_S ^ (2 * k + 2) * s⁻¹) * ‖g‖ ^ (2 * k + 2) +
        (‖x j‖ ^ 2 * C_S ^ (2 * k + 4) * s⁻¹ ^ 2) * ‖g‖ ^ (2 * k + 4) := by
      have hsub := norm_add_sub_le
        ((((adjoint (x j)).comp (x j)).comp (A g ^ (k + 1))).comp (posResolvent (A g) s))
        (∑ r ∈ Finset.range (k + 1),
          ((((adjoint (x j)).comp (S g)).comp
            (((A g ^ r).comp ((adjoint (S g)).comp (x j))).comp (A g ^ (k - r)))).comp
              (posResolvent (A g) s)))
        ((((adjoint (x j)).comp (S g)).comp (A g ^ (k + 1))).comp
          (((posResolvent (A g) s).comp ((adjoint (S g)).comp (x j))).comp (posResolvent (A g) s)))
      exact hsub.trans ((add_le_add (add_le_add h1_le h2_le) h3_le).trans_eq (by ring))
    calc ‖finTraceCLM (resolventIBPTermDw x k s j g)‖ ≤ trNorm * _ := htr_le _
      _ ≤ C1 * ‖g‖ ^ (2 * k + 2) + C2 * ‖g‖ ^ (2 * k + 4) := by
          refine (mul_le_mul_of_nonneg_left htri htr_nonneg).trans_eq ?_
          dsimp only [C1, C2]; ring
      _ ≤ max C1 C2 * (‖g‖ ^ (2 * k + 2) + ‖g‖ ^ (2 * k + 4)) := by
          rw [mul_add]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg _) _))
  refine ⟨hint_Fj, hint_Dw, ?_⟩
  have hFb_int (b : Fin 2) :
      Integrable (fun g ↦ (g (j, b) : ℂ) * resolventIBPTermF x k s j g) μ := by
    refine integrable_stdGaussian_of_poly
      ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (j, b)).continuous).mul hF_cont)
      (2 * k + 4) (trNorm * ‖x j‖ * C_S ^ (2 * k + 3) * s⁻¹) fun g ↦ ?_
    rw [norm_mul, Complex.norm_real]
    calc ‖g (j, b)‖ * ‖resolventIBPTermF x k s j g‖
        ≤ ‖g‖ * (trNorm * ‖x j‖ * C_S ^ (2 * k + 3) * s⁻¹ * ‖g‖ ^ (2 * k + 3)) :=
          mul_le_mul (PiLp.norm_apply_le g (j, b)) (hF_bound g) (norm_nonneg _) (norm_nonneg _)
      _ = trNorm * ‖x j‖ * C_S ^ (2 * k + 3) * s⁻¹ * ‖g‖ ^ (2 * k + 4) := by ring
  have hDb_int (b : Fin 2) :
      Integrable (fun g ↦ finTraceCLM (resolventIBPTermDop x k s j b g)) μ := by
    let dAs (g : EuclideanSpace ℝ (ι × Fin 2)) : V →L[ℂ] V :=
      (wirtingerCCB b • adjoint (x j)).comp (S g) + (adjoint (S g)).comp (wirtingerCC b • x j)
    have hdAs_cont : Continuous dAs :=
      (hcomp.comp (continuous_const.prodMk hS_cont)).add
        (hcomp.comp ((hadj.comp hS_cont).prodMk continuous_const))
    have hDop_cont : Continuous (fun g ↦ finTraceCLM (resolventIBPTermDop x k s j b g)) := by
      refine (finTraceCLM (V := V)).continuous.comp ?_
      have h1 : Continuous (fun g ↦
          (((adjoint (x j)).comp (wirtingerCC b • x j)).comp (A g ^ (k + 1))).comp
            (posResolvent (A g) s)) :=
        hcomp.comp ((hcomp.comp (continuous_const.prodMk (hA_cont.pow (k + 1)))).prodMk hRA_cont)
      have h2 : Continuous (fun g ↦
          (((adjoint (x j)).comp (S g)).comp
            (∑ r ∈ Finset.range (k + 1),
              ((A g ^ r).comp (dAs g)).comp (A g ^ (k - r)))).comp (posResolvent (A g) s)) :=
        hcomp.comp ((hcomp.comp ((hcomp.comp (continuous_const.prodMk hS_cont)).prodMk
          (continuous_finsetSum _ fun r _ ↦
            hcomp.comp ((hcomp.comp ((hA_cont.pow r).prodMk hdAs_cont)).prodMk
              (hA_cont.pow (k - r)))))).prodMk hRA_cont)
      have h3 : Continuous (fun g ↦
          (((adjoint (x j)).comp (S g)).comp (A g ^ (k + 1))).comp
            (-(((posResolvent (A g) s).comp (dAs g)).comp (posResolvent (A g) s)))) :=
        hcomp.comp ((hcomp.comp ((hcomp.comp (continuous_const.prodMk hS_cont)).prodMk
          (hA_cont.pow (k + 1)))).prodMk
          (hcomp.comp ((hcomp.comp (hRA_cont.prodMk hdAs_cont)).prodMk hRA_cont)).neg)
      exact (h1.add h2).add h3
    set wb : ℝ := ‖wirtingerCCB b‖ + ‖wirtingerCC b‖
    have hdAs_bound (g : EuclideanSpace ℝ (ι × Fin 2)) :
        ‖dAs g‖ ≤ wb * ‖x j‖ * C_S * ‖g‖ := by
      calc ‖dAs g‖
          ≤ ‖wirtingerCCB b • adjoint (x j)‖ * ‖S g‖ + ‖adjoint (S g)‖ * ‖wirtingerCC b • x j‖ :=
            (norm_add_le _ _).trans (add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _))
        _ = ‖wirtingerCCB b‖ * ‖x j‖ * ‖S g‖ + ‖S g‖ * (‖wirtingerCC b‖ * ‖x j‖) := by
            rw [norm_smul, norm_smul, ContinuousLinearMap.adjoint.norm_map,
              ContinuousLinearMap.adjoint.norm_map]
        _ ≤ ‖wirtingerCCB b‖ * ‖x j‖ * (C_S * ‖g‖) + (C_S * ‖g‖) * (‖wirtingerCC b‖ * ‖x j‖) :=
            add_le_add (mul_le_mul_of_nonneg_left (hS_bound g) (by positivity))
              (mul_le_mul_of_nonneg_right (hS_bound g) (by positivity))
        _ = wb * ‖x j‖ * C_S * ‖g‖ := by dsimp only [wb]; ring
    set K0 : ℝ := trNorm * ‖x j‖
    set K1 : ℝ := K0 * ‖wirtingerCC b‖ * ‖x j‖ * C_S ^ (2 * k + 2) * s⁻¹
    set K2 : ℝ := K0 * C_S * ((k + 1 : ℕ) : ℝ) * (C_S ^ 2) ^ k * (wb * ‖x j‖ * C_S) * s⁻¹
    set K3 : ℝ := K0 * C_S ^ (2 * k + 3) * s⁻¹ ^ 2 * (wb * ‖x j‖ * C_S)
    refine integrable_stdGaussian_of_two_poly hDop_cont (2 * k + 2) (2 * k + 4)
      (max (K1 + K2) K3) fun g ↦ ?_
    have hRA_le := norm_posResolvent_le (hA_pos g) hs
    have ht1 : ‖(((adjoint (x j)).comp (wirtingerCC b • x j)).comp (A g ^ (k + 1))).comp
        (posResolvent (A g) s)‖ ≤
        ‖x j‖ * ‖wirtingerCC b‖ * ‖x j‖ * C_S ^ (2 * k + 2) * s⁻¹ * ‖g‖ ^ (2 * k + 2) := by
      calc _ ≤ ‖adjoint (x j)‖ * ‖wirtingerCC b • x j‖ * ‖A g ^ (k + 1)‖ *
              ‖posResolvent (A g) s‖ := norm_comp4_le _ _ _ _
        _ ≤ ‖x j‖ * (‖wirtingerCC b‖ * ‖x j‖) *
              (C_S ^ (2 * (k + 1)) * ‖g‖ ^ (2 * (k + 1))) * s⁻¹ := by
            rw [ContinuousLinearMap.adjoint.norm_map, norm_smul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hApow_le g (k + 1)) (by positivity))
              hRA_le (norm_nonneg _) (by positivity)
        _ = _ := by rw [mul_add, mul_one]; ring
    have ht2 : ‖(((adjoint (x j)).comp (S g)).comp
        (∑ r ∈ Finset.range (k + 1),
          ((A g ^ r).comp (dAs g)).comp (A g ^ (k - r)))).comp (posResolvent (A g) s)‖ ≤
        ‖x j‖ * C_S * ((k + 1 : ℕ) : ℝ) * (C_S ^ 2) ^ k *
          (wb * ‖x j‖ * C_S) * s⁻¹ * ‖g‖ ^ (2 * k + 2) := by
      have hsum_le : ‖∑ r ∈ Finset.range (k + 1),
          ((A g ^ r).comp (dAs g)).comp (A g ^ (k - r))‖ ≤
          ((k + 1 : ℕ) : ℝ) * ((C_S ^ 2) ^ k * (wb * ‖x j‖ * C_S) * ‖g‖ ^ (2 * k + 1)) := by
        calc _ ≤ ∑ r ∈ Finset.range (k + 1), ‖((A g ^ r).comp (dAs g)).comp (A g ^ (k - r))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _r ∈ Finset.range (k + 1),
                ((C_S ^ 2) ^ k * (wb * ‖x j‖ * C_S) * ‖g‖ ^ (2 * k + 1)) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hrk : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
              have hpowC : C_S ^ (2 * r) * C_S ^ (2 * (k - r)) = (C_S ^ 2) ^ k := by
                rw [← pow_add, ← mul_add, Nat.add_sub_of_le hrk, pow_mul]
              have hpowg : ‖g‖ ^ (2 * r) * ‖g‖ * ‖g‖ ^ (2 * (k - r)) = ‖g‖ ^ (2 * k + 1) := by
                rw [mul_right_comm, ← pow_add, ← mul_add, Nat.add_sub_of_le hrk, pow_succ]
              calc _ ≤ ‖A g ^ r‖ * ‖dAs g‖ * ‖A g ^ (k - r)‖ :=
                    (opNorm_comp_le _ _).trans
                      (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _))
                _ ≤ (C_S ^ (2 * r) * ‖g‖ ^ (2 * r)) * (wb * ‖x j‖ * C_S * ‖g‖) *
                      (C_S ^ (2 * (k - r)) * ‖g‖ ^ (2 * (k - r))) :=
                    mul_le_mul (mul_le_mul (hApow_le g r) (hdAs_bound g) (norm_nonneg _)
                      (by positivity)) (hApow_le g (k - r)) (norm_nonneg _) (by positivity)
                _ = (C_S ^ (2 * r) * C_S ^ (2 * (k - r))) * (wb * ‖x j‖ * C_S) *
                      (‖g‖ ^ (2 * r) * ‖g‖ * ‖g‖ ^ (2 * (k - r))) := by ring
                _ = _ := by rw [hpowC, hpowg]
          _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc _ ≤ ‖adjoint (x j)‖ * ‖S g‖ *
              ‖∑ r ∈ Finset.range (k + 1),
                ((A g ^ r).comp (dAs g)).comp (A g ^ (k - r))‖ * ‖posResolvent (A g) s‖ :=
            norm_comp4_le _ _ _ _
        _ ≤ ‖x j‖ * (C_S * ‖g‖) *
              (((k + 1 : ℕ) : ℝ) * ((C_S ^ 2) ^ k * (wb * ‖x j‖ * C_S) *
                ‖g‖ ^ (2 * k + 1))) * s⁻¹ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hS_bound g)
              (norm_nonneg _)) hsum_le (norm_nonneg _) (by positivity))
              hRA_le (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have ht3 : ‖(((adjoint (x j)).comp (S g)).comp (A g ^ (k + 1))).comp
        (-(((posResolvent (A g) s).comp (dAs g)).comp (posResolvent (A g) s)))‖ ≤
        ‖x j‖ * C_S ^ (2 * k + 3) * s⁻¹ ^ 2 * (wb * ‖x j‖ * C_S) * ‖g‖ ^ (2 * k + 4) := by
      calc _ ≤ ‖adjoint (x j)‖ * ‖S g‖ * ‖A g ^ (k + 1)‖ *
              ‖((posResolvent (A g) s).comp (dAs g)).comp (posResolvent (A g) s)‖ := by
            refine (norm_comp4_le _ _ _ _).trans_eq ?_; rw [norm_neg]
        _ ≤ ‖adjoint (x j)‖ * ‖S g‖ * ‖A g ^ (k + 1)‖ *
              (‖posResolvent (A g) s‖ * ‖dAs g‖ * ‖posResolvent (A g) s‖) :=
            mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _))) (by positivity)
        _ ≤ ‖x j‖ * (C_S * ‖g‖) * (C_S ^ (2 * (k + 1)) * ‖g‖ ^ (2 * (k + 1))) *
              (s⁻¹ * (wb * ‖x j‖ * C_S * ‖g‖) * s⁻¹) := by
            rw [ContinuousLinearMap.adjoint.norm_map]
            exact mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left (hS_bound g) (norm_nonneg _))
                (hApow_le g (k + 1)) (norm_nonneg _) (by positivity))
              (mul_le_mul (mul_le_mul hRA_le (hdAs_bound g) (norm_nonneg _) (by positivity))
                hRA_le (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ = _ := by rw [mul_add, mul_one]; ring
    have htri : ‖resolventIBPTermDop x k s j b g‖ ≤
        (‖x j‖ * ‖wirtingerCC b‖ * ‖x j‖ * C_S ^ (2 * k + 2) * s⁻¹ +
          ‖x j‖ * C_S * ((k + 1 : ℕ) : ℝ) * (C_S ^ 2) ^ k * (wb * ‖x j‖ * C_S) * s⁻¹) *
          ‖g‖ ^ (2 * k + 2) +
        (‖x j‖ * C_S ^ (2 * k + 3) * s⁻¹ ^ 2 * (wb * ‖x j‖ * C_S)) * ‖g‖ ^ (2 * k + 4) :=
      (norm_add3_le _ _ _).trans ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))
    calc ‖finTraceCLM (resolventIBPTermDop x k s j b g)‖ ≤ trNorm * _ := htr_le _
      _ ≤ (K1 + K2) * ‖g‖ ^ (2 * k + 2) + K3 * ‖g‖ ^ (2 * k + 4) :=
          (mul_le_mul_of_nonneg_left htri htr_nonneg).trans_eq (by
            dsimp only [K0, K1, K2, K3]; ring)
      _ ≤ max (K1 + K2) K3 * (‖g‖ ^ (2 * k + 2) + ‖g‖ ^ (2 * k + 4)) := by
          rw [mul_add]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg _) _))
  have hibp := integral_conj_circGauss_mul_eq_wirtinger j (resolventIBPTermF x k s j)
    (fun g ↦ finTraceCLM (resolventIBPTermDop x k s j 0 g))
    (fun g ↦ finTraceCLM (resolventIBPTermDop x k s j 1 g))
    (hasDerivAt_resolventIBPTermF x k hs j 0) (hasDerivAt_resolventIBPTermF x k hs j 1)
    (hFb_int 0) (hFb_int 1) (hDb_int 0) (hDb_int 1)
  rw [hibp, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((hDb_int 0).const_mul _) ((hDb_int 1).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_sub]
  exact congrArg finTraceCLM (wirtinger_resolvent_op_comb (adjoint (x j)) (x j) (S g)
    (A g ^ (k + 1)) (posResolvent (A g) s) (fun n ↦ A g ^ n) k)

/-- **Resolvent Gaussian integration-by-parts identity** at fixed `s > 0` and integer `k ≥ 0`:
for `x : ι → V →L[ℂ] V`, `S(g) = ∑ i, γ_i x_i`, `A = S† S`, `B = S S†`, and
`R_A = (A + s I)⁻¹`, `R_B = (B + s I)⁻¹`,
`𝔼 tr(A^{k+2} R_A) = 𝔼 [ ∑_{r=0}^k tr(A^{k-r} (∑_j x_j† B^{r+1} x_j) R_A) +
    tr(A^{k+1} R_A ∑_j x_j† x_j) - tr(R_A ∑_j x_j† B^{k+2} R_B x_j) ]`. -/
theorem integral_resolvent_pow_trace_eq {ι : Type*} [Fintype ι]
    (x : ι → V →L[ℂ] V) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    let μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
    let S : EuclideanSpace ℝ (ι × Fin 2) → V →L[ℂ] V := fun g ↦ ∑ i, circGauss g i • x i
    let A : EuclideanSpace ℝ (ι × Fin 2) → V →L[ℂ] V := fun g ↦ (adjoint (S g)).comp (S g)
    let B : EuclideanSpace ℝ (ι × Fin 2) → V →L[ℂ] V := fun g ↦ (S g).comp (adjoint (S g))
    ∫ g, (((A g) ^ (k + 2)).comp (posResolvent (A g) s)).operatorTrace ∂μ =
      ∫ g, ((∑ r ∈ Finset.range (k + 1),
          ((A g ^ (k - r)).comp
            (∑ j, ((adjoint (x j)).comp (B g ^ (r + 1))).comp (x j))).comp (posResolvent (A g) s)) +
        (((A g ^ (k + 1)).comp (posResolvent (A g) s)).comp
          (∑ j, (adjoint (x j)).comp (x j))) -
        ((posResolvent (A g) s).comp
          (∑ j, ((adjoint (x j)).comp ((B g ^ (k + 2)).comp (posResolvent (B g) s))).comp
            (x j)))).operatorTrace ∂μ := by
  classical
  intro μ S A B
  have hLHS_decomp (g : EuclideanSpace ℝ (ι × Fin 2)) :
      (((A g) ^ (k + 2)).comp (posResolvent (A g) s)).operatorTrace =
        ∑ j : ι, conj (circGauss g j) * resolventIBPTermF x k s j g := by
    have hpow : A g ^ (k + 2) = (A g).comp (A g ^ (k + 1)) := by
      rw [pow_succ', ContinuousLinearMap.mul_def]
    have hadjS : adjoint (S g) = ∑ j : ι, conj (circGauss g j) • adjoint (x j) := by
      dsimp only [S]; rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smulₛₗ _ _ _
    have hexp : ((A g) ^ (k + 2)).comp (posResolvent (A g) s) =
        ∑ j : ι, conj (circGauss g j) •
          ((((adjoint (x j)).comp (S g)).comp (A g ^ (k + 1))).comp (posResolvent (A g) s)) := by
      rw [hpow]; dsimp only [A]; rw [hadjS]
      ext u; simp only [comp_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply]
    rw [← finTraceCLM_apply, hexp, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; rfl
  have hstep := fun j : ι ↦ integral_conj_circGauss_mul_resolvent_term x k hs j
  simp_rw [hLHS_decomp]
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hstep j).1]
  simp_rw [fun j ↦ (hstep j).2.2]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ (hstep j).2.1]
  exact integral_congr_ae (Eventually.of_forall fun g ↦
    sum_wirtinger_resolvent_trace_eq x (S g) k hs)

end ResolventGaussianIBP

end TauCeti
