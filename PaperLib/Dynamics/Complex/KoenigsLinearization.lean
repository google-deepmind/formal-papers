module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Analytic.Inverse

/-!
# Koenigs Linearization of Geometrically Attracting and Repelling Fixed Points

When an analytic germ `f : ℂ → ℂ` fixes `z₀ ∈ ℂ` with multiplier `λ = deriv f z₀` satisfying
`0 < ‖λ‖ < 1` or `1 < ‖λ‖`, the nonlinear dynamics of `f` near `z₀` is biholomorphically conjugate
to linear multiplication `w ↦ λ * w` near `0` via a normalized Koenigs linearizer `φ` solving
Schröder's equation `φ (f z) = λ * φ z` with `φ z₀ = 0` and `deriv φ z₀ = 1`.

## Main declarations

- `Dynamics.koenigsApprox`, `Dynamics.koenigsCoord`, `Dynamics.IsKoenigsLinearizer`: rescaled orbit
  approximants, canonical Koenigs coordinate, and normalized Koenigs linearizer predicate.
- `Dynamics.exists_koenigs_attracting_ball`, `Dynamics.deriv_koenigsCoord_self`,
  `Dynamics.analyticAt_koenigsCoord`, `Dynamics.isKoenigsLinearizer_koenigsCoord`: uniform
  convergence, holomorphicity, iterated Schröder equation, and normalization on an invariant disc.
- `Dynamics.exists_koenigs_inverse_ball`: local injective analytic inverse `ψ : B(0, r₀) → ℂ`
  conjugating `w ↦ deriv f z₀ * w` to `f` inside the attracting basin of `z₀`.
- `Dynamics.eventuallyEq_deriv_mul_of_comp_mul_eventuallyEq`,
  `Dynamics.eventuallyEq_const_mul_of_isKoenigsLinearizer`,
  `Dynamics.IsKoenigsLinearizer.eventuallyEq`: germ rigidity of Schröder solutions.
- `Dynamics.exists_isKoenigsLinearizer_of_one_lt_norm_deriv`,
  `Dynamics.exists_isKoenigsLinearizer_of_norm_deriv_ne_one`: repelling and hyperbolic Koenigs
  linearization.
- `Dynamics.not_isKoenigsLinearizer_of_deriv_eq_zero`, `Dynamics.isKoenigsLinearizer_id_half_mul`,
  `Dynamics.exists_isKoenigsLinearizer_half_mul_add_sq_not_eventuallyEq_id`,
  `Dynamics.not_exists_isKoenigsLinearizer_sq`: superattracting obstruction and concrete witnesses.

## References

* Michael Bickford, *$\varrho$: The Self-Referential Fixed Point of the Complex Exponential*,
  arXiv:2606.01668 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set
open scoped Topology

namespace Dynamics

/-! ### Koenigs approximants, Koenigs coordinate, and normalized linearizers -/

section ApproximantAndLinearizer

/-- The `n`-th Koenigs approximant `(deriv f z₀)⁻¹ ^ n * (f^[n] z - z₀)` of `f : ℂ → ℂ` at `z₀`. -/
noncomputable def koenigsApprox (f : ℂ → ℂ) (z₀ : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (deriv f z₀)⁻¹ ^ n * (f^[n] z - z₀)

/-- Definitional unfolding of `Dynamics.koenigsApprox`. -/
theorem koenigsApprox_def (f : ℂ → ℂ) (z₀ : ℂ) (n : ℕ) (z : ℂ) :
    koenigsApprox f z₀ n z = (deriv f z₀)⁻¹ ^ n * (f^[n] z - z₀) := rfl

/-- The `0`-th Koenigs approximant of `f` at `z₀` is `z ↦ z - z₀`. -/
@[simp, grind =]
theorem koenigsApprox_zero (f : ℂ → ℂ) (z₀ z : ℂ) :
    koenigsApprox f z₀ 0 z = z - z₀ := by simp [koenigsApprox]

/-- The `1`-st Koenigs approximant of `f` at `z₀` is `z ↦ (deriv f z₀)⁻¹ * (f z - z₀)`. -/
@[simp, grind =]
theorem koenigsApprox_one (f : ℂ → ℂ) (z₀ z : ℂ) :
    koenigsApprox f z₀ 1 z = (deriv f z₀)⁻¹ * (f z - z₀) := by simp [koenigsApprox]

/-- Every Koenigs approximant vanishes at a fixed point `z₀` of `f`. -/
@[simp, grind =]
theorem koenigsApprox_self {f : ℂ → ℂ} {z₀ : ℂ} (hfix : IsFixedPt f z₀) (n : ℕ) :
    koenigsApprox f z₀ n z₀ = 0 := by simp [koenigsApprox, (hfix.iterate n).eq]

/-- Precomposing the `n`-th Koenigs approximant with `f` and multiplying by `(deriv f z₀)⁻¹` yields
the `(n + 1)`-th Koenigs approximant without any nonvanishing hypothesis on `deriv f z₀`. -/
theorem inv_deriv_mul_koenigsApprox_comp_apply (f : ℂ → ℂ) (z₀ : ℂ) (n : ℕ) (z : ℂ) :
    (deriv f z₀)⁻¹ * koenigsApprox f z₀ n (f z) = koenigsApprox f z₀ (n + 1) z := by
  simp only [koenigsApprox, pow_succ', iterate_succ_apply, ← mul_assoc]

/-- When `deriv f z₀ ≠ 0`, evaluating the `n`-th Koenigs approximant at `f z` shifts the index to
`n + 1` up to multiplication by `deriv f z₀`. -/
theorem koenigsApprox_comp_apply {f : ℂ → ℂ} {z₀ : ℂ} (h0 : deriv f z₀ ≠ 0) (n : ℕ) (z : ℂ) :
    koenigsApprox f z₀ n (f z) = deriv f z₀ * koenigsApprox f z₀ (n + 1) z := by
  rw [← inv_deriv_mul_koenigsApprox_comp_apply, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

/-- Iterated step relation for Koenigs approximants when `deriv f z₀ ≠ 0`. -/
theorem koenigsApprox_iterate_apply {f : ℂ → ℂ} {z₀ : ℂ} (h0 : deriv f z₀ ≠ 0)
    (n m : ℕ) (z : ℂ) :
    koenigsApprox f z₀ n (f^[m] z) = (deriv f z₀) ^ m * koenigsApprox f z₀ (n + m) z := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', koenigsApprox_comp_apply h0, ih (n + 1), pow_succ']; ring_nf

private lemma analyticOnNhd_iterate_of_mapsTo {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : MapsTo f U U) (n : ℕ) :
    AnalyticOnNhd ℂ (f^[n]) U := by
  induction n with
  | zero => exact analyticOnNhd_id
  | succ n ih => intro z hz; rw [iterate_succ']; exact (hf _ (hU.iterate n hz)).comp (ih z hz)

/-- On any `f`-invariant set `U` where `f` is complex differentiable, every Koenigs approximant is
complex differentiable. -/
theorem differentiableOn_koenigsApprox {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : MapsTo f U U) (z₀ : ℂ) (n : ℕ) :
    DifferentiableOn ℂ (koenigsApprox f z₀ n) U :=
  ((hf.iterate hU n).sub_const z₀).const_mul ((deriv f z₀)⁻¹ ^ n)

/-- On any `f`-invariant set `U` where `f` is analytic on neighborhoods, every Koenigs approximant
is analytic on neighborhoods. -/
theorem analyticOnNhd_koenigsApprox {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : MapsTo f U U) (z₀ : ℂ) (n : ℕ) :
    AnalyticOnNhd ℂ (koenigsApprox f z₀ n) U := fun z hz ↦
  analyticAt_const.mul ((analyticOnNhd_iterate_of_mapsTo hf hU n z hz).sub analyticAt_const)

private lemma hasDerivAt_iterate_of_isFixedPt {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : DifferentiableAt ℂ f z₀) (hfix : IsFixedPt f z₀) (n : ℕ) :
    HasDerivAt (f^[n]) ((deriv f z₀) ^ n) z₀ := by
  induction n with
  | zero => simpa using hasDerivAt_id z₀
  | succ n ih =>
    rw [iterate_succ', pow_succ']
    have hfn : HasDerivAt f (deriv f z₀) (f^[n] z₀) := by
      rw [(hfix.iterate n).eq]; exact hf.hasDerivAt
    exact hfn.comp z₀ ih

/-- Every Koenigs approximant at a fixed point `z₀` with nonzero multiplier has unit derivative at
`z₀`. -/
theorem hasDerivAt_koenigsApprox_self {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : DifferentiableAt ℂ f z₀) (hfix : IsFixedPt f z₀) (h0 : deriv f z₀ ≠ 0) (n : ℕ) :
    HasDerivAt (koenigsApprox f z₀ n) 1 z₀ := by
  have hd :=
    ((hasDerivAt_iterate_of_isFixedPt hf hfix n).sub_const z₀).const_mul ((deriv f z₀)⁻¹ ^ n)
  have hcancel : (deriv f z₀)⁻¹ ^ n * (deriv f z₀) ^ n = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero n h0)]
  rwa [hcancel] at hd

/-- Every Koenigs approximant at a fixed point `z₀` with nonzero multiplier satisfies
`deriv (koenigsApprox f z₀ n) z₀ = 1`. -/
theorem deriv_koenigsApprox_self {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : DifferentiableAt ℂ f z₀) (hfix : IsFixedPt f z₀) (h0 : deriv f z₀ ≠ 0) (n : ℕ) :
    deriv (koenigsApprox f z₀ n) z₀ = 1 :=
  (hasDerivAt_koenigsApprox_self hf hfix h0 n).deriv

/-- The Koenigs coordinate of `f : ℂ → ℂ` at `z₀ : ℂ`, defined as the limit as `n → ∞` of the
Koenigs approximants `koenigsApprox f z₀ n z`. -/
noncomputable def koenigsCoord (f : ℂ → ℂ) (z₀ : ℂ) (z : ℂ) : ℂ :=
  limUnder Filter.atTop (fun n : ℕ ↦ koenigsApprox f z₀ n z)

/-- Definitional unfolding of `Dynamics.koenigsCoord`. -/
theorem koenigsCoord_def (f : ℂ → ℂ) (z₀ z : ℂ) :
    koenigsCoord f z₀ z = limUnder Filter.atTop (fun n : ℕ ↦ koenigsApprox f z₀ n z) := rfl

/-- Whenever the Koenigs approximants at `z` converge to `w`, `koenigsCoord f z₀ z` equals `w`. -/
theorem koenigsCoord_eq_of_tendsto {f : ℂ → ℂ} {z₀ z w : ℂ}
    (h : Tendsto (fun n : ℕ ↦ koenigsApprox f z₀ n z) Filter.atTop (𝓝 w)) :
    koenigsCoord f z₀ z = w := h.limUnder_eq

/-- At any fixed point `z₀` of `f`, the Koenigs coordinate vanishes: `koenigsCoord f z₀ z₀ = 0`. -/
@[simp]
theorem koenigsCoord_self {f : ℂ → ℂ} {z₀ : ℂ} (hfix : IsFixedPt f z₀) :
    koenigsCoord f z₀ z₀ = 0 := by
  refine koenigsCoord_eq_of_tendsto ?_
  simp only [koenigsApprox_self hfix]; exact tendsto_const_nhds

/-- A map `φ : ℂ → ℂ` is a normalized Koenigs linearizer of `f` at `z₀` if `φ` is analytic at `z₀`,
vanishes at `z₀` with derivative `1`, and satisfies Schröder's functional equation
`φ (f z) = deriv f z₀ * φ z` on a neighborhood of `z₀`. -/
def IsKoenigsLinearizer (f φ : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  AnalyticAt ℂ φ z₀ ∧ φ z₀ = 0 ∧ deriv φ z₀ = 1 ∧
    (φ ∘ f) =ᶠ[𝓝 z₀] (fun z ↦ deriv f z₀ * φ z)

/-- Definitional unfolding of `Dynamics.IsKoenigsLinearizer`. -/
theorem isKoenigsLinearizer_def (f φ : ℂ → ℂ) (z₀ : ℂ) :
    IsKoenigsLinearizer f φ z₀ =
      (AnalyticAt ℂ φ z₀ ∧ φ z₀ = 0 ∧ deriv φ z₀ = 1 ∧
        (φ ∘ f) =ᶠ[𝓝 z₀] (fun z ↦ deriv f z₀ * φ z)) := rfl

/-- Characterization of `Dynamics.IsKoenigsLinearizer`. -/
@[simp, grind =]
theorem isKoenigsLinearizer_iff {f φ : ℂ → ℂ} {z₀ : ℂ} :
    IsKoenigsLinearizer f φ z₀ ↔
      AnalyticAt ℂ φ z₀ ∧ φ z₀ = 0 ∧ deriv φ z₀ = 1 ∧
        (φ ∘ f) =ᶠ[𝓝 z₀] (fun z ↦ deriv f z₀ * φ z) := Iff.rfl

namespace IsKoenigsLinearizer

/-- A normalized Koenigs linearizer `φ` at `z₀` is complex analytic at `z₀`. -/
theorem analyticAt {f φ : ℂ → ℂ} {z₀ : ℂ} (h : IsKoenigsLinearizer f φ z₀) :
    AnalyticAt ℂ φ z₀ := h.1

/-- A normalized Koenigs linearizer `φ` at `z₀` is complex differentiable at `z₀`. -/
theorem differentiableAt {f φ : ℂ → ℂ} {z₀ : ℂ} (h : IsKoenigsLinearizer f φ z₀) :
    DifferentiableAt ℂ φ z₀ := h.analyticAt.differentiableAt

/-- A normalized Koenigs linearizer `φ` at `z₀` is continuous at `z₀`. -/
theorem continuousAt {f φ : ℂ → ℂ} {z₀ : ℂ} (h : IsKoenigsLinearizer f φ z₀) :
    ContinuousAt φ z₀ := h.analyticAt.continuousAt

/-- A normalized Koenigs linearizer `φ` at `z₀` vanishes at `z₀`. -/
theorem map_eq_zero {f φ : ℂ → ℂ} {z₀ : ℂ} (h : IsKoenigsLinearizer f φ z₀) : φ z₀ = 0 := h.2.1

/-- A normalized Koenigs linearizer `φ` at `z₀` has unit derivative at `z₀`. -/
theorem deriv_eq_one {f φ : ℂ → ℂ} {z₀ : ℂ} (h : IsKoenigsLinearizer f φ z₀) :
    deriv φ z₀ = 1 := h.2.2.1

/-- A normalized Koenigs linearizer `φ` at `z₀` has nonzero derivative at `z₀`. -/
theorem deriv_ne_zero {f φ : ℂ → ℂ} {z₀ : ℂ} (h : IsKoenigsLinearizer f φ z₀) :
    deriv φ z₀ ≠ 0 := by rw [h.deriv_eq_one]; exact one_ne_zero

/-- A normalized Koenigs linearizer `φ` at `z₀` satisfies `HasDerivAt φ 1 z₀`. -/
theorem hasDerivAt {f φ : ℂ → ℂ} {z₀ : ℂ} (h : IsKoenigsLinearizer f φ z₀) :
    HasDerivAt φ 1 z₀ := h.deriv_eq_one ▸ h.differentiableAt.hasDerivAt

/-- A normalized Koenigs linearizer `φ` at `z₀` satisfies Schröder's equation near `z₀`. -/
theorem comp_eventuallyEq {f φ : ℂ → ℂ} {z₀ : ℂ} (h : IsKoenigsLinearizer f φ z₀) :
    (φ ∘ f) =ᶠ[𝓝 z₀] (fun z ↦ deriv f z₀ * φ z) := h.2.2.2

/-- Iterated Schröder equation `(φ ∘ f^[n]) =ᶠ[𝓝 z₀] (fun z ↦ (deriv f z₀) ^ n * φ z)` near a
continuous fixed point `z₀`. -/
theorem comp_iterate_eventuallyEq {f φ : ℂ → ℂ} {z₀ : ℂ}
    (h : IsKoenigsLinearizer f φ z₀) (hf : ContinuousAt f z₀) (hfix : IsFixedPt f z₀) (n : ℕ) :
    (φ ∘ f^[n]) =ᶠ[𝓝 z₀] (fun z ↦ (deriv f z₀) ^ n * φ z) := by
  have hft : Tendsto f (𝓝 z₀) (𝓝 z₀) := by simpa [hfix.eq] using hf.tendsto
  induction n with
  | zero => filter_upwards with z; simp
  | succ n ih =>
    filter_upwards [hft.eventually ih, h.comp_eventuallyEq] with z hz₁ hz₂
    simp only [Function.comp_apply] at hz₁ hz₂ ⊢
    rw [iterate_succ_apply, hz₁, hz₂, pow_succ]; ring

/-- Germ congruence in the linearizer argument at a continuous fixed point. -/
theorem congr_right {f φ₁ φ₂ : ℂ → ℂ} {z₀ : ℂ}
    (h : IsKoenigsLinearizer f φ₁ z₀) (hφ : φ₁ =ᶠ[𝓝 z₀] φ₂)
    (hf : ContinuousAt f z₀) (hfix : IsFixedPt f z₀) :
    IsKoenigsLinearizer f φ₂ z₀ := by
  have hft : Tendsto f (𝓝 z₀) (𝓝 z₀) := by simpa [hfix.eq] using hf.tendsto
  refine ⟨h.analyticAt.congr hφ, hφ.symm.eq_of_nhds.trans h.map_eq_zero,
    hφ.symm.deriv_eq.trans h.deriv_eq_one, ?_⟩
  filter_upwards [h.comp_eventuallyEq, hφ, hft.eventually hφ] with z hz h₁ h₂
  simp only [Function.comp_apply] at hz ⊢; rw [← h₂, hz, h₁]

/-- Full germ congruence in both `f` and `φ` at a continuous fixed point. -/
theorem congr {f₁ f₂ φ₁ φ₂ : ℂ → ℂ} {z₀ : ℂ}
    (hf_eq : f₁ =ᶠ[𝓝 z₀] f₂) (hφ_eq : φ₁ =ᶠ[𝓝 z₀] φ₂)
    (hf₁ : ContinuousAt f₁ z₀) (hfix₁ : IsFixedPt f₁ z₀) :
    IsKoenigsLinearizer f₁ φ₁ z₀ ↔ IsKoenigsLinearizer f₂ φ₂ z₀ := by
  have hf₂ : ContinuousAt f₂ z₀ := hf₁.congr hf_eq
  have hfix₂ : IsFixedPt f₂ z₀ := by rw [IsFixedPt, ← hf_eq.eq_of_nhds]; exact hfix₁.eq
  constructor <;> intro h
  · have h' := h.congr_right hφ_eq hf₁ hfix₁
    refine ⟨h'.analyticAt, h'.map_eq_zero, h'.deriv_eq_one, ?_⟩
    filter_upwards [h'.comp_eventuallyEq, hf_eq] with z hz hfz
    simp only [Function.comp_apply] at hz ⊢; rw [← hfz, hz, hf_eq.deriv_eq]
  · have h' := h.congr_right hφ_eq.symm hf₂ hfix₂
    refine ⟨h'.analyticAt, h'.map_eq_zero, h'.deriv_eq_one, ?_⟩
    filter_upwards [h'.comp_eventuallyEq, hf_eq] with z hz hfz
    simp only [Function.comp_apply] at hz ⊢; rw [hfz, hz, hf_eq.deriv_eq]

/-- Every normalized Koenigs linearizer `φ` of `f` at a continuous fixed point `z₀` admits an open
partial homeomorphism around `z₀` whose analytic inverse `ψ` satisfies `ψ 0 = z₀`, `deriv ψ 0 = 1`,
and `(f ∘ ψ) =ᶠ[𝓝 0] (fun u ↦ ψ (deriv f z₀ * u))`. -/
theorem exists_openPartialHomeomorph_symm {f φ : ℂ → ℂ} {z₀ : ℂ}
    (h : IsKoenigsLinearizer f φ z₀) (hf : ContinuousAt f z₀) (hfix : IsFixedPt f z₀) :
    ∃ Θ : OpenPartialHomeomorph ℂ ℂ,
      ⇑Θ = φ ∧ z₀ ∈ Θ.source ∧ (0 : ℂ) ∈ Θ.target ∧
      AnalyticOnNhd ℂ φ Θ.source ∧ AnalyticOnNhd ℂ Θ.symm Θ.target ∧
      Θ.symm 0 = z₀ ∧ deriv Θ.symm 0 = 1 ∧
      ∀ᶠ u in 𝓝 (0 : ℂ),
        Θ.symm u ∈ Θ.source ∧ f (Θ.symm u) ∈ Θ.source ∧
          f (Θ.symm u) = Θ.symm (deriv f z₀ * u) := by
  obtain ⟨Θ, hΘ_coe, hz₀_src, -, hφ_src, hψ_tgt⟩ :=
    h.analyticAt.exists_openPartialHomeomorph
      (h.analyticAt.hasStrictDerivAt.hasStrictFDerivAt_equiv h.deriv_ne_zero).hasFDerivAt.fderiv
      univ_mem
  have hΘ0 : Θ z₀ = 0 := by rw [hΘ_coe, h.map_eq_zero]
  have h0_tgt : (0 : ℂ) ∈ Θ.target := hΘ0 ▸ Θ.map_source hz₀_src
  have hψ0 : Θ.symm 0 = z₀ := by rw [← hΘ0, Θ.left_inv hz₀_src]
  have hψ_an0 : AnalyticAt ℂ Θ.symm 0 := hψ_tgt 0 h0_tgt
  have hright_ev : (φ ∘ Θ.symm) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with u hu
    simpa [Function.comp_apply, hΘ_coe] using Θ.right_inv hu
  have hψ_deriv : deriv Θ.symm 0 = 1 := by
    have hφ_at : HasDerivAt φ 1 (Θ.symm 0) := by rw [hψ0]; exact h.hasDerivAt
    have hcomp := hφ_at.comp (0 : ℂ) hψ_an0.differentiableAt.hasDerivAt
    simpa using hcomp.unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hright_ev)
  have hft : Tendsto f (𝓝 z₀) (𝓝 z₀) := by simpa [hfix.eq] using hf.tendsto
  have hV : {z | z ∈ Θ.source ∧ f z ∈ Θ.source ∧ φ (f z) = deriv f z₀ * φ z} ∈ 𝓝 z₀ := by
    filter_upwards [Θ.open_source.mem_nhds hz₀_src,
      hft.eventually (Θ.open_source.mem_nhds hz₀_src), h.comp_eventuallyEq] with z hz₁ hz₂ hz₃
    exact ⟨hz₁, hz₂, hz₃⟩
  have hψ_tends : Tendsto Θ.symm (𝓝 (0 : ℂ)) (𝓝 z₀) := by
    simpa [hψ0] using hψ_an0.continuousAt.tendsto
  refine ⟨Θ, hΘ_coe, hz₀_src, h0_tgt, hφ_src, hψ_tgt, hψ0, hψ_deriv, ?_⟩
  filter_upwards [Θ.open_target.mem_nhds h0_tgt, hψ_tends.eventually hV] with u hu ⟨hu_s, hfu_s, hc⟩
  refine ⟨hu_s, hfu_s, ?_⟩
  have hleft : Θ.symm (φ (f (Θ.symm u))) = f (Θ.symm u) := by
    simpa [hΘ_coe] using Θ.left_inv hfu_s
  have hright : φ (Θ.symm u) = u := by simpa [hΘ_coe] using Θ.right_inv hu
  rw [← hleft, hc, hright]

end IsKoenigsLinearizer

end ApproximantAndLinearizer

/-! ### Koenigs linearization at a geometrically attracting fixed point -/

section AttractingExistence

private lemma exists_quadratic_remainder {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
      ∀ z : ℂ, f z - z₀ - deriv f z₀ * (z - z₀) = (z - z₀) ^ 2 * g z := by
  refine ⟨dslope (dslope f z₀) z₀, (hf.dslope z₀).dslope z₀, fun z ↦ ?_⟩
  have h1 : (z - z₀) * dslope f z₀ z = f z - z₀ := by
    simpa [hfix.eq] using sub_smul_dslope f z₀ z
  have h2 : (z - z₀) * dslope (dslope f z₀) z₀ z = dslope f z₀ z - deriv f z₀ := by
    simpa [dslope_same] using sub_smul_dslope (dslope f z₀) z₀ z
  linear_combination -h1 - (z - z₀) * h2

private lemma exists_contraction_rate {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∃ ρ : ℝ, a < ρ ∧ ρ < 1 ∧ 0 < ρ ∧ ρ ^ 2 < a := by
  let s := Real.sqrt a
  have hs0 : 0 < s := Real.sqrt_pos.mpr h0
  have hsq : s ^ 2 = a := Real.sq_sqrt h0.le
  have hs1 : s < 1 := by nlinarith
  have has : a < s := by nlinarith
  exact ⟨(a + s) / 2, by linarith, by linarith, by linarith, by nlinarith⟩

private lemma exists_contracting_koenigs_ball {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (h0 : 0 < ‖deriv f z₀‖) (h1 : ‖deriv f z₀‖ < 1) :
    ∃ (r ρ C : ℝ), 0 < r ∧ 0 < ρ ∧ ρ < 1 ∧ ρ ^ 2 < ‖deriv f z₀‖ ∧ 0 ≤ C ∧
      AnalyticOnNhd ℂ f (Metric.ball z₀ r) ∧
      MapsTo f (Metric.ball z₀ r) (Metric.ball z₀ r) ∧
      ∀ n : ℕ, ∀ z ∈ Metric.ball z₀ r,
        ‖koenigsApprox f z₀ (n + 1) z - koenigsApprox f z₀ n z‖ ≤
          (C * r ^ 2 / ‖deriv f z₀‖) * (ρ ^ 2 / ‖deriv f z₀‖) ^ n := by
  obtain ⟨g, hg, hrem⟩ := exists_quadratic_remainder hf hfix
  obtain ⟨ρ, haρ, hρ1, hρ0, hρ2⟩ := exists_contraction_rate h0 h1
  let C : ℝ := ‖g z₀‖ + 1
  have hC_pos : 0 < C := by positivity
  have h_open_an : {z : ℂ | AnalyticAt ℂ f z} ∈ 𝓝 z₀ := (isOpen_analyticAt ℂ f).mem_nhds hf
  have h_bound_g : ∀ᶠ z in 𝓝 z₀, ‖g z‖ ≤ C := by
    filter_upwards [Metric.tendsto_nhds.mp hg.continuousAt.tendsto 1 one_pos] with z hz
    rw [dist_eq_norm] at hz; linarith [norm_le_insert' (g z) (g z₀)]
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (inter_mem h_open_an h_bound_g)
  let r : ℝ := min δ ((ρ - ‖deriv f z₀‖) / C)
  have hr : 0 < r := lt_min hδ (div_pos (sub_pos.mpr haρ) hC_pos)
  have hrδ : r ≤ δ := min_le_left _ _
  have hCr : ‖deriv f z₀‖ + C * r ≤ ρ := by
    linarith [(le_div_iff₀' hC_pos).mp (min_le_right δ ((ρ - ‖deriv f z₀‖) / C))]
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball z₀ r) := fun z hz ↦
    (hδ_sub (Metric.ball_subset_ball hrδ hz)).1
  have hg_le : ∀ z ∈ Metric.ball z₀ r, ‖g z‖ ≤ C := fun z hz ↦
    (hδ_sub (Metric.ball_subset_ball hrδ hz)).2
  have hstep_norm : ∀ z ∈ Metric.ball z₀ r, ‖f z - z₀‖ ≤ ρ * ‖z - z₀‖ := by
    intro z hz
    have hzr : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using hz
    have heq : f z - z₀ = deriv f z₀ * (z - z₀) + (z - z₀) ^ 2 * g z := by
      linear_combination hrem z
    calc
      ‖f z - z₀‖ = ‖deriv f z₀ * (z - z₀) + (z - z₀) ^ 2 * g z‖ := by rw [heq]
      _ ≤ ‖deriv f z₀ * (z - z₀)‖ + ‖(z - z₀) ^ 2 * g z‖ := norm_add_le _ _
      _ = ‖deriv f z₀‖ * ‖z - z₀‖ + ‖z - z₀‖ ^ 2 * ‖g z‖ := by simp [norm_pow]
      _ ≤ ‖deriv f z₀‖ * ‖z - z₀‖ + (r * ‖z - z₀‖) * C := by
          gcongr
          · nlinarith [norm_nonneg (z - z₀)]
          · exact hg_le z hz
      _ = (‖deriv f z₀‖ + C * r) * ‖z - z₀‖ := by ring
      _ ≤ ρ * ‖z - z₀‖ := by gcongr
  have hmaps : MapsTo f (Metric.ball z₀ r) (Metric.ball z₀ r) := by
    intro z hz
    have hzr : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using hz
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hstep_norm z hz).trans_lt (by nlinarith [norm_nonneg (z - z₀)])
  have hiter_norm : ∀ z ∈ Metric.ball z₀ r, ∀ n : ℕ, ‖f^[n] z - z₀‖ ≤ ρ ^ n * r := by
    intro z hz n
    induction n with
    | zero =>
      have hzr : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using hz
      simpa using hzr.le
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ']
      exact (hstep_norm _ (hmaps.iterate n hz)).trans (by linear_combination ρ * ih)
  have hd_ne : deriv f z₀ ≠ 0 := norm_pos_iff.mp h0
  refine ⟨r, ρ, C, hr, hρ0, hρ1, hρ2, hC_pos.le, hf_an, hmaps, fun n z hz ↦ ?_⟩
  let w := f^[n] z
  have hpow : (deriv f z₀)⁻¹ ^ n = (deriv f z₀)⁻¹ ^ (n + 1) * deriv f z₀ := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
  have hdiff_eq :
      koenigsApprox f z₀ (n + 1) z - koenigsApprox f z₀ n z =
        (deriv f z₀)⁻¹ ^ (n + 1) * ((w - z₀) ^ 2 * g w) := by
    simp only [koenigsApprox, iterate_succ_apply']
    linear_combination
      (deriv f z₀)⁻¹ ^ (n + 1) * hrem w - (w - z₀) * hpow
  have hwn : ‖w - z₀‖ ≤ ρ ^ n * r := hiter_norm z hz n
  have hgw : ‖g w‖ ≤ C := hg_le w (hmaps.iterate n hz)
  rw [hdiff_eq, norm_mul, norm_pow, norm_inv, norm_mul, norm_pow]
  calc
    ‖deriv f z₀‖⁻¹ ^ (n + 1) * (‖w - z₀‖ ^ 2 * ‖g w‖)
        ≤ ‖deriv f z₀‖⁻¹ ^ (n + 1) * ((ρ ^ n * r) ^ 2 * C) := by gcongr
    _ = (C * r ^ 2 / ‖deriv f z₀‖) * (ρ ^ 2 / ‖deriv f z₀‖) ^ n := by
        rw [pow_succ]; field_simp [h0.ne']; ring

/-- **Koenigs linearization on an invariant attracting disc**: at a fixed point `z₀` of an analytic
germ `f : ℂ → ℂ` with `0 < ‖deriv f z₀‖ < 1`, there exists `r > 0` such that `f` is analytic on
`B(z₀, r)` and maps `B(z₀, r)` into itself, the Koenigs approximants converge uniformly on
`B(z₀, r)` to `koenigsCoord f z₀`, and `koenigsCoord f z₀` is complex differentiable and analytic on
`B(z₀, r)` and satisfies the iterated Schröder equation on `B(z₀, r)`. -/
theorem exists_koenigs_attracting_ball {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (h0 : 0 < ‖deriv f z₀‖) (h1 : ‖deriv f z₀‖ < 1) :
    ∃ r : ℝ, 0 < r ∧
      AnalyticOnNhd ℂ f (Metric.ball z₀ r) ∧
      MapsTo f (Metric.ball z₀ r) (Metric.ball z₀ r) ∧
      TendstoUniformlyOn (koenigsApprox f z₀) (koenigsCoord f z₀) Filter.atTop (Metric.ball z₀ r) ∧
      DifferentiableOn ℂ (koenigsCoord f z₀) (Metric.ball z₀ r) ∧
      AnalyticOnNhd ℂ (koenigsCoord f z₀) (Metric.ball z₀ r) ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ n : ℕ,
        koenigsCoord f z₀ (f^[n] z) = (deriv f z₀) ^ n * koenigsCoord f z₀ z := by
  obtain ⟨r, ρ, C, hr, hρ0, _, hρ2, _, hf_an, hmaps, hdiff_le⟩ :=
    exists_contracting_koenigs_ball hf hfix h0 h1
  let d : ℕ → ℂ → ℂ := fun n z ↦ koenigsApprox f z₀ (n + 1) z - koenigsApprox f z₀ n z
  let u : ℕ → ℝ := fun n ↦ (C * r ^ 2 / ‖deriv f z₀‖) * (ρ ^ 2 / ‖deriv f z₀‖) ^ n
  have hu : Summable u :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one h0).mpr hρ2)).mul_left _
  have htsum : TendstoUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, d k z)
      (fun z ↦ ∑' k, d k z) Filter.atTop (Metric.ball z₀ r) :=
    tendstoUniformlyOn_tsum_nat hu hdiff_le
  let φ_lim : ℂ → ℂ := fun z ↦ koenigsApprox f z₀ 0 z + ∑' k, d k z
  have hunif_lim :
      TendstoUniformlyOn (koenigsApprox f z₀) φ_lim Filter.atTop (Metric.ball z₀ r) := by
    rw [tendstoUniformlyOn_iff] at htsum ⊢
    intro ε hε
    filter_upwards [htsum ε hε] with N hN z hz
    have htel : ∑ k ∈ Finset.range N, d k z = koenigsApprox f z₀ N z - koenigsApprox f z₀ 0 z :=
      Finset.sum_range_sub (fun k ↦ koenigsApprox f z₀ k z) N
    have hdist : dist (φ_lim z) (koenigsApprox f z₀ N z) =
        dist (∑' k, d k z) (∑ k ∈ Finset.range N, d k z) := by
      simp only [φ_lim, htel, dist_eq_norm]; congr 1; ring
    rw [hdist]; exact hN z hz
  have hunif :
      TendstoUniformlyOn (koenigsApprox f z₀) (koenigsCoord f z₀) Filter.atTop
        (Metric.ball z₀ r) :=
    hunif_lim.congr_right fun z hz ↦ (koenigsCoord_eq_of_tendsto (hunif_lim.tendsto_at hz)).symm
  have happrox_diff : ∀ᶠ n : ℕ in Filter.atTop,
      DifferentiableOn ℂ (koenigsApprox f z₀ n) (Metric.ball z₀ r) :=
    Eventually.of_forall fun n ↦
      differentiableOn_koenigsApprox hf_an.differentiableOn hmaps z₀ n
  have hcoord_diff : DifferentiableOn ℂ (koenigsCoord f z₀) (Metric.ball z₀ r) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn happrox_diff isOpen_ball
  have hstep_eq : ∀ z ∈ Metric.ball z₀ r,
      koenigsCoord f z₀ (f z) = deriv f z₀ * koenigsCoord f z₀ z := by
    intro z hz
    have ht1 := hunif.tendsto_at (hmaps hz)
    have ht2 := ((tendsto_add_atTop_iff_nat 1).mpr (hunif.tendsto_at hz)).const_mul (deriv f z₀)
    have hfun : (fun n : ℕ ↦ koenigsApprox f z₀ n (f z)) =
        (fun n : ℕ ↦ deriv f z₀ * koenigsApprox f z₀ (n + 1) z) := by
      ext n; exact koenigsApprox_comp_apply (norm_pos_iff.mp h0) n z
    rw [hfun] at ht1; exact tendsto_nhds_unique ht1 ht2
  refine ⟨r, hr, hf_an, hmaps, hunif, hcoord_diff, hcoord_diff.analyticOnNhd isOpen_ball,
    fun z hz n ↦ ?_⟩
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', hstep_eq _ (hmaps.iterate n hz), ih, pow_succ']; ring

/-- At a geometrically attracting fixed point `z₀`, `koenigsCoord f z₀` is analytic at `z₀`. -/
theorem analyticAt_koenigsCoord {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (h0 : 0 < ‖deriv f z₀‖) (h1 : ‖deriv f z₀‖ < 1) :
    AnalyticAt ℂ (koenigsCoord f z₀) z₀ := by
  obtain ⟨r, hr, _, _, _, _, hcoord_an, _⟩ := exists_koenigs_attracting_ball hf hfix h0 h1
  exact hcoord_an z₀ (Metric.mem_ball_self hr)

/-- At a geometrically attracting fixed point `z₀`, `deriv (koenigsCoord f z₀) z₀ = 1`. -/
theorem deriv_koenigsCoord_self {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (h0 : 0 < ‖deriv f z₀‖) (h1 : ‖deriv f z₀‖ < 1) :
    deriv (koenigsCoord f z₀) z₀ = 1 := by
  obtain ⟨r, hr, hf_an, hmaps, hunif, _, _, _⟩ := exists_koenigs_attracting_ball hf hfix h0 h1
  have happrox_diff : ∀ᶠ n : ℕ in Filter.atTop,
      DifferentiableOn ℂ (koenigsApprox f z₀ n) (Metric.ball z₀ r) :=
    Eventually.of_forall fun n ↦
      differentiableOn_koenigsApprox hf_an.differentiableOn hmaps z₀ n
  have hderiv_tends :
      Tendsto (fun n : ℕ ↦ deriv (koenigsApprox f z₀ n) z₀) Filter.atTop
        (𝓝 (deriv (koenigsCoord f z₀) z₀)) :=
    (hunif.tendstoLocallyUniformlyOn.deriv happrox_diff isOpen_ball).tendsto_at
      (Metric.mem_ball_self hr)
  have hconst : (fun n : ℕ ↦ deriv (koenigsApprox f z₀ n) z₀) = fun _ ↦ (1 : ℂ) := by
    ext n; exact deriv_koenigsApprox_self hf.differentiableAt hfix (norm_pos_iff.mp h0) n
  rw [hconst] at hderiv_tends
  exact tendsto_nhds_unique hderiv_tends tendsto_const_nhds

/-- At a geometrically attracting fixed point `z₀`, `koenigsCoord f z₀` satisfies Schröder's
functional equation on a neighborhood of `z₀`. -/
theorem koenigsCoord_comp_eventuallyEq {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (h0 : 0 < ‖deriv f z₀‖) (h1 : ‖deriv f z₀‖ < 1) :
    (koenigsCoord f z₀ ∘ f) =ᶠ[𝓝 z₀] (fun z ↦ deriv f z₀ * koenigsCoord f z₀ z) := by
  obtain ⟨r, hr, _, _, _, _, _, hiter⟩ := exists_koenigs_attracting_ball hf hfix h0 h1
  filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
  simpa [Function.comp_apply] using hiter z hz 1

/-- **Attracting Koenigs linearization**: at a fixed point `z₀` of an analytic germ `f : ℂ → ℂ`
with `0 < ‖deriv f z₀‖ < 1`, `koenigsCoord f z₀` is a normalized Koenigs linearizer of `f` at
`z₀`. -/
theorem isKoenigsLinearizer_koenigsCoord {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (h0 : 0 < ‖deriv f z₀‖) (h1 : ‖deriv f z₀‖ < 1) :
    IsKoenigsLinearizer f (koenigsCoord f z₀) z₀ :=
  ⟨analyticAt_koenigsCoord hf hfix h0 h1, koenigsCoord_self hfix,
    deriv_koenigsCoord_self hf hfix h0 h1, koenigsCoord_comp_eventuallyEq hf hfix h0 h1⟩

/-- Every geometrically attracting fixed point of a complex analytic germ admits a normalized
Koenigs linearizer. -/
theorem exists_isKoenigsLinearizer_of_norm_deriv_lt_one {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (h0 : 0 < ‖deriv f z₀‖) (h1 : ‖deriv f z₀‖ < 1) :
    ∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀ :=
  ⟨koenigsCoord f z₀, isKoenigsLinearizer_koenigsCoord hf hfix h0 h1⟩

/-- **Local Koenigs inverse on a disc**: at a fixed point `z₀` of an analytic germ `f : ℂ → ℂ` with
`0 < ‖deriv f z₀‖ < 1`, there exist `r₀ > 0` and an injective analytic map `ψ : ℂ → ℂ` on
`B(0, r₀)` with `ψ 0 = z₀` and `deriv ψ 0 = 1` conjugating `u ↦ deriv f z₀ * u` and its iterates to
`f` and its iterates on `B(0, r₀)`, with `f^[n] (ψ u) → z₀` as `n → ∞`. -/
theorem exists_koenigs_inverse_ball {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (h0 : 0 < ‖deriv f z₀‖) (h1 : ‖deriv f z₀‖ < 1) :
    ∃ (r₀ : ℝ) (ψ : ℂ → ℂ),
      0 < r₀ ∧ AnalyticOnNhd ℂ ψ (Metric.ball (0 : ℂ) r₀) ∧
      InjOn ψ (Metric.ball (0 : ℂ) r₀) ∧ ψ 0 = z₀ ∧ deriv ψ 0 = 1 ∧
      (∀ u ∈ Metric.ball (0 : ℂ) r₀, f (ψ u) = ψ (deriv f z₀ * u)) ∧
      (∀ u ∈ Metric.ball (0 : ℂ) r₀, ∀ n : ℕ, f^[n] (ψ u) = ψ ((deriv f z₀) ^ n * u)) ∧
      (∀ u ∈ Metric.ball (0 : ℂ) r₀, Tendsto (fun n : ℕ ↦ f^[n] (ψ u)) Filter.atTop (𝓝 z₀)) := by
  obtain ⟨Θ, _, _, h0_tgt, _, hψ_tgt, hψ0, hψ_deriv, hconj_ev⟩ :=
    (isKoenigsLinearizer_koenigsCoord hf hfix h0 h1).exists_openPartialHomeomorph_symm
      hf.continuousAt hfix
  have hnhds :
      {u : ℂ | u ∈ Θ.target ∧ f (Θ.symm u) = Θ.symm (deriv f z₀ * u)} ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt, hconj_ev] with u hu hcu
    exact ⟨hu, hcu.2.2⟩
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hball_tgt : Metric.ball (0 : ℂ) r₀ ⊆ Θ.target := fun u hu ↦ (hball_sub hu).1
  have hstep : ∀ u ∈ Metric.ball (0 : ℂ) r₀, f (Θ.symm u) = Θ.symm (deriv f z₀ * u) :=
    fun u hu ↦ (hball_sub hu).2
  have hmul_mem : ∀ u ∈ Metric.ball (0 : ℂ) r₀, ∀ n : ℕ,
      (deriv f z₀) ^ n * u ∈ Metric.ball (0 : ℂ) r₀ := by
    intro u hu n
    have hur : ‖u‖ < r₀ := by simpa using hu
    have hpow_le : ‖deriv f z₀‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) h1.le
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg u) hpow_le).trans_lt hur
  have hiter : ∀ u ∈ Metric.ball (0 : ℂ) r₀, ∀ n : ℕ,
      f^[n] (Θ.symm u) = Θ.symm ((deriv f z₀) ^ n * u) := by
    intro u hu n
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih, hstep _ (hmul_mem u hu n), pow_succ']; ring_nf
  have htends : ∀ u ∈ Metric.ball (0 : ℂ) r₀,
      Tendsto (fun n : ℕ ↦ f^[n] (Θ.symm u)) Filter.atTop (𝓝 z₀) := by
    intro u hu
    have hpow0 : Tendsto (fun n : ℕ ↦ (deriv f z₀) ^ n * u) Filter.atTop (𝓝 (0 : ℂ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).mul_const u
    have hψ_tends : Tendsto Θ.symm (𝓝 (0 : ℂ)) (𝓝 z₀) := by
      simpa [hψ0] using (hψ_tgt 0 h0_tgt).continuousAt.tendsto
    exact (hψ_tends.comp hpow0).congr' (Eventually.of_forall fun n ↦ (hiter u hu n).symm)
  exact ⟨r₀, Θ.symm, hr₀, hψ_tgt.mono hball_tgt, Θ.symm.injOn.mono hball_tgt,
    hψ0, hψ_deriv, hstep, hiter, htends⟩

end AttractingExistence

/-! ### Uniqueness of Schröder solutions, repelling linearization, and witnesses -/

section UniquenessAndRepelling

/-- **Homogeneous Schröder germ rigidity at the origin**: if `H : ℂ → ℂ` is analytic at `0` with
`H 0 = 0` and `H (μ * u) = μ * H u` near `0` for `0 < ‖μ‖` and `‖μ‖ ≠ 1`, then
`H u = deriv H 0 * u` on a neighborhood of `0`. -/
theorem eventuallyEq_deriv_mul_of_comp_mul_eventuallyEq {H : ℂ → ℂ} {μ : ℂ}
    (hH : AnalyticAt ℂ H 0) (hH0 : H 0 = 0)
    (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ ≠ 1)
    (hconj : (fun u ↦ H (μ * u)) =ᶠ[𝓝 (0 : ℂ)] (fun u ↦ μ * H u)) :
    H =ᶠ[𝓝 (0 : ℂ)] (fun u ↦ deriv H 0 * u) := by
  let D : ℂ → ℂ := fun u ↦ H u - deriv H 0 * u
  have hD_an : AnalyticAt ℂ D 0 := hH.sub (analyticAt_const.mul analyticAt_id)
  have hD0 : D 0 = 0 := by simp [D, hH0]
  have hDd : deriv D 0 = 0 := by
    have hd : HasDerivAt D (deriv H 0 - deriv H 0 * 1) 0 :=
      hH.differentiableAt.hasDerivAt.sub ((hasDerivAt_id (0 : ℂ)).const_mul (deriv H 0))
    simpa using hd.deriv
  have hD_conj : ∀ᶠ u in 𝓝 (0 : ℂ), D (μ * u) = μ * D u := by
    filter_upwards [hconj] with u (hu : H (μ * u) = μ * H u)
    simp only [D]; linear_combination hu
  suffices hD_zero : ∀ᶠ u in 𝓝 (0 : ℂ), D u = 0 by
    filter_upwards [hD_zero] with u hu; exact sub_eq_zero.mp hu
  by_contra hnot
  obtain ⟨k, G, hG_an, hG0, hDG⟩ := hD_an.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot
  have hDG' : ∀ᶠ u in 𝓝 (0 : ℂ), D u = u ^ k * G u := by
    filter_upwards [hDG] with u hu; simpa [smul_eq_mul] using hu
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hG0 ((by simpa using hDG'.self_of_nhds : D 0 = G 0).symm.trans hD0)
  have hk1 : k ≠ 1 := by
    rintro rfl
    have hDG1 : D =ᶠ[𝓝 (0 : ℂ)] (fun u ↦ u * G u) := by
      filter_upwards [hDG'] with u hu; simpa using hu
    have hdG : HasDerivAt (fun u ↦ u * G u) (1 * G 0 + (0 : ℂ) * deriv G 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hG_an.differentiableAt.hasDerivAt
    have hdD : deriv D 0 = G 0 := by rw [hDG1.deriv_eq]; simpa using hdG.deriv
    exact hG0 (hdD.symm.trans hDd)
  have hk2 : 2 ≤ k := by omega
  have hμ_cont : Continuous (fun u : ℂ ↦ μ * u) := continuous_const.mul continuous_id'
  have hμ_tends : Tendsto (fun u : ℂ ↦ μ * u) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using hμ_cont.tendsto (0 : ℂ)
  have hG_punct : ∀ᶠ u in 𝓝[≠] (0 : ℂ), μ ^ k * G (μ * u) = μ * G u := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hD_conj, hDG', hμ_tends.eventually hDG'] with u h₁ h₂ h₃ hu
    apply mul_left_cancel₀ (pow_ne_zero k hu)
    calc
      u ^ k * (μ ^ k * G (μ * u)) = (μ * u) ^ k * G (μ * u) := by rw [mul_pow]; ring
      _ = D (μ * u) := h₃.symm
      _ = μ * D u := h₁
      _ = μ * (u ^ k * G u) := by rw [h₂]
      _ = u ^ k * (μ * G u) := by ring
  have hG_lhs_an : AnalyticAt ℂ (fun u ↦ μ ^ k * G (μ * u)) 0 :=
    analyticAt_const.mul (hG_an.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero μ))
  have hG_ev : ∀ᶠ u in 𝓝 (0 : ℂ), μ ^ k * G (μ * u) = μ * G u :=
    (hG_lhs_an.frequently_eq_iff_eventually_eq (analyticAt_const.mul hG_an)).mp hG_punct.frequently
  have hμ_pow : μ ^ k = μ := mul_right_cancel₀ hG0 (by simpa using hG_ev.self_of_nhds)
  have hnorm_pow : ‖μ‖ ^ (k - 1) = 1 := by
    have hnorm_eq : ‖μ‖ ^ k = ‖μ‖ := by simpa [norm_pow] using congrArg norm hμ_pow
    have hk_split : k = (k - 1) + 1 := by omega
    rw [hk_split, pow_succ] at hnorm_eq
    exact mul_right_cancel₀ h0.ne' (by simpa using hnorm_eq)
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · linarith [pow_lt_one₀ (norm_nonneg μ) hlt (by omega : k - 1 ≠ 0)]
  · linarith [one_lt_pow₀ hgt (by omega : k - 1 ≠ 0)]

/-- **Uniqueness of Schröder solutions up to scalar**: if `φ` is a normalized Koenigs linearizer of
`f` at a fixed point `z₀` with `0 < ‖deriv f z₀‖` and `‖deriv f z₀‖ ≠ 1`, then any analytic germ
`ψ` at `z₀` with `ψ z₀ = 0` solving `(ψ ∘ f) =ᶠ[𝓝 z₀] (fun z ↦ deriv f z₀ * ψ z)` satisfies
`ψ =ᶠ[𝓝 z₀] (fun z ↦ deriv ψ z₀ * φ z)`. -/
theorem eventuallyEq_const_mul_of_isKoenigsLinearizer {f φ ψ : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (h0 : 0 < ‖deriv f z₀‖) (h1 : ‖deriv f z₀‖ ≠ 1)
    (hφ : IsKoenigsLinearizer f φ z₀)
    (hψ_an : AnalyticAt ℂ ψ z₀) (hψ0 : ψ z₀ = 0)
    (hψ_conj : (ψ ∘ f) =ᶠ[𝓝 z₀] (fun z ↦ deriv f z₀ * ψ z)) :
    ψ =ᶠ[𝓝 z₀] (fun z ↦ deriv ψ z₀ * φ z) := by
  obtain ⟨Θ, hΘ_coe, hz₀_src, h0_tgt, _, hθ_tgt, hθ0, hθ_deriv, hθ_conj⟩ :=
    hφ.exists_openPartialHomeomorph_symm hf.continuousAt hfix
  let H : ℂ → ℂ := ψ ∘ Θ.symm
  have hθ_an0 : AnalyticAt ℂ Θ.symm 0 := hθ_tgt 0 h0_tgt
  have hH_an : AnalyticAt ℂ H 0 := hψ_an.comp_of_eq hθ_an0 hθ0
  have hH0 : H 0 = 0 := by simp [H, hθ0, hψ0]
  have hH_deriv : deriv H 0 = deriv ψ z₀ := by
    have hψ_at : HasDerivAt ψ (deriv ψ z₀) (Θ.symm 0) := by
      rw [hθ0]; exact hψ_an.differentiableAt.hasDerivAt
    have hθ_at : HasDerivAt Θ.symm 1 0 := hθ_deriv ▸ hθ_an0.differentiableAt.hasDerivAt
    simpa using (hψ_at.comp (0 : ℂ) hθ_at).deriv
  have hθ_tends : Tendsto Θ.symm (𝓝 (0 : ℂ)) (𝓝 z₀) := by
    simpa [hθ0] using hθ_an0.continuousAt.tendsto
  have hH_conj : (fun u ↦ H (deriv f z₀ * u)) =ᶠ[𝓝 (0 : ℂ)] (fun u ↦ deriv f z₀ * H u) := by
    filter_upwards [hθ_conj, hθ_tends.eventually hψ_conj] with u hu₁ hu₂
    simp only [H, Function.comp_apply] at hu₂ ⊢; rw [← hu₁.2.2, hu₂]
  have hH_lin : H =ᶠ[𝓝 (0 : ℂ)] (fun u ↦ deriv ψ z₀ * u) := by
    simpa [hH_deriv] using
      eventuallyEq_deriv_mul_of_comp_mul_eventuallyEq hH_an hH0 h0 h1 hH_conj
  have hφ_tends : Tendsto φ (𝓝 z₀) (𝓝 (0 : ℂ)) := by
    simpa [hφ.map_eq_zero] using hφ.continuousAt.tendsto
  filter_upwards [Θ.open_source.mem_nhds hz₀_src, hφ_tends.eventually hH_lin] with z hz₁ hz₂
  have hleft : Θ.symm (φ z) = z := by simpa [hΘ_coe] using Θ.left_inv hz₁
  simpa [H, Function.comp_apply, hleft] using hz₂

/-- **Normalized germ uniqueness**: any two normalized Koenigs linearizers of `f` at a fixed point
`z₀` with `0 < ‖deriv f z₀‖` and `‖deriv f z₀‖ ≠ 1` agree on a neighborhood of `z₀`. -/
theorem IsKoenigsLinearizer.eventuallyEq {f φ₁ φ₂ : ℂ → ℂ} {z₀ : ℂ}
    (hφ₁ : IsKoenigsLinearizer f φ₁ z₀) (hφ₂ : IsKoenigsLinearizer f φ₂ z₀)
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (h0 : 0 < ‖deriv f z₀‖) (h1 : ‖deriv f z₀‖ ≠ 1) :
    φ₁ =ᶠ[𝓝 z₀] φ₂ := by
  simpa [hφ₁.deriv_eq_one] using
    eventuallyEq_const_mul_of_isKoenigsLinearizer hf hfix h0 h1 hφ₂
      hφ₁.analyticAt hφ₁.map_eq_zero hφ₁.comp_eventuallyEq

/-- Every normalized Koenigs linearizer at a geometrically attracting fixed point `z₀` coincides as
a germ at `z₀` with `koenigsCoord f z₀`. -/
theorem IsKoenigsLinearizer.eventuallyEq_koenigsCoord {f φ : ℂ → ℂ} {z₀ : ℂ}
    (hφ : IsKoenigsLinearizer f φ z₀)
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (h0 : 0 < ‖deriv f z₀‖) (h1 : ‖deriv f z₀‖ < 1) :
    φ =ᶠ[𝓝 z₀] koenigsCoord f z₀ :=
  hφ.eventuallyEq (isKoenigsLinearizer_koenigsCoord hf hfix h0 h1) hf hfix h0 h1.ne

/-- **Repelling Koenigs linearization**: if `f : ℂ → ℂ` is analytic at a fixed point `z₀` with
`1 < ‖deriv f z₀‖`, then `f` admits a normalized Koenigs linearizer at `z₀`. -/
theorem exists_isKoenigsLinearizer_of_one_lt_norm_deriv {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀) (h1 : 1 < ‖deriv f z₀‖) :
    ∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀ := by
  have h0 : 0 < ‖deriv f z₀‖ := zero_lt_one.trans h1
  have hd_ne : deriv f z₀ ≠ 0 := norm_pos_iff.mp h0
  obtain ⟨Θ, hΘ_coe, hz₀_src, -, _, h_symm_an⟩ :=
    hf.exists_openPartialHomeomorph
      (hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hd_ne).hasFDerivAt.fderiv univ_mem
  let g : ℂ → ℂ := Θ.symm
  have hΘ_z₀ : Θ z₀ = z₀ := by rw [hΘ_coe, hfix.eq]
  have hz₀_tgt : z₀ ∈ Θ.target := hΘ_z₀ ▸ Θ.map_source hz₀_src
  have hg_an : AnalyticAt ℂ g z₀ := h_symm_an z₀ hz₀_tgt
  have hg_fix : IsFixedPt g z₀ :=
    (congrArg Θ.symm hΘ_z₀.symm).trans (Θ.left_inv hz₀_src)
  have hfg_ev : (f ∘ g) =ᶠ[𝓝 z₀] id := by
    filter_upwards [Θ.open_target.mem_nhds hz₀_tgt] with w hw
    simpa [g, Function.comp_apply, hΘ_coe] using Θ.right_inv hw
  have hgf_ev : (g ∘ f) =ᶠ[𝓝 z₀] id := by
    filter_upwards [Θ.open_source.mem_nhds hz₀_src] with z hz
    simpa [g, Function.comp_apply, hΘ_coe] using Θ.left_inv hz
  have hderiv_g : deriv g z₀ = (deriv f z₀)⁻¹ := by
    have hf_at : HasDerivAt f (deriv f z₀) (g z₀) := by
      rw [hg_fix.eq]; exact hf.differentiableAt.hasDerivAt
    have hcomp := hf_at.comp z₀ hg_an.differentiableAt.hasDerivAt
    exact eq_inv_of_mul_eq_one_right
      (hcomp.unique ((hasDerivAt_id z₀).congr_of_eventuallyEq hfg_ev))
  have hg0 : 0 < ‖deriv g z₀‖ := by rw [hderiv_g, norm_inv]; exact inv_pos.mpr h0
  have hg1 : ‖deriv g z₀‖ < 1 := by rw [hderiv_g, norm_inv]; exact inv_lt_one_of_one_lt₀ h1
  have hφg := isKoenigsLinearizer_koenigsCoord hg_an hg_fix hg0 hg1
  refine ⟨koenigsCoord g z₀, hφg.analyticAt, hφg.map_eq_zero, hφg.deriv_eq_one, ?_⟩
  have hft : Tendsto f (𝓝 z₀) (𝓝 z₀) := by simpa [hfix.eq] using hf.continuousAt.tendsto
  filter_upwards [hgf_ev, hft.eventually hφg.comp_eventuallyEq] with z hz₁ hz₂
  simp only [Function.comp_apply, id_eq] at hz₁ hz₂ ⊢
  rw [hz₁, hderiv_g] at hz₂
  calc
    koenigsCoord g z₀ (f z)
        = deriv f z₀ * ((deriv f z₀)⁻¹ * koenigsCoord g z₀ (f z)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
    _ = deriv f z₀ * koenigsCoord g z₀ z := by rw [← hz₂]

/-- **Hyperbolic Koenigs linearization**: any fixed point `z₀` of a complex analytic germ `f` with
`0 < ‖deriv f z₀‖` and `‖deriv f z₀‖ ≠ 1` admits a normalized Koenigs linearizer. -/
theorem exists_isKoenigsLinearizer_of_norm_deriv_ne_one {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (h0 : 0 < ‖deriv f z₀‖) (h1 : ‖deriv f z₀‖ ≠ 1) :
    ∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀ := by
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact exists_isKoenigsLinearizer_of_norm_deriv_lt_one hf hfix h0 hlt
  · exact exists_isKoenigsLinearizer_of_one_lt_norm_deriv hf hfix hgt

/-- **Superattracting obstruction**: at a continuous fixed point `z₀` with `deriv f z₀ = 0`, if `f`
is not locally constant on a neighborhood of `z₀`, then no normalized Koenigs linearizer of `f` can
exist at `z₀`. -/
theorem not_isKoenigsLinearizer_of_deriv_eq_zero {f φ : ℂ → ℂ} {z₀ : ℂ}
    (hf : ContinuousAt f z₀) (hfix : IsFixedPt f z₀) (hd0 : deriv f z₀ = 0)
    (hne : ¬ (f =ᶠ[𝓝 z₀] fun _ ↦ z₀)) :
    ¬ IsKoenigsLinearizer f φ z₀ := by
  intro hφ
  apply hne
  have hdslope_ne : ∀ᶠ w in 𝓝 z₀, dslope φ z₀ w ≠ 0 :=
    (hφ.analyticAt.dslope z₀).continuousAt.eventually_ne
      (by rw [dslope_same]; exact hφ.deriv_ne_zero)
  have hφ_inj0 : ∀ᶠ w in 𝓝 z₀, φ w = 0 → w = z₀ := by
    filter_upwards [hdslope_ne] with w hw hφw
    have hsub : (w - z₀) * dslope φ z₀ w = 0 := by
      simpa [hφ.map_eq_zero, hφw] using sub_smul_dslope φ z₀ w
    exact (mul_eq_zero.mp hsub).elim sub_eq_zero.mp fun hds ↦ False.elim (hw hds)
  have hft : Tendsto f (𝓝 z₀) (𝓝 z₀) := by simpa [hfix.eq] using hf.tendsto
  filter_upwards [hft.eventually hφ_inj0, hφ.comp_eventuallyEq] with z hz₁ hz₂
  simp only [Function.comp_apply, hd0, zero_mul] at hz₂
  exact hz₁ hz₂

/-! ### Explicit positive and negative witnesses on `ℂ` -/

private lemma iterate_const_mul (c : ℂ) (n : ℕ) (z : ℂ) :
    (fun w : ℂ ↦ c * w)^[n] z = c ^ n * z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, pow_succ']; ring

/-- For any nonzero multiplier `c : ℂ`, every Koenigs approximant of `z ↦ c * z` at `0` is `id`. -/
@[simp]
theorem koenigsApprox_const_mul {c : ℂ} (hc : c ≠ 0) (n : ℕ) (z : ℂ) :
    koenigsApprox (fun w : ℂ ↦ c * w) 0 n z = z := by
  have hd : deriv (fun w : ℂ ↦ c * w) 0 = c := by simp
  rw [koenigsApprox_def, hd, iterate_const_mul, sub_zero, ← mul_assoc, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero n hc), one_mul]

/-- For any nonzero multiplier `c : ℂ`, the Koenigs coordinate of `z ↦ c * z` at `0` is `id`. -/
@[simp]
theorem koenigsCoord_const_mul {c : ℂ} (hc : c ≠ 0) :
    koenigsCoord (fun w : ℂ ↦ c * w) 0 = id := by
  ext z
  refine koenigsCoord_eq_of_tendsto ?_
  simp only [koenigsApprox_const_mul hc, id_eq]; exact tendsto_const_nhds

/-- For any `c : ℂ`, the identity map is a normalized Koenigs linearizer of `z ↦ c * z` at `0`. -/
theorem isKoenigsLinearizer_id_const_mul (c : ℂ) :
    IsKoenigsLinearizer (fun z : ℂ ↦ c * z) id 0 := by
  have hd : deriv (fun z : ℂ ↦ c * z) 0 = c := by simp
  refine ⟨analyticAt_id, rfl, deriv_id (0 : ℂ), ?_⟩
  filter_upwards with z; simp [hd]

/-- Positive linear witness: `id` is a normalized Koenigs linearizer of `z ↦ (1 / 2) * z` at `0`. -/
theorem isKoenigsLinearizer_id_half_mul :
    IsKoenigsLinearizer (fun z : ℂ ↦ (1 / 2 : ℂ) * z) id 0 :=
  isKoenigsLinearizer_id_const_mul (1 / 2 : ℂ)

private lemma deriv_half_mul_add_sq :
    deriv (fun z : ℂ ↦ (1 / 2 : ℂ) * z + z ^ 2) 0 = (1 / 2 : ℂ) := by
  have h1 : HasDerivAt (fun z : ℂ ↦ (1 / 2 : ℂ) * z) ((1 / 2 : ℂ) * 1) 0 :=
    (hasDerivAt_id (0 : ℂ)).const_mul (1 / 2 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) ((2 : ℂ) * (0 : ℂ) ^ (2 - 1)) 0 :=
    hasDerivAt_pow 2 (0 : ℂ)
  have h12 : HasDerivAt (fun z : ℂ ↦ (1 / 2 : ℂ) * z + z ^ 2) (1 / 2 : ℂ) 0 := by
    simpa using h1.fun_add h2
  exact h12.deriv

private lemma not_eventuallyEq_sq_zero :
    ¬ ((fun z : ℂ ↦ z ^ 2) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ)) := by
  intro hev
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  let w : ℂ := ((r / 2 : ℝ) : ℂ)
  have hw_mem : w ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (by positivity)) (hball hw_mem)

/-- Positive nonlinear witness: the Koenigs coordinate of `z ↦ (1 / 2) * z + z ^ 2` at `0` is a
normalized Koenigs linearizer. -/
theorem isKoenigsLinearizer_koenigsCoord_half_mul_add_sq :
    IsKoenigsLinearizer (fun z : ℂ ↦ (1 / 2 : ℂ) * z + z ^ 2)
      (koenigsCoord (fun z : ℂ ↦ (1 / 2 : ℂ) * z + z ^ 2) 0) 0 := by
  let f : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z + z ^ 2
  have hf : AnalyticAt ℂ f 0 := (analyticAt_const.mul analyticAt_id).add (analyticAt_id.pow 2)
  have hfix : IsFixedPt f 0 := by simp [IsFixedPt, f]
  have hnorm : ‖deriv f 0‖ = (1 / 2 : ℝ) := by
    rw [show deriv f 0 = 1 / 2 from deriv_half_mul_add_sq]; norm_num
  exact isKoenigsLinearizer_koenigsCoord hf hfix (by linarith) (by linarith)

/-- No normalized Koenigs linearizer `φ` of `z ↦ (1 / 2) * z + z ^ 2` at `0` can agree with `id` on
a neighborhood of `0`. -/
theorem not_eventuallyEq_id_of_isKoenigsLinearizer_half_mul_add_sq {φ : ℂ → ℂ}
    (hφ : IsKoenigsLinearizer (fun z : ℂ ↦ (1 / 2 : ℂ) * z + z ^ 2) φ 0) :
    ¬ (φ =ᶠ[𝓝 (0 : ℂ)] id) := by
  intro hid
  let f : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z + z ^ 2
  have hf_cont : ContinuousAt f 0 :=
    (continuousAt_const.mul continuousAt_id).add (continuousAt_id.pow 2)
  have hfix : IsFixedPt f 0 := by simp [IsFixedPt, f]
  have hft : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by simpa [hfix.eq] using hf_cont.tendsto
  apply not_eventuallyEq_sq_zero
  filter_upwards [hφ.comp_eventuallyEq, hid, hft.eventually hid] with z hz₁ hz₂ hz₃
  simp only [Function.comp_apply, id_eq] at hz₁ hz₂ hz₃
  change φ (f z) = deriv f 0 * φ z at hz₁
  rw [hz₃, hz₂, show deriv f 0 = 1 / 2 from deriv_half_mul_add_sq] at hz₁
  change (1 / 2 : ℂ) * z + z ^ 2 = (1 / 2 : ℂ) * z at hz₁
  linear_combination hz₁

/-- Non-triviality witness: `z ↦ (1 / 2) * z + z ^ 2` admits a normalized Koenigs linearizer at `0`
whose germ differs from `id`. -/
theorem exists_isKoenigsLinearizer_half_mul_add_sq_not_eventuallyEq_id :
    ∃ φ : ℂ → ℂ,
      IsKoenigsLinearizer (fun z : ℂ ↦ (1 / 2 : ℂ) * z + z ^ 2) φ 0 ∧
        ¬ (φ =ᶠ[𝓝 (0 : ℂ)] id) :=
  ⟨_, isKoenigsLinearizer_koenigsCoord_half_mul_add_sq,
    not_eventuallyEq_id_of_isKoenigsLinearizer_half_mul_add_sq
      isKoenigsLinearizer_koenigsCoord_half_mul_add_sq⟩

/-- Negative witness: `id` is not a normalized Koenigs linearizer of `z ↦ (1 / 2) * z + z ^ 2` at
`0`. -/
theorem not_isKoenigsLinearizer_id_half_mul_add_sq :
    ¬ IsKoenigsLinearizer (fun z : ℂ ↦ (1 / 2 : ℂ) * z + z ^ 2) id 0 := fun h ↦
  not_eventuallyEq_id_of_isKoenigsLinearizer_half_mul_add_sq h EventuallyEq.rfl

/-- Superattracting negative witness: the squaring map `z ↦ z ^ 2` at `0` admits no normalized
Koenigs linearizer. -/
theorem not_exists_isKoenigsLinearizer_sq :
    ¬ ∃ φ : ℂ → ℂ, IsKoenigsLinearizer (fun z : ℂ ↦ z ^ 2) φ 0 := by
  rintro ⟨φ, hφ⟩
  have hf : ContinuousAt (fun z : ℂ ↦ z ^ 2) 0 := continuousAt_id.pow 2
  have hfix : IsFixedPt (fun z : ℂ ↦ z ^ 2) 0 := by simp [IsFixedPt]
  have hd0 : deriv (fun z : ℂ ↦ z ^ 2) 0 = 0 := by simp [(hasDerivAt_pow 2 (0 : ℂ)).deriv]
  exact not_isKoenigsLinearizer_of_deriv_eq_zero hf hfix hd0 not_eventuallyEq_sq_zero hφ

end UniquenessAndRepelling

end Dynamics
