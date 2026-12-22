module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Autonomous Integrability, Functional Independence, and Dimension-Preserving Maps

Under standard Lean axioms, foundational definitions, coordinate calculus equivalences,
regularity-downgrading lemmas, and positive/negative separation witnesses for `C^k` and polynomial
first integrals, functional and dense independence, complete integrability, and dimension-preserving
maps on real normed vector spaces and `Fin n → ℝ`.

## Main definitions

- `PaperLib.Dynamics.IsFullMeasureOpenOn`: open subset `W ⊆ Ω` with `volume (Ω \ W) = 0`.
- `PaperLib.Dynamics.IsLocallyNonconstantOn`: scalar function non-constant on every nonempty
  open subset of `Ω`.
- `PaperLib.Dynamics.PreservesDimensionOn`: map sending every nonempty open subset of `Ω` to an
  image with nonempty interior.
- `PaperLib.Dynamics.IsFirstIntegralOn`, `PaperLib.Dynamics.IsLocallyFirstIntegralAt`: `C^k`
  (`1 ≤ k`) and local first integrals of an autonomous vector field.
- `PaperLib.Dynamics.IsDenselyIndependentOn`, `PaperLib.Dynamics.IsFunctionallyIndependentOn`:
  linearly independent differentials on a dense open subset or full-measure open subset of `Ω`.
- `PaperLib.Dynamics.IsCompletelyIntegrableOn`,
  `PaperLib.Dynamics.IsLocallyCompletelyIntegrableAt`: `Module.finrank ℝ E - 1` functionally
  independent `C^k` first integrals on `Ω` or near `p`.
- `PaperLib.Dynamics.IsPolynomiallyFirstIntegralOn`,
  `PaperLib.Dynamics.IsPolynomiallyCompletelyIntegrableOn`: multivariate polynomial first
  integrals and polynomial complete integrability on `Fin n → ℝ`.

## Main results

- **Full-measure open sets & local non-constancy**:
  `PaperLib.Dynamics.isFullMeasureOpenOn_def`, `PaperLib.Dynamics.isFullMeasureOpenOn_iff`,
  `PaperLib.Dynamics.isFullMeasureOpenOn_self`,
  `PaperLib.Dynamics.IsFullMeasureOpenOn.inter_open`,
  `PaperLib.Dynamics.isLocallyNonconstantOn_def`, `PaperLib.Dynamics.isLocallyNonconstantOn_iff`,
  `PaperLib.Dynamics.IsLocallyNonconstantOn.mono`,
  `PaperLib.Dynamics.not_isLocallyNonconstantOn_const`.
- **Dimension-preserving maps**:
  `PaperLib.Dynamics.preservesDimensionOn_def`, `PaperLib.Dynamics.preservesDimensionOn_iff`,
  `PaperLib.Dynamics.PreservesDimensionOn.mono`, `PaperLib.Dynamics.preservesDimensionOn_id`,
  `PaperLib.Dynamics.IsOpenMap.preservesDimensionOn`,
  `PaperLib.Dynamics.PreservesDimensionOn.comp`,
  `PaperLib.Dynamics.IsLocallyNonconstantOn.comp_preservesDimensionOn`.
- **First integrals & complete integrability**:
  `PaperLib.Dynamics.isFirstIntegralOn_def`, `PaperLib.Dynamics.isFirstIntegralOn_iff`,
  `PaperLib.Dynamics.IsFirstIntegralOn.mono`, `PaperLib.Dynamics.IsFirstIntegralOn.of_le`,
  `PaperLib.Dynamics.IsFirstIntegralOn.analyticOnNhd`,
  `PaperLib.Dynamics.IsFirstIntegralOn.not_const`,
  `PaperLib.Dynamics.isLocallyFirstIntegralAt_def`,
  `PaperLib.Dynamics.isLocallyFirstIntegralAt_iff`,
  `PaperLib.Dynamics.IsLocallyFirstIntegralAt.of_le`,
  `PaperLib.Dynamics.isFunctionallyIndependentOn_def`,
  `PaperLib.Dynamics.isFunctionallyIndependentOn_iff`,
  `PaperLib.Dynamics.IsFunctionallyIndependentOn.mono`,
  `PaperLib.Dynamics.isFunctionallyIndependentOn_fin_one_iff`,
  `PaperLib.Dynamics.isDenselyIndependentOn_def`,
  `PaperLib.Dynamics.isDenselyIndependentOn_iff`, `PaperLib.Dynamics.IsDenselyIndependentOn.mono`,
  `PaperLib.Dynamics.IsFunctionallyIndependentOn.isDenselyIndependentOn`,
  `PaperLib.Dynamics.isLocallyNonconstantOn_of_fderiv_ne_zero_dense`,
  `PaperLib.Dynamics.isCompletelyIntegrableOn_def`,
  `PaperLib.Dynamics.isCompletelyIntegrableOn_iff`,
  `PaperLib.Dynamics.IsCompletelyIntegrableOn.mono`,
  `PaperLib.Dynamics.IsCompletelyIntegrableOn.of_le`,
  `PaperLib.Dynamics.isLocallyCompletelyIntegrableAt_def`,
  `PaperLib.Dynamics.isLocallyCompletelyIntegrableAt_iff`,
  `PaperLib.Dynamics.IsLocallyCompletelyIntegrableAt.of_le`,
  `PaperLib.Dynamics.IsLocallyCompletelyIntegrableAt.exists_isLocallyFirstIntegralAt`.
- **Coordinate (`Fin n → ℝ`) & polynomial integrability**:
  `PaperLib.Dynamics.fderiv_eq_zero_iff_grad_eq_zero`,
  `PaperLib.Dynamics.linearIndependent_fderiv_iff_grad`,
  `PaperLib.Dynamics.isLocallyNonconstantOn_of_grad_ne_zero_dense`,
  `PaperLib.Dynamics.isFirstIntegralOn_pi_iff`,
  `PaperLib.Dynamics.isFunctionallyIndependentOn_pi_iff`,
  `PaperLib.Dynamics.isFunctionallyIndependentOn_pi_fin_one_iff`,
  `PaperLib.Dynamics.isDenselyIndependentOn_pi_iff`,
  `PaperLib.Dynamics.isCompletelyIntegrableOn_pi_iff`,
  `PaperLib.Dynamics.isCompletelyIntegrableOn_pi_grad_iff`,
  `PaperLib.Dynamics.isCompletelyIntegrableOn_fin_two_iff`,
  `PaperLib.Dynamics.contDiff_mvPolynomial_eval`,
  `PaperLib.Dynamics.isPolynomiallyFirstIntegralOn_def`,
  `PaperLib.Dynamics.isPolynomiallyFirstIntegralOn_iff`,
  `PaperLib.Dynamics.isPolynomiallyFirstIntegralOn_iff_grad`,
  `PaperLib.Dynamics.IsPolynomiallyFirstIntegralOn.isFirstIntegralOn`,
  `PaperLib.Dynamics.IsPolynomiallyFirstIntegralOn.mono`,
  `PaperLib.Dynamics.isPolynomiallyCompletelyIntegrableOn_def`,
  `PaperLib.Dynamics.isPolynomiallyCompletelyIntegrableOn_iff`,
  `PaperLib.Dynamics.IsPolynomiallyCompletelyIntegrableOn.isCompletelyIntegrableOn`,
  `PaperLib.Dynamics.IsPolynomiallyCompletelyIntegrableOn.mono`.
- **Separation & non-vacuity witnesses**: `PaperLib.Dynamics.isFullMeasureOpenOn_ne_zero_univ`,
  `PaperLib.Dynamics.not_isFullMeasureOpenOn_empty_univ`,
  `PaperLib.Dynamics.not_isLocallyNonconstantOn_const_univ`,
  `PaperLib.Dynamics.not_isFunctionallyIndependentOn_duplicate`,
  `PaperLib.Dynamics.preservesDimensionOn_fold2D`,
  `PaperLib.Dynamics.not_preservesDimensionOn_proj`,
  `PaperLib.Dynamics.isPolynomiallyFirstIntegralOn_planarRotation`,
  `PaperLib.Dynamics.isFirstIntegralOn_omega_planarRotation`,
  `PaperLib.Dynamics.isPolynomiallyCompletelyIntegrableOn_planarRotation`,
  `PaperLib.Dynamics.isCompletelyIntegrableOn_omega_planarRotation`,
  `PaperLib.Dynamics.isLocallyCompletelyIntegrableAt_planarRotation`,
  `PaperLib.Dynamics.not_isFirstIntegralOn_radial`,
  `PaperLib.Dynamics.not_isLocallyFirstIntegralAt_radial`,
  `PaperLib.Dynamics.not_isLocallyCompletelyIntegrableAt_radial`.

## References

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer, 1989,
  DOI `10.1007/978-1-4757-2063-1`.
- L. Perko, *Differential Equations and Dynamical Systems*, Springer, 2001,
  DOI `10.1007/978-1-4613-0003-8`.
- M. J. Prelle and M. F. Singer, "Elementary first integrals of differential equations",
  *Trans. Amer. Math. Soc.* (1983), DOI `10.1090/s0002-9947-1983-0704611-x`.
- S. L. Ziglin, "Branching of solutions and nonexistence of first integrals in Hamiltonian
  mechanics. I", *Funct. Anal. Appl.* (1982), DOI `10.1007/bf01081586`.
* J. D. García-Saldaña, A. Gasull, S. Rebollo-Perdomo, *A new family of integrable differential
  systems in arbitrary dimension*, arXiv:2501.17946 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open MeasureTheory Set
open scoped ContDiff Topology

/-! ### Full-measure open subsets and local non-constancy -/

section FullMeasureOpen

variable {E : Type*} [TopologicalSpace E] [MeasureSpace E]

/-- An open subset `W ⊆ Ω` of full ambient measure in `Ω`: `W` is open, `W ⊆ Ω`, and
`volume (Ω \ W) = 0`. -/
@[expose]
def IsFullMeasureOpenOn (W Ω : Set E) : Prop :=
  IsOpen W ∧ W ⊆ Ω ∧ volume (Ω \ W) = 0

/-- Definitional equality for `IsFullMeasureOpenOn`. -/
theorem isFullMeasureOpenOn_def (W Ω : Set E) :
    IsFullMeasureOpenOn W Ω = (IsOpen W ∧ W ⊆ Ω ∧ volume (Ω \ W) = 0) :=
  rfl

/-- Unfolding equivalence characterizing `IsFullMeasureOpenOn`. -/
@[grind =]
theorem isFullMeasureOpenOn_iff {W Ω : Set E} :
    IsFullMeasureOpenOn W Ω ↔ IsOpen W ∧ W ⊆ Ω ∧ volume (Ω \ W) = 0 :=
  Iff.rfl

/-- Openness of the full-measure open subset `W`. -/
theorem IsFullMeasureOpenOn.isOpen {W Ω : Set E} (h : IsFullMeasureOpenOn W Ω) : IsOpen W :=
  h.1

/-- Inclusion `W ⊆ Ω` for a full-measure open subset of `Ω`. -/
theorem IsFullMeasureOpenOn.subset {W Ω : Set E} (h : IsFullMeasureOpenOn W Ω) : W ⊆ Ω :=
  h.2.1

/-- The complement `Ω \ W` has zero measure. -/
theorem IsFullMeasureOpenOn.measure_diff_eq_zero {W Ω : Set E} (h : IsFullMeasureOpenOn W Ω) :
    volume (Ω \ W) = 0 :=
  h.2.2

/-- Every open set `Ω` is a full-measure open subset of itself. -/
theorem isFullMeasureOpenOn_self {Ω : Set E} (hΩ : IsOpen Ω) : IsFullMeasureOpenOn Ω Ω :=
  ⟨hΩ, Subset.rfl, by simp⟩

/-- Intersecting a full-measure open subset `W` of `Ω₂` with an open subset `Ω₁ ⊆ Ω₂` yields a
full-measure open subset `W ∩ Ω₁` of `Ω₁`. -/
theorem IsFullMeasureOpenOn.inter_open {W Ω₁ Ω₂ : Set E} (h : IsFullMeasureOpenOn W Ω₂)
    (hΩ₁ : IsOpen Ω₁) (hsub : Ω₁ ⊆ Ω₂) : IsFullMeasureOpenOn (W ∩ Ω₁) Ω₁ := by
  refine ⟨h.isOpen.inter hΩ₁, inter_subset_right, ?_⟩
  have hdiff : Ω₁ \ (W ∩ Ω₁) ⊆ Ω₂ \ W := by
    rintro x ⟨hx1, hnx⟩
    exact ⟨hsub hx1, fun hxW ↦ hnx ⟨hxW, hx1⟩⟩
  exact measure_mono_null hdiff h.measure_diff_eq_zero

end FullMeasureOpen

section LocallyNonconstant

variable {E : Type*} [TopologicalSpace E]

/-- A function `H : E → ℝ` is locally non-constant on `Ω` if it takes at least two distinct values
on every nonempty open subset `U ⊆ Ω`. -/
@[expose]
def IsLocallyNonconstantOn (H : E → ℝ) (Ω : Set E) : Prop :=
  ∀ U ⊆ Ω, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U, H x ≠ H y

/-- Definitional equality for `IsLocallyNonconstantOn`. -/
theorem isLocallyNonconstantOn_def (H : E → ℝ) (Ω : Set E) :
    IsLocallyNonconstantOn H Ω =
      (∀ U ⊆ Ω, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U, H x ≠ H y) :=
  rfl

/-- Unfolding equivalence characterizing `IsLocallyNonconstantOn`. -/
@[grind =]
theorem isLocallyNonconstantOn_iff {H : E → ℝ} {Ω : Set E} :
    IsLocallyNonconstantOn H Ω ↔
      ∀ U ⊆ Ω, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U, H x ≠ H y :=
  Iff.rfl

/-- Local non-constancy restricts to any subset `Ω₁ ⊆ Ω₂`. -/
theorem IsLocallyNonconstantOn.mono {H : E → ℝ} {Ω₁ Ω₂ : Set E}
    (h : IsLocallyNonconstantOn H Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsLocallyNonconstantOn H Ω₁ :=
  fun U hU hUo hUne ↦ h U (hU.trans hsub) hUo hUne

/-- Local non-constancy is invariant under pointwise agreement on `Ω`. -/
theorem IsLocallyNonconstantOn.congr {H₁ H₂ : E → ℝ} {Ω : Set E}
    (h : IsLocallyNonconstantOn H₁ Ω) (heq : ∀ x ∈ Ω, H₁ x = H₂ x) :
    IsLocallyNonconstantOn H₂ Ω := by
  intro U hU hUo hUne
  obtain ⟨x, hx, y, hy, hxy⟩ := h U hU hUo hUne
  exact ⟨x, hx, y, hy, by rwa [← heq x (hU hx), ← heq y (hU hy)]⟩

/-- Constant functions are not locally non-constant on any set with nonempty interior. -/
theorem not_isLocallyNonconstantOn_const {Ω : Set E} (hΩ : (interior Ω).Nonempty) (c : ℝ) :
    ¬ IsLocallyNonconstantOn (fun _ : E ↦ c) Ω := by
  intro h
  obtain ⟨x, _, y, _, hne⟩ := h (interior Ω) interior_subset isOpen_interior hΩ
  exact hne rfl

end LocallyNonconstant

/-! ### Dimension-preserving maps -/

section PreservesDimension

variable {E F' : Type*} [TopologicalSpace E] [TopologicalSpace F']

/-- A map `Φ : E → F'` preserves dimension on `Ω ⊆ E` if the image `Φ '' U` of every nonempty
open subset `U ⊆ Ω` has nonempty interior in `F'`. -/
@[expose]
def PreservesDimensionOn (Φ : E → F') (Ω : Set E) : Prop :=
  ∀ U ⊆ Ω, IsOpen U → U.Nonempty → (interior (Φ '' U)).Nonempty

/-- Definitional equality for `PreservesDimensionOn`. -/
theorem preservesDimensionOn_def (Φ : E → F') (Ω : Set E) :
    PreservesDimensionOn Φ Ω =
      (∀ U ⊆ Ω, IsOpen U → U.Nonempty → (interior (Φ '' U)).Nonempty) :=
  rfl

/-- Unfolding equivalence characterizing `PreservesDimensionOn`. -/
@[grind =]
theorem preservesDimensionOn_iff {Φ : E → F'} {Ω : Set E} :
    PreservesDimensionOn Φ Ω ↔
      ∀ U ⊆ Ω, IsOpen U → U.Nonempty → (interior (Φ '' U)).Nonempty :=
  Iff.rfl

/-- Dimension preservation restricts to any subset `Ω₁ ⊆ Ω₂`. -/
theorem PreservesDimensionOn.mono {Φ : E → F'} {Ω₁ Ω₂ : Set E}
    (h : PreservesDimensionOn Φ Ω₂) (hsub : Ω₁ ⊆ Ω₂) : PreservesDimensionOn Φ Ω₁ :=
  fun U hU hUo hUne ↦ h U (hU.trans hsub) hUo hUne

/-- The identity map preserves dimension on every subset `Ω`. -/
theorem preservesDimensionOn_id (Ω : Set E) : PreservesDimensionOn (id : E → E) Ω := by
  intro U _ hUo hUne
  simpa [hUo.interior_eq] using hUne

/-- Every open map preserves dimension on every subset `Ω`. -/
theorem IsOpenMap.preservesDimensionOn {Φ : E → F'} (hΦ : IsOpenMap Φ) (Ω : Set E) :
    PreservesDimensionOn Φ Ω := by
  intro U _ hUo hUne
  rw [(hΦ U hUo).interior_eq]
  exact hUne.image Φ

/-- Composition of dimension-preserving maps preserves dimension. -/
theorem PreservesDimensionOn.comp {F'' : Type*} [TopologicalSpace F'']
    {Φ : E → F'} {Ψ : F' → F''} {Ω : Set E} {Ω' : Set F'}
    (hΦ : PreservesDimensionOn Φ Ω) (hΨ : PreservesDimensionOn Ψ Ω')
    (hmap : MapsTo Φ Ω Ω') : PreservesDimensionOn (Ψ ∘ Φ) Ω := by
  intro U hU hUo hUne
  have hVne : (interior (Φ '' U)).Nonempty := hΦ U hU hUo hUne
  have hVsub : interior (Φ '' U) ⊆ Ω' :=
    interior_subset.trans ((image_mono hU).trans hmap.image_subset)
  obtain ⟨w, hw⟩ := hΨ (interior (Φ '' U)) hVsub isOpen_interior hVne
  have himg : Ψ '' interior (Φ '' U) ⊆ (Ψ ∘ Φ) '' U := by
    rw [image_comp]
    exact image_mono interior_subset
  exact ⟨w, interior_mono himg hw⟩

/-- Pulling back a locally non-constant function along a dimension-preserving map preserves local
non-constancy. -/
theorem IsLocallyNonconstantOn.comp_preservesDimensionOn {I : F' → ℝ} {Φ : E → F'}
    {Ω : Set E} {Ω' : Set F'} (hI : IsLocallyNonconstantOn I Ω')
    (hΦ : PreservesDimensionOn Φ Ω) (hmap : MapsTo Φ Ω Ω') :
    IsLocallyNonconstantOn (I ∘ Φ) Ω := by
  intro U hU hUo hUne
  have hVne : (interior (Φ '' U)).Nonempty := hΦ U hU hUo hUne
  have hVsub : interior (Φ '' U) ⊆ Ω' :=
    interior_subset.trans ((image_mono hU).trans hmap.image_subset)
  obtain ⟨u, hu, v, hv, huv⟩ := hI (interior (Φ '' U)) hVsub isOpen_interior hVne
  obtain ⟨x, hxU, rfl⟩ := interior_subset hu
  obtain ⟨y, hyU, rfl⟩ := interior_subset hv
  exact ⟨x, hxU, y, hyU, huv⟩

end PreservesDimension

/-! ### First integrals, functional independence, and complete integrability -/

section NormedIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued function `H : E → ℝ` is a `C^k` first integral of `F : E → E` on `Ω` if
`1 ≤ k`, `H` is `C^k` on `Ω`, `H` is locally non-constant on `Ω`, and `DH(x)(F(x)) = 0` for all
`x ∈ Ω`. -/
@[expose]
def IsFirstIntegralOn (k : ℕ∞ω) (F : E → E) (H : E → ℝ) (Ω : Set E) : Prop :=
  1 ≤ k ∧ ContDiffOn ℝ k H Ω ∧ IsLocallyNonconstantOn H Ω ∧ ∀ x ∈ Ω, fderiv ℝ H x (F x) = 0

/-- Definitional equality for `IsFirstIntegralOn`. -/
theorem isFirstIntegralOn_def (k : ℕ∞ω) (F : E → E) (H : E → ℝ) (Ω : Set E) :
    IsFirstIntegralOn k F H Ω =
      (1 ≤ k ∧ ContDiffOn ℝ k H Ω ∧ IsLocallyNonconstantOn H Ω ∧
        ∀ x ∈ Ω, fderiv ℝ H x (F x) = 0) :=
  rfl

/-- Unfolding equivalence characterizing `IsFirstIntegralOn`. -/
@[grind =]
theorem isFirstIntegralOn_iff {k : ℕ∞ω} {F : E → E} {H : E → ℝ} {Ω : Set E} :
    IsFirstIntegralOn k F H Ω ↔
      1 ≤ k ∧ ContDiffOn ℝ k H Ω ∧ IsLocallyNonconstantOn H Ω ∧
        ∀ x ∈ Ω, fderiv ℝ H x (F x) = 0 :=
  Iff.rfl

/-- Regularity lower bound `1 ≤ k` of a `C^k` first integral. -/
theorem IsFirstIntegralOn.one_le {k : ℕ∞ω} {F : E → E} {H : E → ℝ} {Ω : Set E}
    (h : IsFirstIntegralOn k F H Ω) : 1 ≤ k :=
  h.1

/-- Smoothness `ContDiffOn ℝ k H Ω` of a `C^k` first integral. -/
theorem IsFirstIntegralOn.contDiffOn {k : ℕ∞ω} {F : E → E} {H : E → ℝ} {Ω : Set E}
    (h : IsFirstIntegralOn k F H Ω) : ContDiffOn ℝ k H Ω :=
  h.2.1

/-- Local non-constancy of a `C^k` first integral. -/
theorem IsFirstIntegralOn.isLocallyNonconstantOn {k : ℕ∞ω} {F : E → E} {H : E → ℝ} {Ω : Set E}
    (h : IsFirstIntegralOn k F H Ω) : IsLocallyNonconstantOn H Ω :=
  h.2.2.1

/-- Vanishing directional derivative `DH(x)(F(x)) = 0` on `Ω`. -/
theorem IsFirstIntegralOn.fderiv_eq_zero {k : ℕ∞ω} {F : E → E} {H : E → ℝ} {Ω : Set E}
    (h : IsFirstIntegralOn k F H Ω) {x : E} (hx : x ∈ Ω) : fderiv ℝ H x (F x) = 0 :=
  h.2.2.2 x hx

/-- Every `C^k` first integral is differentiable on `Ω`. -/
theorem IsFirstIntegralOn.differentiableOn {k : ℕ∞ω} {F : E → E} {H : E → ℝ} {Ω : Set E}
    (h : IsFirstIntegralOn k F H Ω) : DifferentiableOn ℝ H Ω :=
  h.contDiffOn.differentiableOn (ne_of_gt (lt_of_lt_of_le (by norm_num) h.one_le))

/-- Restriction of a `C^k` first integral to any subset `Ω₁ ⊆ Ω₂`. -/
theorem IsFirstIntegralOn.mono {k : ℕ∞ω} {F : E → E} {H : E → ℝ} {Ω₁ Ω₂ : Set E}
    (h : IsFirstIntegralOn k F H Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsFirstIntegralOn k F H Ω₁ :=
  ⟨h.one_le, h.contDiffOn.mono hsub, h.isLocallyNonconstantOn.mono hsub,
    fun _ hx ↦ h.fderiv_eq_zero (hsub hx)⟩

/-- Regularity downgrading: any `C^{k₂}` first integral is a `C^{k₁}` first integral whenever
`1 ≤ k₁ ≤ k₂`. -/
theorem IsFirstIntegralOn.of_le {k₁ k₂ : ℕ∞ω} {F : E → E} {H : E → ℝ} {Ω : Set E}
    (h : IsFirstIntegralOn k₂ F H Ω) (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    IsFirstIntegralOn k₁ F H Ω :=
  ⟨hk₁, h.contDiffOn.of_le hk, h.isLocallyNonconstantOn, fun _ hx ↦ h.fderiv_eq_zero hx⟩

/-- Every `C^ω` (`k = ⊤`) first integral on an open set `Ω` is real-analytic on neighborhoods of
`Ω`. -/
theorem IsFirstIntegralOn.analyticOnNhd {F : E → E} {H : E → ℝ} {Ω : Set E}
    (h : IsFirstIntegralOn ⊤ F H Ω) (hΩ : IsOpen Ω) : AnalyticOnNhd ℝ H Ω :=
  fun _ hx ↦ (h.contDiffOn.contDiffAt (hΩ.mem_nhds hx)).analyticAt

/-- Every `C^k` first integral on a nonempty open set `Ω` is globally non-constant on `Ω`. -/
theorem IsFirstIntegralOn.not_const {k : ℕ∞ω} {F : E → E} {H : E → ℝ} {Ω : Set E}
    (h : IsFirstIntegralOn k F H Ω) (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty) :
    ¬ ∃ c : ℝ, ∀ x ∈ Ω, H x = c := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := h.isLocallyNonconstantOn Ω Subset.rfl hΩ hΩne
  exact hxy ((hc x hx).trans (hc y hy).symm)

/-- A function `H : E → ℝ` is a local `C^k` first integral of `F : E → E` at `p` if there exists
an open neighborhood `Ω` of `p` on which `H` is a `C^k` first integral of `F`. -/
@[expose]
def IsLocallyFirstIntegralAt (k : ℕ∞ω) (F : E → E) (H : E → ℝ) (p : E) : Prop :=
  ∃ Ω : Set E, IsOpen Ω ∧ p ∈ Ω ∧ IsFirstIntegralOn k F H Ω

/-- Definitional equality for `IsLocallyFirstIntegralAt`. -/
theorem isLocallyFirstIntegralAt_def (k : ℕ∞ω) (F : E → E) (H : E → ℝ) (p : E) :
    IsLocallyFirstIntegralAt k F H p =
      (∃ Ω : Set E, IsOpen Ω ∧ p ∈ Ω ∧ IsFirstIntegralOn k F H Ω) :=
  rfl

/-- Unfolding equivalence characterizing `IsLocallyFirstIntegralAt`. -/
@[grind =]
theorem isLocallyFirstIntegralAt_iff {k : ℕ∞ω} {F : E → E} {H : E → ℝ} {p : E} :
    IsLocallyFirstIntegralAt k F H p ↔
      ∃ Ω : Set E, IsOpen Ω ∧ p ∈ Ω ∧ IsFirstIntegralOn k F H Ω :=
  Iff.rfl

/-- Regularity downgrading for local first integrals: `1 ≤ k₁ ≤ k₂`. -/
theorem IsLocallyFirstIntegralAt.of_le {k₁ k₂ : ℕ∞ω} {F : E → E} {H : E → ℝ} {p : E}
    (h : IsLocallyFirstIntegralAt k₂ F H p) (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    IsLocallyFirstIntegralAt k₁ F H p := by
  obtain ⟨Ω, hΩ, hp, hfi⟩ := h
  exact ⟨Ω, hΩ, hp, hfi.of_le hk₁ hk⟩

/-- Any `C^k` first integral on an open set `Ω` is a local `C^k` first integral at every
`p ∈ Ω`. -/
theorem IsFirstIntegralOn.isLocallyFirstIntegralAt {k : ℕ∞ω} {F : E → E} {H : E → ℝ}
    {Ω : Set E} (h : IsFirstIntegralOn k F H Ω) (hΩ : IsOpen Ω) {p : E} (hp : p ∈ Ω) :
    IsLocallyFirstIntegralAt k F H p :=
  ⟨Ω, hΩ, hp, h⟩

/-- If the Fréchet derivative `fderiv ℝ H` does not vanish on a subset `W` dense in `Ω`
(`Ω ⊆ closure W`), then `H` is locally non-constant on `Ω`. -/
theorem isLocallyNonconstantOn_of_fderiv_ne_zero_dense {H : E → ℝ} {Ω W : Set E}
    (hW : Ω ⊆ closure W) (hderiv : ∀ x ∈ W, fderiv ℝ H x ≠ 0) :
    IsLocallyNonconstantOn H Ω := by
  intro U hU hUo ⟨z, hzU⟩
  obtain ⟨x₀, hx₀U, hx₀W⟩ := mem_closure_iff.mp (hW (hU hzU)) U hUo hzU
  by_contra hcon
  push Not at hcon
  have hev : H =ᶠ[𝓝 x₀] fun _ ↦ H x₀ :=
    Filter.eventuallyEq_of_mem (hUo.mem_nhds hx₀U) fun y hyU ↦ hcon y hyU x₀ hx₀U
  have hzero : fderiv ℝ H x₀ = 0 := by
    rw [hev.fderiv_eq, fderiv_const_apply]
  exact hderiv x₀ hx₀W hzero

/-- A finite family `H : Fin m → E → ℝ` is densely independent on `Ω` if there exists an open
subset `W ⊆ Ω` dense in `Ω` (`Ω ⊆ closure W`) on which `fderiv ℝ (H j) x` are pointwise linearly
independent over `ℝ`. -/
@[expose]
def IsDenselyIndependentOn {m : ℕ} (H : Fin m → E → ℝ) (Ω : Set E) : Prop :=
  ∃ W : Set E, IsOpen W ∧ W ⊆ Ω ∧ Ω ⊆ closure W ∧
    ∀ x ∈ W, LinearIndependent ℝ (fun j : Fin m ↦ fderiv ℝ (H j) x)

/-- Definitional equality for `IsDenselyIndependentOn`. -/
theorem isDenselyIndependentOn_def {m : ℕ} (H : Fin m → E → ℝ) (Ω : Set E) :
    IsDenselyIndependentOn H Ω =
      (∃ W : Set E, IsOpen W ∧ W ⊆ Ω ∧ Ω ⊆ closure W ∧
        ∀ x ∈ W, LinearIndependent ℝ (fun j : Fin m ↦ fderiv ℝ (H j) x)) :=
  rfl

/-- Unfolding equivalence characterizing `IsDenselyIndependentOn`. -/
@[grind =]
theorem isDenselyIndependentOn_iff {m : ℕ} {H : Fin m → E → ℝ} {Ω : Set E} :
    IsDenselyIndependentOn H Ω ↔
      ∃ W : Set E, IsOpen W ∧ W ⊆ Ω ∧ Ω ⊆ closure W ∧
        ∀ x ∈ W, LinearIndependent ℝ (fun j : Fin m ↦ fderiv ℝ (H j) x) :=
  Iff.rfl

/-- Dense independence restricts to any open subset `Ω₁ ⊆ Ω₂`. -/
theorem IsDenselyIndependentOn.mono {m : ℕ} {H : Fin m → E → ℝ} {Ω₁ Ω₂ : Set E}
    (h : IsDenselyIndependentOn H Ω₂) (hΩ₁ : IsOpen Ω₁) (hsub : Ω₁ ⊆ Ω₂) :
    IsDenselyIndependentOn H Ω₁ := by
  obtain ⟨W, hWo, _, hWdense, hli⟩ := h
  refine ⟨W ∩ Ω₁, hWo.inter hΩ₁, inter_subset_right, fun x hx₁ ↦ ?_, fun x hx ↦ hli x hx.1⟩
  refine mem_closure_iff.mpr fun U hUo hxU ↦ ?_
  obtain ⟨y, hyUΩ, hyW⟩ := mem_closure_iff.mp (hWdense (hsub hx₁)) (U ∩ Ω₁) (hUo.inter hΩ₁)
    ⟨hxU, hx₁⟩
  exact ⟨y, hyUΩ.1, hyW, hyUΩ.2⟩

/-- Every component `H j` of a densely independent family on `Ω` is locally non-constant on
`Ω`. -/
theorem IsDenselyIndependentOn.isLocallyNonconstantOn {m : ℕ} {H : Fin m → E → ℝ} {Ω : Set E}
    (h : IsDenselyIndependentOn H Ω) (j : Fin m) : IsLocallyNonconstantOn (H j) Ω := by
  obtain ⟨W, _, _, hWdense, hli⟩ := h
  exact isLocallyNonconstantOn_of_fderiv_ne_zero_dense hWdense
    fun x hx ↦ (hli x hx).ne_zero j

end NormedIntegrability

section MeasureNormedIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- A finite family `H : Fin m → E → ℝ` is functionally independent on `Ω` if there exists a
full-measure open subset `W ⊆ Ω` on which the Fréchet derivatives `fderiv ℝ (H j) x` are
pointwise linearly independent over `ℝ`. -/
@[expose]
def IsFunctionallyIndependentOn {m : ℕ} (H : Fin m → E → ℝ) (Ω : Set E) : Prop :=
  ∃ W : Set E, IsFullMeasureOpenOn W Ω ∧
    ∀ x ∈ W, LinearIndependent ℝ (fun j : Fin m ↦ fderiv ℝ (H j) x)

/-- Definitional equality for `IsFunctionallyIndependentOn`. -/
theorem isFunctionallyIndependentOn_def {m : ℕ} (H : Fin m → E → ℝ) (Ω : Set E) :
    IsFunctionallyIndependentOn H Ω =
      (∃ W : Set E, IsFullMeasureOpenOn W Ω ∧
        ∀ x ∈ W, LinearIndependent ℝ (fun j : Fin m ↦ fderiv ℝ (H j) x)) :=
  rfl

/-- Unfolding equivalence characterizing `IsFunctionallyIndependentOn`. -/
@[grind =]
theorem isFunctionallyIndependentOn_iff {m : ℕ} {H : Fin m → E → ℝ} {Ω : Set E} :
    IsFunctionallyIndependentOn H Ω ↔
      ∃ W : Set E, IsFullMeasureOpenOn W Ω ∧
        ∀ x ∈ W, LinearIndependent ℝ (fun j : Fin m ↦ fderiv ℝ (H j) x) :=
  Iff.rfl

/-- Functional independence restricts to any open subset `Ω₁ ⊆ Ω₂`. -/
theorem IsFunctionallyIndependentOn.mono {m : ℕ} {H : Fin m → E → ℝ} {Ω₁ Ω₂ : Set E}
    (h : IsFunctionallyIndependentOn H Ω₂) (hΩ₁ : IsOpen Ω₁) (hsub : Ω₁ ⊆ Ω₂) :
    IsFunctionallyIndependentOn H Ω₁ := by
  obtain ⟨W, hW, hli⟩ := h
  exact ⟨W ∩ Ω₁, hW.inter_open hΩ₁ hsub, fun x hx ↦ hli x hx.1⟩

/-- For a single function `H : Fin 1 → E → ℝ`, functional independence on `Ω` holds iff
`fderiv ℝ (H 0) x ≠ 0` on a full-measure open subset `W ⊆ Ω`. -/
theorem isFunctionallyIndependentOn_fin_one_iff {H : Fin 1 → E → ℝ} {Ω : Set E} :
    IsFunctionallyIndependentOn H Ω ↔
      ∃ W : Set E, IsFullMeasureOpenOn W Ω ∧ ∀ x ∈ W, fderiv ℝ (H 0) x ≠ 0 := by
  simp only [isFunctionallyIndependentOn_iff, linearIndependent_unique_iff]
  rfl

/-- On an open domain `Ω` in a space whose ambient measure is positive on nonempty open sets,
functional independence implies dense independence. -/
theorem IsFunctionallyIndependentOn.isDenselyIndependentOn
    [Measure.IsOpenPosMeasure (volume : Measure E)] {m : ℕ} {H : Fin m → E → ℝ} {Ω : Set E}
    (hH : IsFunctionallyIndependentOn H Ω) (hΩ : IsOpen Ω) :
    IsDenselyIndependentOn H Ω := by
  obtain ⟨W, hW, hli⟩ := hH
  refine ⟨W, hW.isOpen, hW.subset, fun x hxΩ ↦ ?_, hli⟩
  refine mem_closure_iff.mpr fun U hUo hxU ↦ ?_
  by_contra hdisj
  have hsub : U ∩ Ω ⊆ Ω \ W := by
    rintro y ⟨hyU, hyΩ⟩
    refine ⟨hyΩ, fun hyW ↦ hdisj ⟨y, hyU, hyW⟩⟩
  have hnull : volume (U ∩ Ω) = 0 := measure_mono_null hsub hW.measure_diff_eq_zero
  have hpos : 0 < volume (U ∩ Ω) := (hUo.inter hΩ).measure_pos volume ⟨x, hxU, hxΩ⟩
  exact hpos.ne' hnull

/-- On an open domain `Ω` with an open-positive measure, every component `H j` of a functionally
independent family is locally non-constant on `Ω`. -/
theorem IsFunctionallyIndependentOn.isLocallyNonconstantOn
    [Measure.IsOpenPosMeasure (volume : Measure E)] {m : ℕ} {H : Fin m → E → ℝ} {Ω : Set E}
    (hH : IsFunctionallyIndependentOn H Ω) (hΩ : IsOpen Ω) (j : Fin m) :
    IsLocallyNonconstantOn (H j) Ω :=
  (hH.isDenselyIndependentOn hΩ).isLocallyNonconstantOn j

/-- An autonomous vector field `F : E → E` is `C^k` completely integrable on `Ω` if it admits
`Module.finrank ℝ E - 1` functionally independent `C^k` first integrals on `Ω`. -/
@[expose]
def IsCompletelyIntegrableOn (k : ℕ∞ω) (F : E → E) (Ω : Set E) : Prop :=
  ∃ H : Fin (Module.finrank ℝ E - 1) → E → ℝ,
    (∀ j, IsFirstIntegralOn k F (H j) Ω) ∧ IsFunctionallyIndependentOn H Ω

/-- Definitional equality for `IsCompletelyIntegrableOn`. -/
theorem isCompletelyIntegrableOn_def (k : ℕ∞ω) (F : E → E) (Ω : Set E) :
    IsCompletelyIntegrableOn k F Ω =
      (∃ H : Fin (Module.finrank ℝ E - 1) → E → ℝ,
        (∀ j, IsFirstIntegralOn k F (H j) Ω) ∧ IsFunctionallyIndependentOn H Ω) :=
  rfl

/-- Unfolding equivalence characterizing `IsCompletelyIntegrableOn`. -/
@[grind =]
theorem isCompletelyIntegrableOn_iff {k : ℕ∞ω} {F : E → E} {Ω : Set E} :
    IsCompletelyIntegrableOn k F Ω ↔
      ∃ H : Fin (Module.finrank ℝ E - 1) → E → ℝ,
        (∀ j, IsFirstIntegralOn k F (H j) Ω) ∧ IsFunctionallyIndependentOn H Ω :=
  Iff.rfl

/-- Complete integrability restricts to any open subset `Ω₁ ⊆ Ω₂`. -/
theorem IsCompletelyIntegrableOn.mono {k : ℕ∞ω} {F : E → E} {Ω₁ Ω₂ : Set E}
    (h : IsCompletelyIntegrableOn k F Ω₂) (hΩ₁ : IsOpen Ω₁) (hsub : Ω₁ ⊆ Ω₂) :
    IsCompletelyIntegrableOn k F Ω₁ := by
  obtain ⟨H, hfi, hind⟩ := h
  exact ⟨H, fun j ↦ (hfi j).mono hsub, hind.mono hΩ₁ hsub⟩

/-- Regularity downgrading: any `C^{k₂}` completely integrable system is `C^{k₁}` completely
integrable whenever `1 ≤ k₁ ≤ k₂`. -/
theorem IsCompletelyIntegrableOn.of_le {k₁ k₂ : ℕ∞ω} {F : E → E} {Ω : Set E}
    (h : IsCompletelyIntegrableOn k₂ F Ω) (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    IsCompletelyIntegrableOn k₁ F Ω := by
  obtain ⟨H, hfi, hind⟩ := h
  exact ⟨H, fun j ↦ (hfi j).of_le hk₁ hk, hind⟩

/-- An autonomous vector field `F : E → E` is locally `C^k` completely integrable at `p` if there
exists an open neighborhood `Ω` of `p` on which `F` is `C^k` completely integrable. -/
@[expose]
def IsLocallyCompletelyIntegrableAt (k : ℕ∞ω) (F : E → E) (p : E) : Prop :=
  ∃ Ω : Set E, IsOpen Ω ∧ p ∈ Ω ∧ IsCompletelyIntegrableOn k F Ω

/-- Definitional equality for `IsLocallyCompletelyIntegrableAt`. -/
theorem isLocallyCompletelyIntegrableAt_def (k : ℕ∞ω) (F : E → E) (p : E) :
    IsLocallyCompletelyIntegrableAt k F p =
      (∃ Ω : Set E, IsOpen Ω ∧ p ∈ Ω ∧ IsCompletelyIntegrableOn k F Ω) :=
  rfl

/-- Unfolding equivalence characterizing `IsLocallyCompletelyIntegrableAt`. -/
@[grind =]
theorem isLocallyCompletelyIntegrableAt_iff {k : ℕ∞ω} {F : E → E} {p : E} :
    IsLocallyCompletelyIntegrableAt k F p ↔
      ∃ Ω : Set E, IsOpen Ω ∧ p ∈ Ω ∧ IsCompletelyIntegrableOn k F Ω :=
  Iff.rfl

/-- Regularity downgrading for local complete integrability: `1 ≤ k₁ ≤ k₂`. -/
theorem IsLocallyCompletelyIntegrableAt.of_le {k₁ k₂ : ℕ∞ω} {F : E → E} {p : E}
    (h : IsLocallyCompletelyIntegrableAt k₂ F p) (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    IsLocallyCompletelyIntegrableAt k₁ F p := by
  obtain ⟨Ω, hΩ, hp, hci⟩ := h
  exact ⟨Ω, hΩ, hp, hci.of_le hk₁ hk⟩

/-- Any `C^k` completely integrable system on an open set `Ω` is locally `C^k` completely
integrable at every `p ∈ Ω`. -/
theorem IsCompletelyIntegrableOn.isLocallyCompletelyIntegrableAt {k : ℕ∞ω} {F : E → E}
    {Ω : Set E} (h : IsCompletelyIntegrableOn k F Ω) (hΩ : IsOpen Ω) {p : E} (hp : p ∈ Ω) :
    IsLocallyCompletelyIntegrableAt k F p :=
  ⟨Ω, hΩ, hp, h⟩

/-- In dimension at least `2`, local `C^k` complete integrability at `p` yields at least one local
`C^k` first integral at `p`. -/
theorem IsLocallyCompletelyIntegrableAt.exists_isLocallyFirstIntegralAt {k : ℕ∞ω} {F : E → E}
    {p : E} (h : IsLocallyCompletelyIntegrableAt k F p) (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ H : E → ℝ, IsLocallyFirstIntegralAt k F H p := by
  obtain ⟨Ω, hΩ, hp, H, hfi, _⟩ := h
  have hpos : 0 < Module.finrank ℝ E - 1 := Nat.sub_pos_of_lt hdim
  let j0 : Fin (Module.finrank ℝ E - 1) := ⟨0, hpos⟩
  exact ⟨H j0, Ω, hΩ, hp, hfi j0⟩

end MeasureNormedIntegrability

/-! ### Coordinate (`Fin n → ℝ`) characterizations and polynomial integrability -/

section CoordinateIntegrability

private def fderivCoordLinear {n : ℕ} : ((Fin n → ℝ) →L[ℝ] ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun L i := L (Pi.single i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma fderivCoordLinear_injective {n : ℕ} :
    Function.Injective (fderivCoordLinear (n := n)) := by
  intro L₁ L₂ h
  ext v
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (v i * ·) ?_
  exact congrFun h i

/-- On `Fin n → ℝ`, the Fréchet derivative `fderiv ℝ H x` vanishes iff `grad H x = 0`. -/
theorem fderiv_eq_zero_iff_grad_eq_zero {n : ℕ} (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    fderiv ℝ H x = 0 ↔ grad H x = 0 := by
  constructor
  · intro h
    ext i
    simp [h]
  · intro h
    ext v
    rw [fderiv_apply_eq_dotProduct_grad, h, zero_dotProduct]
    simp

/-- Linear independence of Fréchet derivatives `fderiv ℝ (H j) x` on `Fin n → ℝ` is equivalent
to linear independence of the coordinate gradients `grad (H j) x`. -/
theorem linearIndependent_fderiv_iff_grad {n m : ℕ} (H : Fin m → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    LinearIndependent ℝ (fun j : Fin m ↦ fderiv ℝ (H j) x) ↔
      LinearIndependent ℝ (fun j : Fin m ↦ grad (H j) x) := by
  have hker : LinearMap.ker (fderivCoordLinear (n := n)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr fderivCoordLinear_injective
  have hcomp :
      (fun j : Fin m ↦ grad (H j) x) =
        fderivCoordLinear (n := n) ∘ (fun j : Fin m ↦ fderiv ℝ (H j) x) := by
    ext j i
    simp [fderivCoordLinear]
  rw [hcomp, (fderivCoordLinear (n := n)).linearIndependent_iff hker]

/-- On `Fin n → ℝ`, if `grad H` is nonzero on a subset `W` dense in `Ω`, then `H` is locally
non-constant on `Ω`. -/
theorem isLocallyNonconstantOn_of_grad_ne_zero_dense {n : ℕ} {H : (Fin n → ℝ) → ℝ}
    {Ω W : Set (Fin n → ℝ)} (hW : Ω ⊆ closure W) (hgrad : ∀ x ∈ W, grad H x ≠ 0) :
    IsLocallyNonconstantOn H Ω :=
  isLocallyNonconstantOn_of_fderiv_ne_zero_dense hW
    fun x hx ↦ mt (fderiv_eq_zero_iff_grad_eq_zero H x).mp (hgrad x hx)

/-- Coordinate characterization of `IsFirstIntegralOn` on `Fin n → ℝ` in terms of
`dotProduct (grad H x) (F x) = 0`. -/
theorem isFirstIntegralOn_pi_iff {n : ℕ} {k : ℕ∞ω} {F : (Fin n → ℝ) → Fin n → ℝ}
    {H : (Fin n → ℝ) → ℝ} {Ω : Set (Fin n → ℝ)} :
    IsFirstIntegralOn k F H Ω ↔
      1 ≤ k ∧ ContDiffOn ℝ k H Ω ∧ IsLocallyNonconstantOn H Ω ∧
        ∀ x ∈ Ω, dotProduct (grad H x) (F x) = 0 := by
  simp only [isFirstIntegralOn_iff, fderiv_apply_eq_dotProduct_grad]

/-- Coordinate characterization of `IsFunctionallyIndependentOn` on `Fin n → ℝ` in terms of
linear independence of the coordinate gradients `grad (H j) x`. -/
theorem isFunctionallyIndependentOn_pi_iff {n m : ℕ} {H : Fin m → (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} :
    IsFunctionallyIndependentOn H Ω ↔
      ∃ W : Set (Fin n → ℝ), IsFullMeasureOpenOn W Ω ∧
        ∀ x ∈ W, LinearIndependent ℝ (fun j : Fin m ↦ grad (H j) x) := by
  simp only [isFunctionallyIndependentOn_iff, linearIndependent_fderiv_iff_grad]

/-- Coordinate characterization of functional independence for a single scalar function on
`Fin n → ℝ`: `grad (H 0) x ≠ 0` on a full-measure open subset `W ⊆ Ω`. -/
theorem isFunctionallyIndependentOn_pi_fin_one_iff {n : ℕ} {H : Fin 1 → (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} :
    IsFunctionallyIndependentOn H Ω ↔
      ∃ W : Set (Fin n → ℝ), IsFullMeasureOpenOn W Ω ∧ ∀ x ∈ W, grad (H 0) x ≠ 0 := by
  rw [isFunctionallyIndependentOn_fin_one_iff]
  simp only [ne_eq, fderiv_eq_zero_iff_grad_eq_zero]

/-- Coordinate characterization of `IsDenselyIndependentOn` on `Fin n → ℝ` in terms of
linear independence of the coordinate gradients `grad (H j) x`. -/
theorem isDenselyIndependentOn_pi_iff {n m : ℕ} {H : Fin m → (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} :
    IsDenselyIndependentOn H Ω ↔
      ∃ W : Set (Fin n → ℝ), IsOpen W ∧ W ⊆ Ω ∧ Ω ⊆ closure W ∧
        ∀ x ∈ W, LinearIndependent ℝ (fun j : Fin m ↦ grad (H j) x) := by
  simp only [isDenselyIndependentOn_iff, linearIndependent_fderiv_iff_grad]

private lemma isCompletelyIntegrableOn_congr_dim {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] {k : ℕ∞ω} {F : E → E} {Ω : Set E} {m : ℕ}
    (hm : Module.finrank ℝ E - 1 = m) :
    IsCompletelyIntegrableOn k F Ω ↔
      ∃ H : Fin m → E → ℝ,
        (∀ j, IsFirstIntegralOn k F (H j) Ω) ∧ IsFunctionallyIndependentOn H Ω := by
  subst hm
  rfl

/-- Characterization of `IsCompletelyIntegrableOn` on `Fin n → ℝ` indexed by `Fin (n - 1)`. -/
theorem isCompletelyIntegrableOn_pi_iff {n : ℕ} {k : ℕ∞ω} {F : (Fin n → ℝ) → Fin n → ℝ}
    {Ω : Set (Fin n → ℝ)} :
    IsCompletelyIntegrableOn k F Ω ↔
      ∃ H : Fin (n - 1) → (Fin n → ℝ) → ℝ,
        (∀ j, IsFirstIntegralOn k F (H j) Ω) ∧ IsFunctionallyIndependentOn H Ω :=
  isCompletelyIntegrableOn_congr_dim (by rw [Module.finrank_fin_fun])

/-- Full coordinate characterization of `IsCompletelyIntegrableOn` on `Fin n → ℝ` in terms of
`dotProduct (grad (H j) x) (F x) = 0` and linear independence of `grad (H j) x`. -/
theorem isCompletelyIntegrableOn_pi_grad_iff {n : ℕ} {k : ℕ∞ω} {F : (Fin n → ℝ) → Fin n → ℝ}
    {Ω : Set (Fin n → ℝ)} :
    IsCompletelyIntegrableOn k F Ω ↔
      ∃ H : Fin (n - 1) → (Fin n → ℝ) → ℝ,
        (∀ j, 1 ≤ k ∧ ContDiffOn ℝ k (H j) Ω ∧ IsLocallyNonconstantOn (H j) Ω ∧
          ∀ x ∈ Ω, dotProduct (grad (H j) x) (F x) = 0) ∧
        ∃ W : Set (Fin n → ℝ), IsFullMeasureOpenOn W Ω ∧
          ∀ x ∈ W, LinearIndependent ℝ (fun j : Fin (n - 1) ↦ grad (H j) x) := by
  simp only [isCompletelyIntegrableOn_pi_iff, isFirstIntegralOn_pi_iff,
    isFunctionallyIndependentOn_pi_iff]

/-- Planar (`n = 2`) characterization of `IsCompletelyIntegrableOn` in terms of a single `C^k`
first integral whose gradient is nonzero on a full-measure open subset of `Ω`. -/
theorem isCompletelyIntegrableOn_fin_two_iff {k : ℕ∞ω} {F : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (Fin 2 → ℝ)} :
    IsCompletelyIntegrableOn k F Ω ↔
      ∃ H : (Fin 2 → ℝ) → ℝ, IsFirstIntegralOn k F H Ω ∧
        ∃ W : Set (Fin 2 → ℝ), IsFullMeasureOpenOn W Ω ∧ ∀ x ∈ W, grad H x ≠ 0 := by
  rw [isCompletelyIntegrableOn_pi_iff]
  constructor
  · rintro ⟨H, hfi, hind⟩
    rw [isFunctionallyIndependentOn_pi_fin_one_iff] at hind
    exact ⟨H 0, hfi 0, hind⟩
  · rintro ⟨H, hfi, hgrad⟩
    refine ⟨fun _ ↦ H, fun _ ↦ hfi, ?_⟩
    rwa [isFunctionallyIndependentOn_pi_fin_one_iff]

/-- Real multivariate polynomial evaluation `x ↦ MvPolynomial.eval x P` is real-analytic (`C^ω`,
i.e. `ContDiff ℝ ⊤`). -/
theorem contDiff_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ MvPolynomial.eval x P) :=
  (AnalyticOnNhd.eval_mvPolynomial P).contDiff

/-- A multivariate polynomial `P : MvPolynomial (Fin n) ℝ` is a polynomial first integral of
`F : (Fin n → ℝ) → Fin n → ℝ` on `Ω` if its evaluation `x ↦ MvPolynomial.eval x P` is a `C^ω`
first integral of `F` on `Ω`. -/
@[expose]
def IsPolynomiallyFirstIntegralOn {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) (Ω : Set (Fin n → ℝ)) : Prop :=
  IsFirstIntegralOn ⊤ F (fun x ↦ MvPolynomial.eval x P) Ω

/-- Definitional equality for `IsPolynomiallyFirstIntegralOn`. -/
theorem isPolynomiallyFirstIntegralOn_def {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) (Ω : Set (Fin n → ℝ)) :
    IsPolynomiallyFirstIntegralOn F P Ω =
      IsFirstIntegralOn ⊤ F (fun x ↦ MvPolynomial.eval x P) Ω :=
  rfl

/-- Unfolding equivalence characterizing `IsPolynomiallyFirstIntegralOn`. -/
@[simp, grind =]
theorem isPolynomiallyFirstIntegralOn_iff {n : ℕ} {F : (Fin n → ℝ) → Fin n → ℝ}
    {P : MvPolynomial (Fin n) ℝ} {Ω : Set (Fin n → ℝ)} :
    IsPolynomiallyFirstIntegralOn F P Ω ↔
      IsFirstIntegralOn ⊤ F (fun x ↦ MvPolynomial.eval x P) Ω :=
  Iff.rfl

/-- Coordinate criterion for `IsPolynomiallyFirstIntegralOn`: local non-constancy and
orthogonality of `grad (fun y ↦ MvPolynomial.eval y P) x` to `F x` on `Ω`. -/
theorem isPolynomiallyFirstIntegralOn_iff_grad {n : ℕ} {F : (Fin n → ℝ) → Fin n → ℝ}
    {P : MvPolynomial (Fin n) ℝ} {Ω : Set (Fin n → ℝ)} :
    IsPolynomiallyFirstIntegralOn F P Ω ↔
      IsLocallyNonconstantOn (fun x ↦ MvPolynomial.eval x P) Ω ∧
        ∀ x ∈ Ω, dotProduct (grad (fun y ↦ MvPolynomial.eval y P) x) (F x) = 0 := by
  rw [isPolynomiallyFirstIntegralOn_iff, isFirstIntegralOn_pi_iff]
  simp [le_top, (contDiff_mvPolynomial_eval P).contDiffOn]

/-- Every polynomial first integral is a `C^k` first integral for any `k ≥ 1` (including `∞` and
`ω = ⊤`). -/
theorem IsPolynomiallyFirstIntegralOn.isFirstIntegralOn {n : ℕ} {k : ℕ∞ω}
    {F : (Fin n → ℝ) → Fin n → ℝ} {P : MvPolynomial (Fin n) ℝ} {Ω : Set (Fin n → ℝ)}
    (h : IsPolynomiallyFirstIntegralOn F P Ω) (hk : 1 ≤ k) :
    IsFirstIntegralOn k F (fun x ↦ MvPolynomial.eval x P) Ω :=
  h.of_le hk le_top

/-- Restriction of a polynomial first integral to any subset `Ω₁ ⊆ Ω₂`. -/
theorem IsPolynomiallyFirstIntegralOn.mono {n : ℕ} {F : (Fin n → ℝ) → Fin n → ℝ}
    {P : MvPolynomial (Fin n) ℝ} {Ω₁ Ω₂ : Set (Fin n → ℝ)}
    (h : IsPolynomiallyFirstIntegralOn F P Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsPolynomiallyFirstIntegralOn F P Ω₁ :=
  IsFirstIntegralOn.mono h hsub

/-- An autonomous vector field `F : (Fin n → ℝ) → Fin n → ℝ` is polynomially completely
integrable on `Ω` if it admits `n - 1` functionally independent polynomial first integrals on
`Ω`. -/
@[expose]
def IsPolynomiallyCompletelyIntegrableOn {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ)
    (Ω : Set (Fin n → ℝ)) : Prop :=
  ∃ P : Fin (n - 1) → MvPolynomial (Fin n) ℝ,
    (∀ j, IsPolynomiallyFirstIntegralOn F (P j) Ω) ∧
      IsFunctionallyIndependentOn (fun j x ↦ MvPolynomial.eval x (P j)) Ω

/-- Definitional equality for `IsPolynomiallyCompletelyIntegrableOn`. -/
theorem isPolynomiallyCompletelyIntegrableOn_def {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ)
    (Ω : Set (Fin n → ℝ)) :
    IsPolynomiallyCompletelyIntegrableOn F Ω =
      (∃ P : Fin (n - 1) → MvPolynomial (Fin n) ℝ,
        (∀ j, IsPolynomiallyFirstIntegralOn F (P j) Ω) ∧
          IsFunctionallyIndependentOn (fun j x ↦ MvPolynomial.eval x (P j)) Ω) :=
  rfl

/-- Unfolding equivalence characterizing `IsPolynomiallyCompletelyIntegrableOn`. -/
@[grind =]
theorem isPolynomiallyCompletelyIntegrableOn_iff {n : ℕ} {F : (Fin n → ℝ) → Fin n → ℝ}
    {Ω : Set (Fin n → ℝ)} :
    IsPolynomiallyCompletelyIntegrableOn F Ω ↔
      ∃ P : Fin (n - 1) → MvPolynomial (Fin n) ℝ,
        (∀ j, IsPolynomiallyFirstIntegralOn F (P j) Ω) ∧
          IsFunctionallyIndependentOn (fun j x ↦ MvPolynomial.eval x (P j)) Ω :=
  Iff.rfl

/-- Every polynomially completely integrable system is `C^k` completely integrable for any
`k ≥ 1` (including `∞` and `ω = ⊤`). -/
theorem IsPolynomiallyCompletelyIntegrableOn.isCompletelyIntegrableOn {n : ℕ} {k : ℕ∞ω}
    {F : (Fin n → ℝ) → Fin n → ℝ} {Ω : Set (Fin n → ℝ)}
    (h : IsPolynomiallyCompletelyIntegrableOn F Ω) (hk : 1 ≤ k) :
    IsCompletelyIntegrableOn k F Ω := by
  obtain ⟨P, hP, hind⟩ := h
  rw [isCompletelyIntegrableOn_pi_iff]
  exact ⟨fun j x ↦ MvPolynomial.eval x (P j), fun j ↦ (hP j).isFirstIntegralOn hk, hind⟩

/-- Restriction of polynomial complete integrability to any open subset `Ω₁ ⊆ Ω₂`. -/
theorem IsPolynomiallyCompletelyIntegrableOn.mono {n : ℕ} {F : (Fin n → ℝ) → Fin n → ℝ}
    {Ω₁ Ω₂ : Set (Fin n → ℝ)} (h : IsPolynomiallyCompletelyIntegrableOn F Ω₂)
    (hΩ₁ : IsOpen Ω₁) (hsub : Ω₁ ⊆ Ω₂) : IsPolynomiallyCompletelyIntegrableOn F Ω₁ := by
  obtain ⟨P, hP, hind⟩ := h
  exact ⟨P, fun j ↦ (hP j).mono hsub, hind.mono hΩ₁ hsub⟩

end CoordinateIntegrability

/-! ### Positive and negative separation witnesses -/

section Witnesses

/-- Non-vacuity witness: the punctured plane `{x : Fin 2 → ℝ | x ≠ 0}` is a full-measure open
subset of `Set.univ`. -/
theorem isFullMeasureOpenOn_ne_zero_univ :
    IsFullMeasureOpenOn {x : Fin 2 → ℝ | x ≠ 0} Set.univ := by
  refine ⟨isOpen_ne, subset_univ _, ?_⟩
  have hsdiff : (Set.univ \ {x : Fin 2 → ℝ | x ≠ 0}) = {(0 : Fin 2 → ℝ)} := by
    ext x
    simp
  rw [hsdiff, measure_singleton]

/-- Non-tautology witness: the empty set is not a full-measure open subset of `Set.univ` in
`Fin 2 → ℝ`. -/
theorem not_isFullMeasureOpenOn_empty_univ :
    ¬ IsFullMeasureOpenOn (∅ : Set (Fin 2 → ℝ)) Set.univ := by
  intro h
  have hzero : volume (Set.univ : Set (Fin 2 → ℝ)) = 0 := by
    simpa using h.measure_diff_eq_zero
  have hpos : 0 < volume (Set.univ : Set (Fin 2 → ℝ)) :=
    isOpen_univ.measure_pos volume univ_nonempty
  exact hpos.ne' hzero

/-- Non-tautology witness: constant functions on `Fin 2 → ℝ` are not locally non-constant on
`Set.univ`. -/
theorem not_isLocallyNonconstantOn_const_univ (c : ℝ) :
    ¬ IsLocallyNonconstantOn (fun _ : Fin 2 → ℝ ↦ c) Set.univ :=
  not_isLocallyNonconstantOn_const (by simp) c

/-- Non-tautology witness: a duplicated pair of functions `(h, h)` on `Fin 2 → ℝ` is never
functionally independent on `Set.univ`. -/
theorem not_isFunctionallyIndependentOn_duplicate (h : (Fin 2 → ℝ) → ℝ) :
    ¬ IsFunctionallyIndependentOn (fun _ : Fin 2 ↦ h) Set.univ := by
  rintro ⟨W, hW, hli⟩
  have hne : W.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact not_isFullMeasureOpenOn_empty_univ hW
  obtain ⟨x, hxW⟩ := hne
  have hdep := hli x hxW
  exact Fin.zero_ne_one (hdep.injective (rfl : fderiv ℝ h x = fderiv ℝ h x))

/-- Positive non-injective witness for `PreservesDimensionOn`: the 2-fold planar map
`(x, y) ↦ (x^2, y)` preserves dimension on `Set.univ`. -/
theorem preservesDimensionOn_fold2D :
    PreservesDimensionOn (fun x : Fin 2 → ℝ ↦ ![x 0 ^ 2, x 1]) Set.univ := by
  intro U _ hUo ⟨z, hzU⟩
  obtain ⟨r, hr, hzball⟩ := Metric.isOpen_iff.mp hUo z hzU
  let x0 : Fin 2 → ℝ := ![if 0 ≤ z 0 then z 0 + r / 2 else z 0 - r / 2, z 1]
  have hx0_ball : x0 ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    fin_cases i
    · dsimp [x0]
      split_ifs
      · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
    · simpa [x0] using hr
  have hx0_ne : x0 0 ≠ 0 := by
    dsimp [x0]
    split_ifs with h0
    · linarith
    · linarith
  have hx0U : x0 ∈ U := hzball hx0_ball
  obtain ⟨δ, hδ, hx0ball⟩ := Metric.isOpen_iff.mp hUo x0 hx0U
  let d : ℝ := min (δ / 2) (|x0 0| / 2)
  have hd : 0 < d := lt_min (half_pos hδ) (half_pos (abs_pos.mpr hx0_ne))
  let a : ℝ := |x0 0| - d
  let b : ℝ := |x0 0| + d
  let c : ℝ := x0 1 - d
  let e : ℝ := x0 1 + d
  have ha_pos : 0 < a := by
    have hd_abs : d ≤ |x0 0| / 2 := min_le_right _ _
    linarith [abs_pos.mpr hx0_ne]
  have hsubU : ∀ x : Fin 2 → ℝ, |x 0 - x0 0| < d → x 1 ∈ Ioo c e → x ∈ U := by
    intro x hx0 hx1
    apply hx0ball
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    fin_cases i
    · have hd_le : d ≤ δ / 2 := min_le_left _ _
      simpa [Real.dist_eq] using lt_of_lt_of_le hx0 (le_trans hd_le (half_lt_self hδ).le)
    · have hlt : |x 1 - x0 1| < d := abs_sub_lt_iff.mpr ⟨by linarith [hx1.2], by linarith [hx1.1]⟩
      have hd_le : d ≤ δ / 2 := min_le_left _ _
      simpa [Real.dist_eq] using lt_of_lt_of_le hlt (le_trans hd_le (half_lt_self hδ).le)
  let V : Set (Fin 2 → ℝ) := {y | y 0 ∈ Ioo (a ^ 2) (b ^ 2) ∧ y 1 ∈ Ioo c e}
  have hVo : IsOpen V :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  have hVne : V.Nonempty := by
    refine ⟨![x0 0 ^ 2, x0 1], ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have hsq1 : x0 0 ^ 2 = |x0 0| ^ 2 := (sq_abs (x0 0)).symm
        rw [hsq1]; dsimp [a]; nlinarith [abs_pos.mpr hx0_ne]
      · have hsq2 : x0 0 ^ 2 = |x0 0| ^ 2 := (sq_abs (x0 0)).symm
        rw [hsq2]; dsimp [b]; nlinarith [abs_pos.mpr hx0_ne]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mem_Ioo]
      exact ⟨by linarith, by linarith⟩
  have hVsub : V ⊆ (fun x : Fin 2 → ℝ ↦ ![x 0 ^ 2, x 1]) '' U := by
    rintro y ⟨hy0, hy1⟩
    have hy0_pos : 0 < y 0 := lt_trans (sq_pos_of_pos ha_pos) hy0.1
    have hsq_a : a < Real.sqrt (y 0) := by
      rw [Real.lt_sqrt ha_pos.le]
      simpa [sq] using hy0.1
    have hsq_b : Real.sqrt (y 0) < b := by
      rw [Real.sqrt_lt' (by linarith)]
      simpa [sq] using hy0.2
    let s : ℝ := if 0 < x0 0 then Real.sqrt (y 0) else -Real.sqrt (y 0)
    refine ⟨![s, y 1], hsubU ![s, y 1] ?_ hy1, ?_⟩
    · simp only [Matrix.cons_val_zero]
      by_cases hpos : 0 < x0 0
      · have hs : s = Real.sqrt (y 0) := by simp [s, hpos]
        have habs : |x0 0| = x0 0 := abs_of_pos hpos
        rw [hs, abs_sub_lt_iff]
        exact ⟨by linarith, by linarith⟩
      · have hneg : x0 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx0_ne
        have hs : s = -Real.sqrt (y 0) := by simp [s, hpos]
        have habs : |x0 0| = -x0 0 := abs_of_neg hneg
        rw [hs, abs_sub_lt_iff]
        exact ⟨by linarith, by linarith⟩
    · ext i
      fin_cases i
      · simp only [Matrix.cons_val_zero]
        by_cases hpos : 0 < x0 0
        · simp [s, hpos, Real.sq_sqrt hy0_pos.le]
        · simp [s, hpos, Real.sq_sqrt hy0_pos.le]
      · simp
  obtain ⟨w, hw⟩ := hVne
  exact ⟨w, interior_mono hVsub (hVo.interior_eq.symm ▸ hw)⟩

/-- Negative witness for `PreservesDimensionOn`: the degenerate projection `(x, y) ↦ (x, 0)` does
not preserve dimension on `Set.univ`. -/
theorem not_preservesDimensionOn_proj :
    ¬ PreservesDimensionOn (fun x : Fin 2 → ℝ ↦ ![x 0, 0]) Set.univ := by
  intro h
  obtain ⟨y, hy⟩ := h Set.univ Subset.rfl isOpen_univ univ_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hy_img : y ∈ (fun x : Fin 2 → ℝ ↦ ![x 0, 0]) '' Set.univ := interior_subset hy
  obtain ⟨x, _, rfl⟩ := hy_img
  let y' : Fin 2 → ℝ := ![x 0, r / 2]
  have hy'_ball : y' ∈ Metric.ball (![x 0, 0] : Fin 2 → ℝ) r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    fin_cases i
    · simpa [y'] using hr
    · dsimp [y']
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
  have hy'_img : y' ∈ (fun x : Fin 2 → ℝ ↦ ![x 0, 0]) '' Set.univ :=
    interior_subset (hball hy'_ball)
  obtain ⟨x', _, hx'⟩ := hy'_img
  have h1 := congrFun hx' 1
  simp only [y', Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  linarith

private lemma grad_planarRadiusSq (x : Fin 2 → ℝ) :
    grad (fun y : Fin 2 → ℝ ↦ MvPolynomial.eval y (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2))
      x = ![2 * x 0, 2 * x 1] := by
  have hfun :
      (fun y : Fin 2 → ℝ ↦ MvPolynomial.eval y (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)) =
        fun y : Fin 2 → ℝ ↦ y 0 * y 0 + y 1 * y 1 := funext fun y ↦ by
    simp [sq]
  ext i
  rw [grad_apply, hfun, partialDeriv_add i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop)]
  fin_cases i
  · change partialDeriv 0 (fun y ↦ y 0) x * x 0 + x 0 * partialDeriv 0 (fun y ↦ y 0) x +
        (partialDeriv 0 (fun y ↦ y 1) x * x 1 + x 1 * partialDeriv 0 (fun y ↦ y 1) x) =
      2 * x 0
    rw [partialDeriv_coord_self 0 x, partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1) x]
    ring
  · change partialDeriv 1 (fun y ↦ y 0) x * x 0 + x 0 * partialDeriv 1 (fun y ↦ y 0) x +
        (partialDeriv 1 (fun y ↦ y 1) x * x 1 + x 1 * partialDeriv 1 (fun y ↦ y 1) x) =
      2 * x 1
    rw [partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0) x, partialDeriv_coord_self 1 x]
    ring

private lemma isFunctionallyIndependentOn_planarRadiusSq :
    IsFunctionallyIndependentOn
      (fun (_ : Fin 1) (x : Fin 2 → ℝ) ↦
        MvPolynomial.eval x (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)) Set.univ := by
  rw [isFunctionallyIndependentOn_pi_fin_one_iff]
  refine ⟨{x : Fin 2 → ℝ | x ≠ 0}, isFullMeasureOpenOn_ne_zero_univ, fun x hx hgrad ↦ hx ?_⟩
  rw [grad_planarRadiusSq] at hgrad
  ext i
  fin_cases i
  · change x 0 = 0
    have h0 := congrFun hgrad 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
    linarith
  · change x 1 = 0
    have h1 := congrFun hgrad 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
    linarith

/-- Positive polynomial first-integral witness on `Fin 2 → ℝ`: `x^2 + y^2` is a polynomial first
integral of the planar rotation field `(-y, x)` on `Set.univ`. -/
theorem isPolynomiallyFirstIntegralOn_planarRotation :
    IsPolynomiallyFirstIntegralOn (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0])
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) Set.univ := by
  rw [isPolynomiallyFirstIntegralOn_iff_grad]
  refine ⟨isFunctionallyIndependentOn_planarRadiusSq.isLocallyNonconstantOn isOpen_univ 0,
    fun x _ ↦ ?_⟩
  rw [grad_planarRadiusSq]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Positive analytic first-integral witness on `Fin 2 → ℝ`: `x^2 + y^2` is a `C^ω` first
integral of the planar rotation field `(-y, x)` on `Set.univ`. -/
theorem isFirstIntegralOn_omega_planarRotation :
    IsFirstIntegralOn ⊤ (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0])
      (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) Set.univ := by
  have heq :
      (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)) =
        fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2 := funext fun x ↦ by simp
  simpa only [heq] using isPolynomiallyFirstIntegralOn_planarRotation.isFirstIntegralOn le_top

/-- Positive polynomial complete-integrability witness on `Fin 2 → ℝ`: the planar rotation
field `(-y, x)` is polynomially completely integrable on `Set.univ`. -/
theorem isPolynomiallyCompletelyIntegrableOn_planarRotation :
    IsPolynomiallyCompletelyIntegrableOn (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]) Set.univ :=
  ⟨fun _ ↦ MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2,
    fun _ ↦ isPolynomiallyFirstIntegralOn_planarRotation,
    isFunctionallyIndependentOn_planarRadiusSq⟩

/-- Positive analytic complete-integrability witness on `Fin 2 → ℝ`: the planar rotation field
`(-y, x)` is `C^ω` completely integrable on `Set.univ`. -/
theorem isCompletelyIntegrableOn_omega_planarRotation :
    IsCompletelyIntegrableOn ⊤ (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]) Set.univ :=
  isPolynomiallyCompletelyIntegrableOn_planarRotation.isCompletelyIntegrableOn le_top

/-- Positive local complete-integrability witness on `Fin 2 → ℝ`: the planar rotation field
`(-y, x)` is locally `C^ω` completely integrable at every point `p`. -/
theorem isLocallyCompletelyIntegrableAt_planarRotation (p : Fin 2 → ℝ) :
    IsLocallyCompletelyIntegrableAt ⊤ (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]) p :=
  isCompletelyIntegrableOn_omega_planarRotation.isLocallyCompletelyIntegrableAt
    isOpen_univ (mem_univ p)

/-- Negative separation witness on any real normed vector space: the radial expansion field
`x ↦ x` admits no `C^k` (`k ≥ 1`) first integral on any open neighborhood `Ω` of `0`. -/
theorem not_isFirstIntegralOn_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {H : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (h0 : (0 : E) ∈ Ω) :
    ¬ IsFirstIntegralOn k (fun x : E ↦ x) H Ω := by
  intro hfi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ 0 h0
  have hdiff : DifferentiableOn ℝ H Ω := hfi.differentiableOn
  have hball_const : ∀ z ∈ Metric.ball (0 : E) r, H z = H 0 := by
    intro z hz
    let g : ℝ → ℝ := fun t ↦ H (t • z)
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ Ω := fun t ht ↦ by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have hz' : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      calc
        |t| * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg z)
        _ < r := by linarith
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      hdiff.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hmem
    have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 t := fun t ht ↦ by
      have ht0 : t ≠ 0 := ht.1.ne'
      have htz : t • z ∈ Ω := hmem t (Ioo_subset_Icc_self ht)
      have hHat : DifferentiableAt ℝ H (t • z) := hdiff.differentiableAt (hΩ.mem_nhds htz)
      have hline : HasDerivAt (fun s : ℝ ↦ s • z) z t := by
        simpa [one_smul] using (hasDerivAt_id t).smul_const z
      have hcomp := hHat.hasFDerivAt.comp_hasDerivAt t hline
      have hzero : fderiv ℝ H (t • z) z = 0 := by
        calc
          fderiv ℝ H (t • z) z = fderiv ℝ H (t • z) (t⁻¹ • (t • z)) := by
            rw [inv_smul_smul₀ ht0]
          _ = t⁻¹ * fderiv ℝ H (t • z) (t • z) := by
            rw [map_smul, smul_eq_mul]
          _ = 0 := by rw [hfi.fderiv_eq_zero htz, mul_zero]
      rw [hzero] at hcomp
      exact hcomp
    have heq_eps : ∀ n : ℕ, g ((1 : ℝ) / ((n : ℝ) + 2)) = g 1 := fun n ↦ by
      let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 2)
      have hε0 : 0 < ε := by positivity
      have hε1 : ε < 1 := by
        dsimp [ε]
        rw [div_lt_one (by positivity)]
        linarith
      have hconst := constant_of_has_deriv_right_zero
        (hg_cont.mono (Icc_subset_Icc_left hε0.le))
        (fun t ht ↦ (hg_deriv t ⟨lt_of_lt_of_le hε0 ht.1, ht.2⟩).hasDerivWithinAt)
        1 (right_mem_Icc.mpr hε1.le)
      exact hconst.symm
    have htend_at :
        Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have htend_mem : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ∈ Icc (0 : ℝ) 1 := fun n ↦
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have htend1 :
        Filter.Tendsto (fun n : ℕ ↦ g ((1 : ℝ) / ((n : ℝ) + 2))) Filter.atTop (𝓝 (g 0)) :=
      (hg_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_at
          (Filter.Eventually.of_forall htend_mem))
    have htend2 :
        Filter.Tendsto (fun n : ℕ ↦ g ((1 : ℝ) / ((n : ℝ) + 2))) Filter.atTop (𝓝 (g 1)) :=
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ g 1) Filter.atTop (𝓝 (g 1))).congr
        fun n ↦ (heq_eps n).symm
    have hg01 : g 0 = g 1 := tendsto_nhds_unique htend1 htend2
    simpa [g, zero_smul, one_smul] using hg01.symm
  obtain ⟨x, hx, y, hy, hne⟩ :=
    hfi.isLocallyNonconstantOn (Metric.ball 0 r) hball Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self hr⟩
  exact hne ((hball_const x hx).trans (hball_const y hy).symm)

/-- Negative local first-integral witness on `Fin 2 → ℝ`: the radial expansion field `(x, y)`
admits no `C^k` (`k ≥ 1`, in particular `C^1`) first integral on any open neighborhood of `0`. -/
theorem not_isLocallyFirstIntegralAt_radial (k : ℕ∞ω) (H : (Fin 2 → ℝ) → ℝ) :
    ¬ IsLocallyFirstIntegralAt k (fun x : Fin 2 → ℝ ↦ x) H 0 := by
  rintro ⟨Ω, hΩ, h0, hfi⟩
  exact not_isFirstIntegralOn_radial hΩ h0 hfi

/-- Negative local complete-integrability witness on `Fin 2 → ℝ`: the radial expansion field
`(x, y)` is not locally `C^k` (`k ≥ 1`) completely integrable at `0`. -/
theorem not_isLocallyCompletelyIntegrableAt_radial (k : ℕ∞ω) :
    ¬ IsLocallyCompletelyIntegrableAt k (fun x : Fin 2 → ℝ ↦ x) (0 : Fin 2 → ℝ) := by
  intro hci
  have hdim : 2 ≤ Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [Module.finrank_fin_fun]
  obtain ⟨H, hfi⟩ := hci.exists_isLocallyFirstIntegralAt hdim
  exact not_isLocallyFirstIntegralAt_radial k H hfi

end Witnesses

end PaperLib.Dynamics
