module

public import PaperLib.Geometry.RealAlgebraic.CellDecomposition
public import TauCeti.Analysis.Complex.CoordinateRealification

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Complex-Tangential Geometry on the Unit Sphere in $\mathbb{C}^n$

This module develops complex-tangential geometry for $C^1$ curves and maps on the unit sphere
$\mathbb{S}_n = \{z \in \mathbb{C}^n : \|z\|_2 = 1\} \subset \mathbb{C}^n$, modeled canonically
on `Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1`.

## Inner product convention

In Mathlib's `InnerProductSpace ℂ E`, `inner ℂ x y` is conjugate-linear in the first argument `x`
and `ℂ`-linear in the second argument `y`; on `EuclideanSpace ℂ (Fin n)`, this is
`∑ i, star (x i) * y i`. By contrast, Rudin (*Function Theory in the Unit Ball of $\mathbb{C}^n$*)
and Vavitsas–Zarvalis write `⟨x, y⟩ = ∑ i, x i * star (y i) = inner ℂ y x`. Because
`inner ℂ x y = 0 ↔ inner ℂ y x = 0` (`inner_eq_zero_symm`), complex-tangential orthogonality is
identical under both conventions.

## Main declarations

* `Complex.IsComplexTangentialCurveOn`, `Complex.isComplexTangentialCurveOn_def`,
  `Complex.isComplexTangentialCurveOn_iff`: complex-tangential curves on `I ⊆ ℝ`, with left-inner
  and `deriv` characterizations on open intervals and compact intervals `[a, b]` (`a < b`).
* `Complex.IsComplexTangentialOn`, `Complex.isComplexTangentialOn_def`,
  `Complex.isComplexTangentialOn_iff`, `Complex.isComplexTangentialOn_iff_basis`,
  `Complex.isComplexTangentialOn_comp_linearIsometryEquiv`: complex-tangential maps on `Ω`,
  coordinate-basis characterization on `Fin m → ℝ`, and invariance under complex linear isometries.
* `Complex.tangentImage`, `Complex.IsNonSingularOn`,
  `Complex.IsNonSingularOn.finrank_tangentImage_eq`: the real tangent image
  `V_x = \mathrm{ran}(D\Phi(x))` and non-singularity predicate.
* `Complex.isComplexTangentialOn_iff_comp_curve`,
  `Complex.isComplexTangentialOn_iff_comp_curve_contDiff`: Rudin §10.5.2 curve characterization of
  complex-tangential $C^1$ maps on open sets via $C^1$ curves `[0, 1] → Ω`.
* `Complex.im_inner_fderiv_eq_zero_of_isComplexTangentialOn`,
  `Complex.finrank_tangentImage_eq_and_le`, `Complex.le_sub_one_of_isComplexTangentialOn`:
  Rudin Theorem 10.5.6 in standard Lean axioms via the $C^1$ square-integral argument, proving that
  `tangentImage Φ x` is totally real and `m + 1 ≤ n` (`m ≤ n - 1`).
* `Complex.euclideanComplexToReal` and `RealAlgebraic.IsNashDiffeomorphismOn` composition bridges
  from `RealAlgebraic.openCube m → Fin (2 * n) → ℝ` into `EuclideanSpace ℂ (Fin n)`.
* `Complex.realCircleMap`, `Complex.complexCircleMap`, `Complex.realCircleCurve`,
  `Complex.complexCircleCurve`: positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* Dimitrios Vavitsas, Konstantinos Zarvalis, *Non-cyclicity and polynomials in Dirichlet-type
  spaces of the unit ball*, arXiv:2405.03020 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Complex

/-! ### 1. Complex-Tangential `C¹` Curves and Maps -/

section Curves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A curve `γ : ℝ → E` is *complex-tangential* on `I ⊆ ℝ` if at every `t ∈ I` its velocity
vector `derivWithin γ I t` is `ℂ`-orthogonal to `γ t`: `inner ℂ (γ t) (derivWithin γ I t) = 0`
(equivalently `inner ℂ (derivWithin γ I t) (γ t) = 0`). -/
def IsComplexTangentialCurveOn (γ : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, inner ℂ (γ t) (derivWithin γ I t) = 0

/-- Definitional unfolding of `Complex.IsComplexTangentialCurveOn`. -/
theorem isComplexTangentialCurveOn_def (γ : ℝ → E) (I : Set ℝ) :
    IsComplexTangentialCurveOn γ I = ∀ t ∈ I, inner ℂ (γ t) (derivWithin γ I t) = 0 :=
  rfl

/-- Characterization of `Complex.IsComplexTangentialCurveOn`. -/
@[simp, grind =]
theorem isComplexTangentialCurveOn_iff {γ : ℝ → E} {I : Set ℝ} :
    IsComplexTangentialCurveOn γ I ↔ ∀ t ∈ I, inner ℂ (γ t) (derivWithin γ I t) = 0 :=
  Iff.rfl

/-- Equivalence of `Complex.IsComplexTangentialCurveOn` with Rudin's inner-product argument order
`inner ℂ (derivWithin γ I t) (γ t) = 0`. -/
theorem isComplexTangentialCurveOn_iff_inner_left {γ : ℝ → E} {I : Set ℝ} :
    IsComplexTangentialCurveOn γ I ↔ ∀ t ∈ I, inner ℂ (derivWithin γ I t) (γ t) = 0 := by
  simp_rw [isComplexTangentialCurveOn_iff, inner_eq_zero_symm]

/-- On an open set `I ⊆ ℝ`, `derivWithin γ I t` coincides with `deriv γ t`. -/
theorem isComplexTangentialCurveOn_iff_deriv_of_isOpen {γ : ℝ → E} {I : Set ℝ} (hI : IsOpen I) :
    IsComplexTangentialCurveOn γ I ↔ ∀ t ∈ I, inner ℂ (γ t) (deriv γ t) = 0 := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa only [derivWithin_of_isOpen hI ht] using h t ht
  · simpa only [derivWithin_of_isOpen hI ht] using h t ht

/-- On an open interval `Ioo a b`, complex-tangentiality is expressed directly via `deriv γ t`. -/
theorem isComplexTangentialCurveOn_Ioo_iff_deriv {γ : ℝ → E} {a b : ℝ} :
    IsComplexTangentialCurveOn γ (Ioo a b) ↔
      ∀ t ∈ Ioo a b, inner ℂ (γ t) (deriv γ t) = 0 :=
  isComplexTangentialCurveOn_iff_deriv_of_isOpen isOpen_Ioo

/-- For a curve differentiable on `[a, b]` (`a < b`), complex-tangentiality on `Icc a b` is
equivalent to orthogonality using the unrestricted derivative `deriv γ t`. -/
theorem isComplexTangentialCurveOn_Icc_iff_deriv {γ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, DifferentiableAt ℝ γ t) :
    IsComplexTangentialCurveOn γ (Icc a b) ↔
      ∀ t ∈ Icc a b, inner ℂ (γ t) (deriv γ t) = 0 := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have hEq : derivWithin γ (Icc a b) t = deriv γ t :=
      (hγ t ht).hasDerivAt.hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht)
    simpa only [hEq] using h t ht
  · have hEq : derivWithin γ (Icc a b) t = deriv γ t :=
      (hγ t ht).hasDerivAt.hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht)
    simpa only [hEq] using h t ht

/-- On `[a, b]` with `a < b`, a `C^1` curve is complex-tangential on `Icc a b` iff it is
complex-tangential on the open interior `Ioo a b` (in terms of `deriv γ t`). -/
theorem isComplexTangentialCurveOn_Icc_iff_Ioo_deriv {γ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    IsComplexTangentialCurveOn γ (Icc a b) ↔
      ∀ t ∈ Ioo a b, inner ℂ (γ t) (deriv γ t) = 0 := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have hEq : derivWithin γ (Icc a b) t = deriv γ t := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    simpa only [hEq] using h t (Ioo_subset_Icc_self ht)
  · have hcont :
        ContinuousOn (fun s ↦ inner ℂ (γ s) (derivWithin γ (Icc a b) s)) (Icc a b) := by
      refine hγ.continuousOn.inner ?_
      have hdf := hγ.continuousOn_fderivWithin (uniqueDiffOn_Icc hab) le_rfl
      exact (ContinuousLinearMap.apply ℝ E (1 : ℝ)).continuous.comp_continuousOn hdf
    have hzero : EqOn (fun s ↦ inner ℂ (γ s) (derivWithin γ (Icc a b) s)) 0 (Ioo a b) := by
      intro s hs
      have hEq : derivWithin γ (Icc a b) s = deriv γ s :=
        derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
      simp only [Pi.zero_apply, hEq]
      exact h s hs
    have hcl : t ∈ closure (Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact ht
    exact ((hcont t ht).mono Ioo_subset_Icc_self).eq_const_of_mem_closure hcl
      fun s hs ↦ hzero hs

/-- Complex-tangentiality of curves is invariant under complex linear isometry equivalences. -/
theorem isComplexTangentialCurveOn_comp_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (U : E₁ ≃ₗᵢ[ℂ] E₂) {γ : ℝ → E₁} {I : Set ℝ} (hI : UniqueDiffOn ℝ I) :
    IsComplexTangentialCurveOn (U ∘ γ) I ↔ IsComplexTangentialCurveOn γ I := by
  let L : E₁ ≃L[ℝ] E₂ :=
    { toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := U.continuous
      continuous_invFun := U.symm.continuous }
  have hderiv (t : ℝ) (ht : t ∈ I) : derivWithin (U ∘ γ) I t = U (derivWithin γ I t) := by
    change derivWithin (L ∘ γ) I t = L (derivWithin γ I t)
    simp only [derivWithin, L.comp_fderivWithin (hI t ht), ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  simp only [isComplexTangentialCurveOn_iff, Function.comp_apply]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa only [hderiv t ht, U.inner_map_map] using h t ht
  · simpa only [hderiv t ht, U.inner_map_map] using h t ht

end Curves

section Maps

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A map `Φ : F → E` is *complex-tangential* on `Ω ⊆ F` if at every `x ∈ Ω` and every direction
`h : F`, the Fréchet differential `fderiv ℝ Φ x h` is `ℂ`-orthogonal to `Φ x`:
`inner ℂ (Φ x) (fderiv ℝ Φ x h) = 0`. -/
def IsComplexTangentialOn (Φ : F → E) (Ω : Set F) : Prop :=
  ∀ x ∈ Ω, ∀ h : F, inner ℂ (Φ x) (fderiv ℝ Φ x h) = 0

/-- Definitional unfolding of `Complex.IsComplexTangentialOn`. -/
theorem isComplexTangentialOn_def (Φ : F → E) (Ω : Set F) :
    IsComplexTangentialOn Φ Ω = ∀ x ∈ Ω, ∀ h : F, inner ℂ (Φ x) (fderiv ℝ Φ x h) = 0 :=
  rfl

/-- Characterization of `Complex.IsComplexTangentialOn`. -/
@[simp, grind =]
theorem isComplexTangentialOn_iff {Φ : F → E} {Ω : Set F} :
    IsComplexTangentialOn Φ Ω ↔ ∀ x ∈ Ω, ∀ h : F, inner ℂ (Φ x) (fderiv ℝ Φ x h) = 0 :=
  Iff.rfl

/-- Monotonicity of `Complex.IsComplexTangentialOn` under subset inclusion. -/
theorem IsComplexTangentialOn.mono {Φ : F → E} {Ω₁ Ω₂ : Set F} (h : IsComplexTangentialOn Φ Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) : IsComplexTangentialOn Φ Ω₁ :=
  fun x hx ↦ h x (hsub hx)

/-- Equivalence of `Complex.IsComplexTangentialOn` with Rudin's inner-product argument order
`inner ℂ (fderiv ℝ Φ x h) (Φ x) = 0`. -/
theorem isComplexTangentialOn_iff_inner_left {Φ : F → E} {Ω : Set F} :
    IsComplexTangentialOn Φ Ω ↔ ∀ x ∈ Ω, ∀ h : F, inner ℂ (fderiv ℝ Φ x h) (Φ x) = 0 := by
  simp_rw [isComplexTangentialOn_iff, inner_eq_zero_symm]

/-- Basis characterization of `Complex.IsComplexTangentialOn` on `Fin m → ℝ`: it suffices to
test orthogonality on the standard basis vectors `Pi.single i 1`. -/
theorem isComplexTangentialOn_iff_basis {m : ℕ} {Φ : (Fin m → ℝ) → E} {Ω : Set (Fin m → ℝ)} :
    IsComplexTangentialOn Φ Ω ↔
      ∀ x ∈ Ω, ∀ i : Fin m, inner ℂ (Φ x) (fderiv ℝ Φ x (Pi.single i (1 : ℝ))) = 0 := by
  refine ⟨fun h x hx i ↦ h x hx (Pi.single i 1), fun h x hx v ↦ ?_⟩
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, inner_smul_right_eq_smul, h x hx i, smul_zero]

/-- Unitary invariance: `Complex.IsComplexTangentialOn` is preserved under postcomposition by
any complex linear isometry equivalence `U : E₁ ≃ₗᵢ[ℂ] E₂`. -/
theorem isComplexTangentialOn_comp_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (U : E₁ ≃ₗᵢ[ℂ] E₂) (Φ : F → E₁) (Ω : Set F) :
    IsComplexTangentialOn (U ∘ Φ) Ω ↔ IsComplexTangentialOn Φ Ω := by
  let L : E₁ ≃L[ℝ] E₂ :=
    { toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := U.continuous
      continuous_invFun := U.symm.continuous }
  have hfderiv (x : F) (h : F) : fderiv ℝ (U ∘ Φ) x h = U (fderiv ℝ Φ x h) := by
    change fderiv ℝ (L ∘ Φ) x h = L (fderiv ℝ Φ x h)
    rw [L.comp_fderiv]
    rfl
  simp only [isComplexTangentialOn_iff, Function.comp_apply]
  refine ⟨fun h x hx v ↦ ?_, fun h x hx v ↦ ?_⟩
  · simpa only [hfderiv x v, U.inner_map_map] using h x hx v
  · simpa only [hfderiv x v, U.inner_map_map] using h x hx v

end Maps

section TangentAndNonSingular

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real tangent image `V_x = \mathrm{ran}(D\Phi(x))` of a map `Φ : F → E` at `x : F`. -/
noncomputable def tangentImage (Φ : F → E) (x : F) : Submodule ℝ E :=
  LinearMap.range (fderiv ℝ Φ x : F →ₗ[ℝ] E)

/-- Definitional unfolding of `Complex.tangentImage`. -/
theorem tangentImage_def (Φ : F → E) (x : F) :
    tangentImage Φ x = LinearMap.range (fderiv ℝ Φ x : F →ₗ[ℝ] E) :=
  rfl

/-- Membership characterization for `Complex.tangentImage`. -/
@[simp, grind =]
theorem mem_tangentImage_iff {Φ : F → E} {x : F} {v : E} :
    v ∈ tangentImage Φ x ↔ ∃ h : F, fderiv ℝ Φ x h = v :=
  Iff.rfl

/-- A map `Φ : F → E` is *non-singular* on `Ω ⊆ F` if `fderiv ℝ Φ x` is injective at every
`x ∈ Ω`. -/
def IsNonSingularOn (Φ : F → E) (Ω : Set F) : Prop :=
  ∀ x ∈ Ω, Function.Injective (fderiv ℝ Φ x)

/-- Definitional unfolding of `Complex.IsNonSingularOn`. -/
theorem isNonSingularOn_def (Φ : F → E) (Ω : Set F) :
    IsNonSingularOn Φ Ω = ∀ x ∈ Ω, Function.Injective (fderiv ℝ Φ x) :=
  rfl

/-- Characterization of `Complex.IsNonSingularOn`. -/
@[simp, grind =]
theorem isNonSingularOn_iff {Φ : F → E} {Ω : Set F} :
    IsNonSingularOn Φ Ω ↔ ∀ x ∈ Ω, Function.Injective (fderiv ℝ Φ x) :=
  Iff.rfl

/-- Monotonicity of `Complex.IsNonSingularOn` under subset inclusion. -/
theorem IsNonSingularOn.mono {Φ : F → E} {Ω₁ Ω₂ : Set F} (h : IsNonSingularOn Φ Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) : IsNonSingularOn Φ Ω₁ :=
  fun x hx ↦ h x (hsub hx)

/-- Non-singularity is invariant under postcomposition by a real continuous linear equivalence. -/
theorem isNonSingularOn_comp_continuousLinearEquiv {E₂ : Type*}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (L : E ≃L[ℝ] E₂) (Φ : F → E) (Ω : Set F) :
    IsNonSingularOn (L ∘ Φ) Ω ↔ IsNonSingularOn Φ Ω := by
  simp only [isNonSingularOn_iff, L.comp_fderiv]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · exact Function.Injective.of_comp (f := L) (h x hx)
  · exact L.injective.comp (h x hx)

/-- If `Φ : F → E` is non-singular at `x ∈ Ω`, then
`Module.finrank ℝ (tangentImage Φ x) = Module.finrank ℝ F`. -/
theorem IsNonSingularOn.finrank_tangentImage_eq_finrank
    {Φ : F → E} {Ω : Set F} (hns : IsNonSingularOn Φ Ω) {x : F} (hx : x ∈ Ω) :
    Module.finrank ℝ (tangentImage Φ x) = Module.finrank ℝ F :=
  LinearMap.finrank_range_of_inj (hns x hx)

/-- If `Φ : (Fin m → ℝ) → E` is non-singular at `x ∈ Ω`, then
`Module.finrank ℝ (tangentImage Φ x) = m`. -/
theorem IsNonSingularOn.finrank_tangentImage_eq {m : ℕ} {Φ : (Fin m → ℝ) → E}
    {Ω : Set (Fin m → ℝ)} (hns : IsNonSingularOn Φ Ω) {x : Fin m → ℝ} (hx : x ∈ Ω) :
    Module.finrank ℝ (tangentImage Φ x) = m := by
  simpa using hns.finrank_tangentImage_eq_finrank hx

end TangentAndNonSingular

section OrthogonalityTangentImage

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Every tangent vector `v ∈ tangentImage Φ x` is `ℂ`-orthogonal to `Φ x` when `Φ` is
complex-tangential at `x ∈ Ω`. -/
theorem inner_eq_zero_of_mem_tangentImage {Φ : F → E} {Ω : Set F}
    (hct : IsComplexTangentialOn Φ Ω) {x : F} (hx : x ∈ Ω) {v : E}
    (hv : v ∈ tangentImage Φ x) : inner ℂ (Φ x) v = 0 := by
  obtain ⟨h, rfl⟩ := mem_tangentImage_iff.mp hv
  exact hct x hx h

end OrthogonalityTangentImage

/-! ### 2. Curve Characterization (Rudin §10.5.2) -/

section CurveCharacterization

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma isComplexTangentialOn_of_line_curves {Ω : Set F} (hΩ : IsOpen Ω) {Φ : F → E}
    (hΦ : ContDiffOn ℝ 1 Φ Ω)
    (hcurve : ∀ γ : ℝ → F, ContDiff ℝ 1 γ → MapsTo γ (Icc 0 1) Ω →
      inner ℂ (Φ (γ (1 / 2))) (deriv (Φ ∘ γ) (1 / 2)) = 0) :
    IsComplexTangentialOn Φ Ω := by
  have hΦd : DifferentiableOn ℝ Φ Ω := hΦ.differentiableOn one_ne_zero
  intro x hx h
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hΩ x hx
  let ε : ℝ := δ / (2 * (‖h‖ + 1))
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  let γ : ℝ → F := fun t ↦ x + (ε * (t - 1 / 2)) • h
  have hγ_cd : ContDiff ℝ 1 γ :=
    contDiff_const.add ((contDiff_const.mul (contDiff_id.sub contDiff_const)).smul contDiff_const)
  have hγ_maps : MapsTo γ (Icc 0 1) Ω := fun t ht ↦ by
    apply hδ_ball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_pos hε_pos]
    have hhalf : |t - 1 / 2| ≤ 1 / 2 :=
      abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    calc
      ε * |t - 1 / 2| * ‖h‖ ≤ ε * (1 / 2) * ‖h‖ := by gcongr
      _ = δ * (‖h‖ / (4 * (‖h‖ + 1))) := by simp only [ε]; field_simp; ring
      _ < δ * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hδ_pos
        rw [div_lt_one (by positivity)]
        linarith [norm_nonneg h]
      _ = δ := mul_one δ
  have hγ_deriv : HasDerivAt γ (ε • h) (1 / 2) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ ε * (t - 1 / 2)) ε (1 / 2) := by
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul ε
    simpa [γ] using (hlin.smul_const h).const_add x
  have hΦat : HasFDerivAt Φ (fderiv ℝ Φ x) x :=
    (hΦd.differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
  have hγ_val : γ (1 / 2) = x := by simp [γ]
  have hcomp : HasDerivAt (Φ ∘ γ) (fderiv ℝ Φ x (ε • h)) (1 / 2) := by
    have hΦat' : HasFDerivAt Φ (fderiv ℝ Φ x) (γ (1 / 2)) := by simpa only [hγ_val] using hΦat
    exact hΦat'.comp_hasDerivAt (1 / 2) hγ_deriv
  have heq := hcurve γ hγ_cd hγ_maps
  rw [hγ_val, hcomp.deriv, map_smul, inner_smul_right_eq_smul, smul_eq_zero] at heq
  exact heq.resolve_left hε_pos.ne'

/-- **Rudin §10.5.2**: A `C^1` map `Φ : F → E` on an open set `Ω ⊆ F` is complex-tangential on `Ω`
if and only if every `C^1` curve `γ` on `[0, 1]` with `γ([0, 1]) ⊆ Ω` composes to a
complex-tangential curve `Φ ∘ γ` on `[0, 1]`. -/
theorem isComplexTangentialOn_iff_comp_curve {Ω : Set F} (hΩ : IsOpen Ω) {Φ : F → E}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) :
    IsComplexTangentialOn Φ Ω ↔
      ∀ γ : ℝ → F, ContDiffOn ℝ 1 γ (Icc 0 1) → MapsTo γ (Icc 0 1) Ω →
        IsComplexTangentialCurveOn (Φ ∘ γ) (Icc 0 1) := by
  have hΦd : DifferentiableOn ℝ Φ Ω := hΦ.differentiableOn one_ne_zero
  constructor
  · intro hct γ hγ hmaps t ht
    have hγd : HasDerivWithinAt γ (derivWithin γ (Icc 0 1) t) (Icc 0 1) t :=
      ((hγ.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
    have hΦat : HasFDerivAt Φ (fderiv ℝ Φ (γ t)) (γ t) :=
      (hΦd.differentiableAt (hΩ.mem_nhds (hmaps ht))).hasFDerivAt
    have hcomp : HasDerivWithinAt (Φ ∘ γ)
        (fderiv ℝ Φ (γ t) (derivWithin γ (Icc 0 1) t)) (Icc 0 1) t :=
      hΦat.comp_hasDerivWithinAt t hγd
    have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t :=
      (uniqueDiffOn_Icc zero_lt_one).uniqueDiffWithinAt ht
    rw [Function.comp_apply, hcomp.derivWithin huniq]
    exact hct (γ t) (hmaps ht) (derivWithin γ (Icc 0 1) t)
  · intro hcurve
    refine isComplexTangentialOn_of_line_curves hΩ hΦ fun γ hγ hmaps ↦ ?_
    have hct := hcurve γ hγ.contDiffOn hmaps (1 / 2) ⟨by norm_num, by norm_num⟩
    have hEq : derivWithin (Φ ∘ γ) (Icc 0 1) (1 / 2) = deriv (Φ ∘ γ) (1 / 2) :=
      derivWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
    simpa only [Function.comp_apply, hEq] using hct

/-- Global `ContDiff ℝ 1` / `deriv` curve characterization of complex-tangential `C^1` maps on
open sets `Ω ⊆ F`. -/
theorem isComplexTangentialOn_iff_comp_curve_contDiff {Ω : Set F} (hΩ : IsOpen Ω) {Φ : F → E}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) :
    IsComplexTangentialOn Φ Ω ↔
      ∀ γ : ℝ → F, ContDiff ℝ 1 γ → MapsTo γ (Icc 0 1) Ω →
        ∀ t ∈ Icc 0 1, inner ℂ (Φ (γ t)) (deriv (Φ ∘ γ) t) = 0 := by
  have hΦd : DifferentiableOn ℝ Φ Ω := hΦ.differentiableOn one_ne_zero
  constructor
  · intro hct γ hγ hmaps t ht
    have hγat : DifferentiableAt ℝ γ t := hγ.differentiable one_ne_zero t
    have hΦat : HasFDerivAt Φ (fderiv ℝ Φ (γ t)) (γ t) :=
      (hΦd.differentiableAt (hΩ.mem_nhds (hmaps ht))).hasFDerivAt
    have hcomp : HasDerivAt (Φ ∘ γ) (fderiv ℝ Φ (γ t) (deriv γ t)) t :=
      hΦat.comp_hasDerivAt t hγat.hasDerivAt
    rw [hcomp.deriv]
    exact hct (γ t) (hmaps ht) (deriv γ t)
  · intro hcurve
    refine isComplexTangentialOn_of_line_curves hΩ hΦ fun γ hγ hmaps ↦ ?_
    exact hcurve γ hγ hmaps (1 / 2) ⟨by norm_num, by norm_num⟩

end CurveCharacterization

/-! ### 3. Real Dimension Bound (Rudin Theorem 10.5.6) -/

section DimensionBound

private lemma side_error_eval {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Ω : Set F} (hΩ : IsOpen Ω) {Φ : F → E} (hΦd : DifferentiableOn ℝ Φ Ω)
    (hfd_cont : ContinuousOn (fderiv ℝ Φ) Ω) (hct : IsComplexTangentialOn Φ Ω)
    {x : F} {δ₁ : ℝ} (hball_Ω : Metric.ball x δ₁ ⊆ Ω) {h : ℝ} (hh_pos : 0 < h)
    {p₀ q : F} (hpq_ball : ∀ τ ∈ Icc (0 : ℝ) 1, x + h • (p₀ + τ • q) ∈ Metric.ball x δ₁) :
    (∫ τ in (0 : ℝ)..1,
      inner ℂ (h⁻¹ • (Φ (x + h • (p₀ + τ • q)) - Φ x))
        (fderiv ℝ Φ (x + h • (p₀ + τ • q)) q)) =
      (h⁻¹ : ℝ) • (h⁻¹ : ℝ) •
        (-inner ℂ (Φ x) (Φ (x + h • p₀ + h • q) - Φ (x + h • p₀))) := by
  let x₀ : F := x + h • p₀
  have hmem_seg : ∀ s ∈ Icc (0 : ℝ) h, x₀ + s • q ∈ Ω := fun s hs ↦ by
    have hτ : s / h ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hh_pos.le, (div_le_one hh_pos).mpr hs.2⟩
    have hpt : x₀ + s • q = x + h • (p₀ + (s / h) • q) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hh_pos.ne', add_assoc]
    rw [hpt]
    exact hball_Ω (hpq_ball (s / h) hτ)
  have hderiv : ∀ s ∈ Icc (0 : ℝ) h,
      HasDerivAt (fun s' : ℝ ↦ Φ (x₀ + s' • q)) (fderiv ℝ Φ (x₀ + s • q) q) s := fun s hs ↦ by
    have hΦat : HasFDerivAt Φ (fderiv ℝ Φ (x₀ + s • q)) (x₀ + s • q) :=
      (hΦd.differentiableAt (hΩ.mem_nhds (hmem_seg s hs))).hasFDerivAt
    exact hΦat.comp_hasDerivAt s (by simpa using ((hasDerivAt_id s).smul_const q).const_add x₀)
  have hcont_d : ContinuousOn (fun s : ℝ ↦ fderiv ℝ Φ (x₀ + s • q) q) (Icc 0 h) :=
    (ContinuousLinearMap.apply ℝ E q).continuous.comp_continuousOn
      (hfd_cont.comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const)) hmem_seg)
  have hint_d : IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ Φ (x₀ + s • q) q) volume 0 h :=
    hcont_d.intervalIntegrable_of_Icc hh_pos.le
  have hftc : ∫ s in (0 : ℝ)..h, fderiv ℝ Φ (x₀ + s • q) q = Φ (x₀ + h • q) - Φ x₀ := by
    simpa only [zero_smul, add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hderiv s (uIcc_of_le hh_pos.le ▸ hs)) hint_d
  let L₀ : E →L[ℂ] ℂ := innerSL ℂ (Φ x)
  have hL₀_int : ∫ s in (0 : ℝ)..h, inner ℂ (Φ x) (fderiv ℝ Φ (x₀ + s • q) q) =
      inner ℂ (Φ x) (Φ (x₀ + h • q) - Φ x₀) := by
    have hcomm := L₀.intervalIntegral_comp_comm hint_d
    rw [hftc] at hcomm
    simpa only [L₀, innerSL_apply_apply] using hcomm
  have hcont_Φ : ContinuousOn (fun s ↦ Φ (x₀ + s • q)) (Icc 0 h) :=
    hΦd.continuousOn.comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
      hmem_seg
  have hint_f : IntervalIntegrable
      (fun s ↦ inner ℂ (Φ (x₀ + s • q)) (fderiv ℝ Φ (x₀ + s • q) q)) volume 0 h :=
    (hcont_Φ.inner hcont_d).intervalIntegrable_of_Icc hh_pos.le
  have hint_c : IntervalIntegrable
      (fun s ↦ inner ℂ (Φ x) (fderiv ℝ Φ (x₀ + s • q) q)) volume 0 h :=
    (L₀.continuous.comp_continuousOn hcont_d).intervalIntegrable_of_Icc hh_pos.le
  have hzero : ∫ s in (0 : ℝ)..h, inner ℂ (Φ (x₀ + s • q)) (fderiv ℝ Φ (x₀ + s • q) q) = 0 := by
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
    have hs' : s ∈ Icc (0 : ℝ) h := by rwa [← uIcc_of_le hh_pos.le]
    exact hct _ (hmem_seg s hs') q
  have hside_sub :
      ∫ s in (0 : ℝ)..h, inner ℂ (Φ (x₀ + s • q) - Φ x) (fderiv ℝ Φ (x₀ + s • q) q) =
        -inner ℂ (Φ x) (Φ (x₀ + h • q) - Φ x₀) := by
    simp_rw [inner_sub_left]
    rw [intervalIntegral.integral_sub hint_f hint_c, hzero, hL₀_int, zero_sub]
  symm
  rw [← hside_sub]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s ↦ inner ℂ (Φ (x₀ + s • q) - Φ x) (fderiv ℝ Φ (x₀ + s • q) q))
    hh_pos.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [← inner_smul_left_eq_smul]
  have hpt : x₀ + (h * τ) • q = x + h • (p₀ + τ • q) := by
    simp only [x₀, smul_add, mul_smul, add_assoc]
  rw [hpt]

private lemma side_error_approx {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Ω : Set F} (hΩ : IsOpen Ω) {Φ : F → E} (hΦd : DifferentiableOn ℝ Φ Ω)
    (hfd_cont : ContinuousOn (fderiv ℝ Φ) Ω)
    {x : F} {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hball_Ω : Metric.ball x δ₁ ⊆ Ω)
    {η : ℝ} (hfd_bound : ∀ y ∈ Metric.ball x δ₁, ‖fderiv ℝ Φ y - fderiv ℝ Φ x‖ ≤ η)
    (hη_le : η ≤ 1) {h M : ℝ} (hh_pos : 0 < h) (hM : 0 ≤ M)
    {p₀ q : F} (hq : ‖q‖ ≤ M) (hpq_norm : ∀ τ ∈ Icc (0 : ℝ) 1, ‖p₀ + τ • q‖ ≤ M)
    (hpq_ball : ∀ τ ∈ Icc (0 : ℝ) 1, x + h • (p₀ + τ • q) ∈ Metric.ball x δ₁)
    {ε : ℝ} (hηε : 2 * η * M * ((‖fderiv ℝ Φ x‖ + 1) * M) ≤ ε) :
    ‖(∫ τ in (0 : ℝ)..1,
        inner ℂ (h⁻¹ • (Φ (x + h • (p₀ + τ • q)) - Φ x))
          (fderiv ℝ Φ (x + h • (p₀ + τ • q)) q)) -
      ∫ τ in (0 : ℝ)..1, inner ℂ (fderiv ℝ Φ x (p₀ + τ • q)) (fderiv ℝ Φ x q)‖ ≤ ε := by
  let K : ℝ := ‖fderiv ℝ Φ x‖ + 1
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  let ψ : F → E := fun y ↦ Φ y - Φ x - fderiv ℝ Φ x (y - x)
  have hψ_deriv : ∀ y ∈ Metric.ball x δ₁,
      HasFDerivWithinAt ψ (fderiv ℝ Φ y - fderiv ℝ Φ x) (Metric.ball x δ₁) y := fun y hy ↦ by
    have hΦat : HasFDerivAt Φ (fderiv ℝ Φ y) y :=
      (hΦd.differentiableAt (hΩ.mem_nhds (hball_Ω hy))).hasFDerivAt
    have hlin : HasFDerivAt (fun y' : F ↦ fderiv ℝ Φ x (y' - x))
        ((fderiv ℝ Φ x).comp (ContinuousLinearMap.id ℝ F)) y :=
      (fderiv ℝ Φ x).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
    rw [ContinuousLinearMap.comp_id] at hlin
    exact ((hΦat.sub_const (Φ x)).sub hlin).hasFDerivWithinAt
  have hη_nn : 0 ≤ η := by
    simpa only [sub_self, norm_zero] using hfd_bound x (Metric.mem_ball_self hδ₁_pos)
  let w : ℝ → F := fun τ ↦ p₀ + τ • q
  have hcw : ContinuousOn w (Icc 0 1) :=
    continuousOn_const.add (continuousOn_id.smul continuousOn_const)
  have hdu : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖h⁻¹ • (Φ (x + h • w τ) - Φ x) - fderiv ℝ Φ x (w τ)‖ ≤ η * M := fun τ hτ ↦ by
    have hmvt := (convex_ball x δ₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hψ_deriv hfd_bound (Metric.mem_ball_self hδ₁_pos) (hpq_ball τ hτ)
    have hψx : ψ x = 0 := by simp [ψ]
    have hψy : ψ (x + h • w τ) = Φ (x + h • w τ) - Φ x - h • fderiv ℝ Φ x (w τ) := by
      simp [ψ, add_sub_cancel_left, map_smul]
    rw [hψx, sub_zero, hψy, add_sub_cancel_left] at hmvt
    have hinv : h⁻¹ • (Φ (x + h • w τ) - Φ x) - fderiv ℝ Φ x (w τ) =
        h⁻¹ • (Φ (x + h • w τ) - Φ x - h • fderiv ℝ Φ x (w τ)) := by
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul]
    rw [hinv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos)]
    calc
      h⁻¹ * ‖Φ (x + h • w τ) - Φ x - h • fderiv ℝ Φ x (w τ)‖
          ≤ h⁻¹ * (η * ‖h • w τ‖) := mul_le_mul_of_nonneg_left hmvt (inv_pos.mpr hh_pos).le
      _ = η * ‖w τ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]; field_simp
      _ ≤ η * M := mul_le_mul_of_nonneg_left (hpq_norm τ hτ) hη_nn
  have hdv : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ Φ (x + h • w τ) q - fderiv ℝ Φ x q‖ ≤ η * M := fun τ hτ ↦
    ((fderiv ℝ Φ (x + h • w τ) - fderiv ℝ Φ x).le_opNorm q).trans
      (mul_le_mul (hfd_bound _ (hpq_ball τ hτ)) hq (norm_nonneg _) hη_nn)
  have hcont_u : ContinuousOn (fun τ ↦ h⁻¹ • (Φ (x + h • w τ) - Φ x)) (Icc 0 1) :=
    continuousOn_const.smul ((hΦd.continuousOn.comp
      (continuousOn_const.add (continuousOn_const.smul hcw))
      fun τ hτ ↦ hball_Ω (hpq_ball τ hτ)).sub continuousOn_const)
  have hcont_v : ContinuousOn (fun τ ↦ fderiv ℝ Φ (x + h • w τ) q) (Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ E q).continuous.comp_continuousOn
      (hfd_cont.comp (continuousOn_const.add (continuousOn_const.smul hcw))
        fun τ hτ ↦ hball_Ω (hpq_ball τ hτ))
  have hint : IntervalIntegrable
      (fun τ ↦ inner ℂ (h⁻¹ • (Φ (x + h • w τ) - Φ x)) (fderiv ℝ Φ (x + h • w τ) q))
      volume 0 1 := by
    rw [← uIcc_of_le zero_le_one] at hcont_u hcont_v
    exact (hcont_u.inner hcont_v).intervalIntegrable
  have hint₀ : IntervalIntegrable
      (fun τ ↦ inner ℂ (fderiv ℝ Φ x (w τ)) (fderiv ℝ Φ x q)) volume 0 1 := by
    have hcw' : ContinuousOn w (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
    exact (((fderiv ℝ Φ x).continuous.comp_continuousOn hcw').inner
      continuousOn_const).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint hint₀]
  have hnorm : ‖∫ τ in (0 : ℝ)..1,
      (inner ℂ (h⁻¹ • (Φ (x + h • w τ) - Φ x)) (fderiv ℝ Φ (x + h • w τ) q) -
        inner ℂ (fderiv ℝ Φ x (w τ)) (fderiv ℝ Φ x q))‖ ≤ ε * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at hτ
      exact Ioc_subset_Icc_self hτ
    have hsplit :
        inner ℂ (h⁻¹ • (Φ (x + h • w τ) - Φ x)) (fderiv ℝ Φ (x + h • w τ) q) -
          inner ℂ (fderiv ℝ Φ x (w τ)) (fderiv ℝ Φ x q) =
        inner ℂ (h⁻¹ • (Φ (x + h • w τ) - Φ x) - fderiv ℝ Φ x (w τ))
          (fderiv ℝ Φ (x + h • w τ) q) +
        inner ℂ (fderiv ℝ Φ x (w τ)) (fderiv ℝ Φ (x + h • w τ) q - fderiv ℝ Φ x q) := by
      rw [inner_sub_left, inner_sub_right]; ring
    have hu₀ : ‖fderiv ℝ Φ x (w τ)‖ ≤ K * M :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hpq_norm τ hτ') (norm_nonneg _) hK_nn)
    have hv_b : ‖fderiv ℝ Φ (x + h • w τ) q‖ ≤ K * M := by
      calc
        ‖fderiv ℝ Φ (x + h • w τ) q‖
            = ‖(fderiv ℝ Φ (x + h • w τ) q - fderiv ℝ Φ x q) + fderiv ℝ Φ x q‖ := by
          rw [sub_add_cancel]
        _ ≤ ‖fderiv ℝ Φ (x + h • w τ) q - fderiv ℝ Φ x q‖ + ‖fderiv ℝ Φ x q‖ := norm_add_le _ _
        _ ≤ η * M + ‖fderiv ℝ Φ x‖ * M := add_le_add (hdv τ hτ')
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hq (norm_nonneg _)))
        _ ≤ 1 * M + ‖fderiv ℝ Φ x‖ * M := by gcongr
        _ = K * M := by simp only [K]; ring
    rw [hsplit]
    calc
      ‖inner ℂ (h⁻¹ • (Φ (x + h • w τ) - Φ x) - fderiv ℝ Φ x (w τ))
            (fderiv ℝ Φ (x + h • w τ) q) +
          inner ℂ (fderiv ℝ Φ x (w τ)) (fderiv ℝ Φ (x + h • w τ) q - fderiv ℝ Φ x q)‖
          ≤ ‖h⁻¹ • (Φ (x + h • w τ) - Φ x) - fderiv ℝ Φ x (w τ)‖ *
              ‖fderiv ℝ Φ (x + h • w τ) q‖ +
            ‖fderiv ℝ Φ x (w τ)‖ * ‖fderiv ℝ Φ (x + h • w τ) q - fderiv ℝ Φ x q‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ (η * M) * (K * M) + (K * M) * (η * M) :=
        add_le_add
          (mul_le_mul (hdu τ hτ') hv_b (norm_nonneg _) (mul_nonneg hη_nn hM))
          (mul_le_mul hu₀ (hdv τ hτ') (norm_nonneg _) (mul_nonneg hK_nn hM))
      _ ≤ ε := by linarith
  simpa [abs_of_pos zero_lt_one, mul_one] using hnorm

private lemma square_limit_eval {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (L : F →L[ℝ] E) (u v : F) :
    (∫ τ in (0 : ℝ)..1, inner ℂ (L (0 + τ • u)) (L u)) +
    (∫ τ in (0 : ℝ)..1, inner ℂ (L (u + τ • v)) (L v)) -
    (∫ τ in (0 : ℝ)..1, inner ℂ (L (v + τ • u)) (L u)) -
    (∫ τ in (0 : ℝ)..1, inner ℂ (L (0 + τ • v)) (L v)) =
      inner ℂ (L u) (L v) - inner ℂ (L v) (L u) := by
  have hint (p₀ q : F) :
      IntervalIntegrable (fun τ ↦ inner ℂ (L (p₀ + τ • q)) (L q)) volume 0 1 :=
    (((L.continuous.comp_continuousOn
      (continuousOn_const.add (continuousOn_id.smul continuousOn_const))).inner
        continuousOn_const)).intervalIntegrable
  have hi1 := hint 0 u
  have hi2 := hint u v
  have hi3 := hint v u
  have hi4 := hint 0 v
  rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_sub (hi1.add hi2) hi3,
    ← intervalIntegral.integral_sub ((hi1.add hi2).sub hi3) hi4]
  have hconst : (fun τ : ℝ ↦
      inner ℂ (L (0 + τ • u)) (L u) + inner ℂ (L (u + τ • v)) (L v) -
      inner ℂ (L (v + τ • u)) (L u) - inner ℂ (L (0 + τ • v)) (L v)) =
      fun _ ↦ inner ℂ (L u) (L v) - inner ℂ (L v) (L u) := by
    ext τ
    simp only [zero_add, map_add, map_smul, inner_add_left]
    ring
  rw [hconst, intervalIntegral.integral_const]
  simp

/-- **Rudin Theorem 10.5.6 (total-reality step)**: If `Φ : F → E` is `C^1` and complex-tangential
on an open set `Ω ⊆ F`, then for every `x ∈ Ω` and `u, v : F`,
`(inner ℂ (fderiv ℝ Φ x u) (fderiv ℝ Φ x v)).im = 0`. -/
theorem im_inner_fderiv_eq_zero_of_isComplexTangentialOn {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Ω : Set F} (hΩ : IsOpen Ω) {Φ : F → E} (hΦ : ContDiffOn ℝ 1 Φ Ω)
    (hct : IsComplexTangentialOn Φ Ω) {x : F} (hx : x ∈ Ω) (u v : F) :
    (inner ℂ (fderiv ℝ Φ x u) (fderiv ℝ Φ x v)).im = 0 := by
  let A : E := fderiv ℝ Φ x u
  let B : E := fderiv ℝ Φ x v
  have hΦd : DifferentiableOn ℝ Φ Ω := hΦ.differentiableOn one_ne_zero
  have hfd_cont : ContinuousOn (fderiv ℝ Φ) Ω :=
    (hΦ.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl).congr
      fun y hy ↦ (fderivWithin_of_isOpen hΩ hy).symm
  have hfd_at : ContinuousAt (fderiv ℝ Φ) x := (hfd_cont x hx).continuousAt (hΩ.mem_nhds hx)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hΩ x hx
  let M : ℝ := ‖u‖ + ‖v‖ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let L_lim : ℂ := inner ℂ A B - inner ℂ B A
  have hlimit : ∀ ε > 0, ‖L_lim‖ ≤ ε := fun ε hε ↦ by
    let K : ℝ := ‖fderiv ℝ Φ x‖ + 1
    have hK_pos : 0 < K := by dsimp [K]; positivity
    let η : ℝ := min 1 (ε / (8 * (M * M * K + 1)))
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
    have hη_le : η ≤ 1 := min_le_left _ _
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hfd_at η hη_pos
    let δ₁ : ℝ := min δ r
    have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos hr_pos
    have hball_Ω : Metric.ball x δ₁ ⊆ Ω :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hδ_ball
    have hfd_bound : ∀ y ∈ Metric.ball x δ₁, ‖fderiv ℝ Φ y - fderiv ℝ Φ x‖ ≤ η := fun y hy ↦ by
      have hyr : dist y x < r := Metric.ball_subset_ball (min_le_right _ _) hy
      rw [← dist_eq_norm]
      exact (hr hyr).le
    let h : ℝ := δ₁ / (2 * M)
    have hh_pos : 0 < h := div_pos hδ₁_pos (by positivity)
    have hball_norm : ∀ p₀ q : F, (∀ τ ∈ Icc (0 : ℝ) 1, ‖p₀ + τ • q‖ ≤ M) →
        ∀ τ ∈ Icc (0 : ℝ) 1, x + h • (p₀ + τ • q) ∈ Metric.ball x δ₁ :=
      fun p₀ q hnorm τ hτ ↦ by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hh_pos]
        calc
          h * ‖p₀ + τ • q‖ ≤ h * M := mul_le_mul_of_nonneg_left (hnorm τ hτ) hh_pos.le
          _ = δ₁ / 2 := by simp only [h]; field_simp
          _ < δ₁ := half_lt_self hδ₁_pos
    have hηε : 2 * η * M * (K * M) ≤ ε / 4 := by
      have h1 : η ≤ ε / (8 * (M * M * K + 1)) := min_le_right _ _
      have hden : 0 < M * M * K + 1 := by positivity
      calc
        2 * η * M * (K * M) = 2 * η * (M * M * K) := by ring
        _ ≤ 2 * (ε / (8 * (M * M * K + 1))) * (M * M * K) := by gcongr
        _ = (ε / 4) * ((M * M * K) / (M * M * K + 1)) := by field_simp; ring
        _ ≤ (ε / 4) * 1 := by
          gcongr
          exact (div_le_one hden).mpr (le_add_of_nonneg_right zero_le_one)
        _ = ε / 4 := mul_one _
    have hnorm_sum : ∀ a b : F, ‖a‖ + ‖b‖ ≤ M →
        ∀ τ ∈ Icc (0 : ℝ) 1, ‖a + τ • b‖ ≤ M := fun a b hab τ hτ ↦ by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      have : τ * ‖b‖ ≤ ‖b‖ := mul_le_of_le_one_left (norm_nonneg b) hτ.2
      linarith
    have hu_M : ‖u‖ ≤ M := by dsimp [M]; linarith [norm_nonneg v]
    have hv_M : ‖v‖ ≤ M := by dsimp [M]; linarith [norm_nonneg u]
    have huv_M : ‖u‖ + ‖v‖ ≤ M := by dsimp [M]; linarith
    have hn0u := hnorm_sum 0 u (by simpa using hu_M)
    have hnuv := hnorm_sum u v huv_M
    have hnvu := hnorm_sum v u (by linarith)
    have hn0v := hnorm_sum 0 v (by simpa using hv_M)
    let I_s : F → F → ℂ := fun p₀ q ↦ ∫ τ in (0 : ℝ)..1,
      inner ℂ (h⁻¹ • (Φ (x + h • (p₀ + τ • q)) - Φ x)) (fderiv ℝ Φ (x + h • (p₀ + τ • q)) q)
    let J_s : F → F → ℂ := fun p₀ q ↦ ∫ τ in (0 : ℝ)..1,
      inner ℂ (fderiv ℝ Φ x (p₀ + τ • q)) (fderiv ℝ Φ x q)
    have he1 := side_error_eval hΩ hΦd hfd_cont hct hball_Ω hh_pos (hball_norm 0 u hn0u)
    have he2 := side_error_eval hΩ hΦd hfd_cont hct hball_Ω hh_pos (hball_norm u v hnuv)
    have he3 := side_error_eval hΩ hΦd hfd_cont hct hball_Ω hh_pos (hball_norm v u hnvu)
    have he4 := side_error_eval hΩ hΦd hfd_cont hct hball_Ω hh_pos (hball_norm 0 v hn0v)
    have ha1 := side_error_approx hΩ hΦd hfd_cont hδ₁_pos hball_Ω hfd_bound hη_le
      hh_pos hM_pos.le hu_M hn0u (hball_norm 0 u hn0u) hηε
    have ha2 := side_error_approx hΩ hΦd hfd_cont hδ₁_pos hball_Ω hfd_bound hη_le
      hh_pos hM_pos.le hv_M hnuv (hball_norm u v hnuv) hηε
    have ha3 := side_error_approx hΩ hΦd hfd_cont hδ₁_pos hball_Ω hfd_bound hη_le
      hh_pos hM_pos.le hu_M hnvu (hball_norm v u hnvu) hηε
    have ha4 := side_error_approx hΩ hΦd hfd_cont hδ₁_pos hball_Ω hfd_bound hη_le
      hh_pos hM_pos.le hv_M hn0v (hball_norm 0 v hn0v) hηε
    have hI_sum : I_s 0 u + I_s u v - I_s v u - I_s 0 v = 0 := by
      dsimp only [I_s]
      rw [he1, he2, he3, he4]
      simp only [smul_zero, add_zero]
      rw [add_assoc x (h • v) (h • u), add_comm (h • v) (h • u), ← add_assoc]
      simp only [← smul_add, ← smul_sub]
      have h0 :
          (-(Φ (x + h • u) - Φ x) + -(Φ (x + h • u + h • v) - Φ (x + h • u)) -
            -(Φ (x + h • u + h • v) - Φ (x + h • v)) - -(Φ (x + h • v) - Φ x)) = 0 := by abel
      have hsub :
          -inner ℂ (Φ x) (Φ (x + h • u) - Φ x) +
            -inner ℂ (Φ x) (Φ (x + h • u + h • v) - Φ (x + h • u)) -
            -inner ℂ (Φ x) (Φ (x + h • u + h • v) - Φ (x + h • v)) -
            -inner ℂ (Φ x) (Φ (x + h • v) - Φ x) =
          inner ℂ (Φ x) (-(Φ (x + h • u) - Φ x) + -(Φ (x + h • u + h • v) - Φ (x + h • u)) -
            -(Φ (x + h • u + h • v) - Φ (x + h • v)) - -(Φ (x + h • v) - Φ x)) := by
        simp only [inner_neg_right, inner_add_right, inner_sub_right]
      rw [hsub, h0, inner_zero_right, smul_zero, smul_zero]
    have hJ_eval : J_s 0 u + J_s u v - J_s v u - J_s 0 v = L_lim :=
      square_limit_eval (fderiv ℝ Φ x) u v
    have hL_split : L_lim =
        (J_s 0 u - I_s 0 u) + (J_s u v - I_s u v) - (J_s v u - I_s v u) - (J_s 0 v - I_s 0 v) := by
      rw [← hJ_eval, ← sub_zero (J_s 0 u + J_s u v - J_s v u - J_s 0 v), ← hI_sum]
      ring
    rw [hL_split]
    calc
      ‖_‖ ≤ ‖J_s 0 u - I_s 0 u‖ + ‖J_s u v - I_s u v‖ +
            ‖J_s v u - I_s v u‖ + ‖J_s 0 v - I_s 0 v‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
      _ ≤ ε / 4 + ε / 4 + ε / 4 + ε / 4 := by
        rw [norm_sub_rev (J_s 0 u), norm_sub_rev (J_s u v),
          norm_sub_rev (J_s v u), norm_sub_rev (J_s 0 v)]
        exact add_le_add (add_le_add (add_le_add ha1 ha2) ha3) ha4
      _ = ε := by ring
  have hL_zero : L_lim = 0 := norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ by
    simpa using hlimit ε hε)
  have hsymm : inner ℂ A B = inner ℂ B A := sub_eq_zero.mp hL_zero
  have him : (inner ℂ A B).im = (inner ℂ B A).im := congrArg Complex.im hsymm
  have hconj : (inner ℂ B A).im = -(inner ℂ A B).im := by
    rw [← inner_conj_symm B A, Complex.conj_im]
  linarith

private lemma complex_linearIndependent_cons_of_totallyReal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {z : E} (hz : z ≠ 0) {V : Submodule ℝ E}
    (horth : ∀ v ∈ V, inner ℂ z v = 0)
    (htr : ∀ v ∈ V, ∀ w ∈ V, (inner ℂ v w).im = 0)
    {m : ℕ} (b : Module.Basis (Fin m) ℝ V) :
    LinearIndependent ℂ (Fin.cons z (fun i : Fin m ↦ (b i : E))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let c₀ : ℂ := c 0
  let c' : Fin m → ℂ := Fin.tail c
  have hsum : c₀ • z + ∑ i : Fin m, c' i • (b i : E) = 0 := by
    simpa [c₀, c', Fin.sum_univ_succ, Fin.tail] using hc
  have hc₀ : c₀ = 0 := by
    have hinner := congrArg (inner ℂ z) hsum
    rw [inner_zero_right, inner_add_right, inner_smul_right, inner_sum] at hinner
    have htail : ∑ i : Fin m, inner ℂ z (c' i • (b i : E)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [inner_smul_right, horth (b i : E) (b i).property, mul_zero]
    rw [htail, add_zero, mul_eq_zero] at hinner
    exact hinner.resolve_right (inner_self_ne_zero.mpr hz)
  have hsum' : ∑ i : Fin m, c' i • (b i : E) = 0 := by
    simpa [hc₀] using hsum
  let uRe : E := ∑ i : Fin m, (c' i).re • (b i : E)
  let uIm : E := ∑ i : Fin m, (c' i).im • (b i : E)
  have huRe_mem : uRe ∈ V := V.sum_mem fun i _ ↦ V.smul_mem _ (b i).property
  have huIm_mem : uIm ∈ V := V.sum_mem fun i _ ↦ V.smul_mem _ (b i).property
  have hsplit : uRe + Complex.I • uIm = 0 := by
    have hterm (i : Fin m) : c' i • (b i : E) =
        (c' i).re • (b i : E) + Complex.I • ((c' i).im • (b i : E)) := by
      conv_lhs => rw [← Complex.re_add_im (c' i)]
      rw [add_smul, Complex.coe_smul, mul_comm, mul_smul, Complex.coe_smul]
    calc
      uRe + Complex.I • uIm
          = (∑ i : Fin m, (c' i).re • (b i : E)) +
            ∑ i : Fin m, Complex.I • ((c' i).im • (b i : E)) := by
        simp only [uRe, uIm, Finset.smul_sum]
      _ = ∑ i : Fin m, ((c' i).re • (b i : E) + Complex.I • ((c' i).im • (b i : E))) := by
        rw [Finset.sum_add_distrib]
      _ = ∑ i : Fin m, c' i • (b i : E) := Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
      _ = 0 := hsum'
  have huIm_zero : uIm = 0 := by
    have hinner := congrArg (inner ℂ uIm) hsplit
    rw [inner_zero_right, inner_add_right, inner_smul_right] at hinner
    have him0 := congrArg Complex.im hinner
    have h1 : (inner ℂ uIm uRe).im = 0 := htr uIm huIm_mem uRe huRe_mem
    have h2 : (inner ℂ uIm uIm).im = 0 := htr uIm huIm_mem uIm huIm_mem
    have hre : (inner ℂ uIm uIm).re = 0 := by
      simpa [h1, h2] using him0
    have hself : inner ℂ uIm uIm = 0 := Complex.ext hre h2
    exact inner_self_eq_zero.mp hself
  have huRe_zero : uRe = 0 := by
    simpa [huIm_zero] using hsplit
  have hc'_re : ∀ i : Fin m, (c' i).re = 0 := by
    have hb_ind := b.linearIndependent
    have hsumV : (∑ i : Fin m, (c' i).re • b i) = 0 := by
      ext1
      simpa [uRe] using huRe_zero
    exact Fintype.linearIndependent_iff.mp hb_ind _ hsumV
  have hc'_im : ∀ i : Fin m, (c' i).im = 0 := by
    have hb_ind := b.linearIndependent
    have hsumV : (∑ i : Fin m, (c' i).im • b i) = 0 := by
      ext1
      simpa [uIm] using huIm_zero
    exact Fintype.linearIndependent_iff.mp hb_ind _ hsumV
  intro k
  cases k using Fin.cases with
  | zero => exact hc₀
  | succ i => exact Complex.ext (hc'_re i) (hc'_im i)

/-- **Rudin Theorem 10.5.6 (polymorphic finite-dimensional version)**: If `Φ : F → E` is `C^1` and
complex-tangential on an open set `Ω ⊆ F` with `Φ x ≠ 0` at `x ∈ Ω`, then
`Module.finrank ℝ (tangentImage Φ x) + 1 ≤ Module.finrank ℂ E`. -/
theorem finrank_tangentImage_add_one_le_of_ne_zero {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω : Set F} (hΩ : IsOpen Ω) {Φ : F → E} (hΦ : ContDiffOn ℝ 1 Φ Ω)
    (hct : IsComplexTangentialOn Φ Ω) {x : F} (hx : x ∈ Ω) (hne : Φ x ≠ 0) :
    Module.finrank ℝ (tangentImage Φ x) + 1 ≤ Module.finrank ℂ E := by
  let V : Submodule ℝ E := tangentImage Φ x
  let m : ℕ := Module.finrank ℝ V
  have hV_fin : Module.Finite ℝ V :=
    LinearMap.finiteDimensional_range (fderiv ℝ Φ x : F →ₗ[ℝ] E)
  let b : Module.Basis (Fin m) ℝ V := Module.finBasisOfFinrankEq ℝ V rfl
  have horth : ∀ v ∈ V, inner ℂ (Φ x) v = 0 := fun v hv ↦
    inner_eq_zero_of_mem_tangentImage hct hx hv
  have htr : ∀ v ∈ V, ∀ w ∈ V, (inner ℂ v w).im = 0 := fun v hv w hw ↦ by
    obtain ⟨u₁, rfl⟩ := mem_tangentImage_iff.mp hv
    obtain ⟨u₂, rfl⟩ := mem_tangentImage_iff.mp hw
    exact im_inner_fderiv_eq_zero_of_isComplexTangentialOn hΩ hΦ hct hx u₁ u₂
  have hli := complex_linearIndependent_cons_of_totallyReal hne horth htr b
  have hcard := hli.fintype_card_le_finrank
  simpa [m] using hcard

/-- **Rudin Theorem 10.5.6 / Vavitsas–Zarvalis Theorem**: For an open set `Ω ⊆ Fin m → ℝ` and a
`C^1`, complex-tangential, non-singular map `Φ : (Fin m → ℝ) → EuclideanSpace ℂ (Fin n)` taking
values in the unit sphere `Metric.sphere 0 1`, at every `x ∈ Ω` we have
`Module.finrank ℝ (tangentImage Φ x) = m`, `m + 1 ≤ n`, and `m ≤ n - 1`. -/
theorem finrank_tangentImage_eq_and_le {m n : ℕ} {Ω : Set (Fin m → ℝ)} (hΩ : IsOpen Ω)
    {Φ : (Fin m → ℝ) → EuclideanSpace ℂ (Fin n)} (hΦ : ContDiffOn ℝ 1 Φ Ω)
    (hS : MapsTo Φ Ω (Metric.sphere 0 1)) (hct : IsComplexTangentialOn Φ Ω)
    (hns : IsNonSingularOn Φ Ω) {x : Fin m → ℝ} (hx : x ∈ Ω) :
    Module.finrank ℝ (tangentImage Φ x) = m ∧ m + 1 ≤ n ∧ m ≤ n - 1 := by
  have hfin : Module.finrank ℝ (tangentImage Φ x) = m := hns.finrank_tangentImage_eq hx
  have hnorm : ‖Φ x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hS hx
  have hne : Φ x ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  have hle : m + 1 ≤ n := by
    have h := finrank_tangentImage_add_one_le_of_ne_zero hΩ hΦ hct hx hne
    simpa [hfin, finrank_euclideanSpace_fin] using h
  exact ⟨hfin, hle, by omega⟩

/-- Standalone real dimension bound `m ≤ n - 1` for a `C^1`, complex-tangential, non-singular map
from a nonempty open set `Ω ⊆ Fin m → ℝ` into the unit sphere `Metric.sphere 0 1` in `ℂ^n`. -/
theorem le_sub_one_of_isComplexTangentialOn {m n : ℕ} {Ω : Set (Fin m → ℝ)} (hΩ : IsOpen Ω)
    (hΩne : Ω.Nonempty) {Φ : (Fin m → ℝ) → EuclideanSpace ℂ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hS : MapsTo Φ Ω (Metric.sphere 0 1))
    (hct : IsComplexTangentialOn Φ Ω) (hns : IsNonSingularOn Φ Ω) :
    m ≤ n - 1 := by
  obtain ⟨x, hx⟩ := hΩne
  exact (finrank_tangentImage_eq_and_le hΩ hΦ hS hct hns hx).2.2

end DimensionBound

/-! ### 4. Bridge to `Fin (2 * n) → ℝ` and `RealAlgebraic.IsNashDiffeomorphismOn` -/

section CoordinateBridge

/-- The canonical continuous `ℝ`-linear equivalence `EuclideanSpace ℂ (Fin n) ≃L[ℝ] Fin (2 * n) → ℝ`
interleaving real and imaginary parts via `TauCeti.complexPiEquivRealPi`:
`(z j).re` at index `2 * j` and `(z j).im` at index `2 * j + 1`. -/
noncomputable def euclideanComplexToReal (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃L[ℝ] (Fin (2 * n) → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℂ)).trans (TauCeti.complexPiEquivRealPi n)

/-- Definitional unfolding of `Complex.euclideanComplexToReal`. -/
theorem euclideanComplexToReal_def (n : ℕ) :
    euclideanComplexToReal n =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℂ)).trans
        (TauCeti.complexPiEquivRealPi n) :=
  rfl

/-- Evaluation of `Complex.euclideanComplexToReal` in terms of `TauCeti.complexPiEquivRealPi`. -/
@[simp, grind =]
theorem euclideanComplexToReal_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    euclideanComplexToReal n z = TauCeti.complexPiEquivRealPi n z.ofLp :=
  rfl

/-- Evaluation of the inverse `(Complex.euclideanComplexToReal n).symm`. -/
@[simp, grind =]
theorem euclideanComplexToReal_symm_apply (n : ℕ) (y : Fin (2 * n) → ℝ) :
    (euclideanComplexToReal n).symm y =
      WithLp.toLp 2 ((TauCeti.complexPiEquivRealPi n).symm y) :=
  rfl

/-- Even coordinates of `Complex.euclideanComplexToReal n z` are the real parts `(z j).re`. -/
theorem euclideanComplexToReal_apply_two_mul (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    euclideanComplexToReal n z ⟨2 * j.val, by omega⟩ = (z j).re := by
  simp

/-- Odd coordinates of `Complex.euclideanComplexToReal n z` are the imaginary parts `(z j).im`. -/
theorem euclideanComplexToReal_apply_two_mul_add_one (n : ℕ) (z : EuclideanSpace ℂ (Fin n))
    (j : Fin n) :
    euclideanComplexToReal n z ⟨2 * j.val + 1, by omega⟩ = (z j).im := by
  simp

/-- Squared Euclidean norm on `EuclideanSpace ℂ (Fin n)` expressed in real coordinates
`Complex.euclideanComplexToReal n`. -/
theorem norm_sq_eq_sum_euclideanComplexToReal_sq {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    ‖z‖ ^ 2 = ∑ i : Fin (2 * n), (euclideanComplexToReal n z i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsplit : ∑ i : Fin (2 * n), (euclideanComplexToReal n z i) ^ 2 =
      ∑ j : Fin n, ((euclideanComplexToReal n z ⟨2 * j.val, by omega⟩) ^ 2 +
        (euclideanComplexToReal n z ⟨2 * j.val + 1, by omega⟩) ^ 2) := by
    let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
      { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ two_pos⟩)
        left_inv := fun ⟨j, r⟩ ↦ by ext <;> dsimp <;> omega
        right_inv := fun i ↦ by ext; dsimp; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    rfl
  rw [hsplit]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [euclideanComplexToReal_apply_two_mul, euclideanComplexToReal_apply_two_mul_add_one,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Unit sphere membership in `EuclideanSpace ℂ (Fin n)` expressed via
`Complex.euclideanComplexToReal n`. -/
theorem mem_sphere_zero_one_iff_euclideanComplexToReal {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↔
      ∑ i : Fin (2 * n), (euclideanComplexToReal n z i) ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg z) zero_le_one, one_pow,
    norm_sq_eq_sum_euclideanComplexToReal_sq]

/-- Unit sphere membership for `(Complex.euclideanComplexToReal n).symm y`. -/
theorem symm_mem_sphere_zero_one_iff {n : ℕ} {y : Fin (2 * n) → ℝ} :
    (euclideanComplexToReal n).symm y ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↔
      ∑ i : Fin (2 * n), (y i) ^ 2 = 1 := by
  rw [mem_sphere_zero_one_iff_euclideanComplexToReal, ContinuousLinearEquiv.apply_symm_apply]

/-- Composing a Nash diffeomorphism `φ : (Fin m → ℝ) → (Fin (2 * n) → ℝ)` on an open domain `U`
with `(Complex.euclideanComplexToReal n).symm` produces a real-analytic map into
`EuclideanSpace ℂ (Fin n)`. -/
theorem analyticOnNhd_comp_euclideanComplexToReal_symm_of_isNashDiffeomorphismOn
    {m n d' : ℕ} {φ : (Fin m → ℝ) → (Fin (2 * n) → ℝ)} {U : Set (Fin m → ℝ)}
    {T : Set (Fin (2 * n) → ℝ)} (hφ : RealAlgebraic.IsNashDiffeomorphismOn m d' φ U T)
    (hU : IsOpen U) :
    AnalyticOnNhd ℝ ((euclideanComplexToReal n).symm ∘ φ) U := fun x hx ↦
  ((euclideanComplexToReal n).symm.toContinuousLinearMap.analyticAt _).comp
    (hφ.analyticOnNhd_of_isOpen hU x hx)

/-- Composing a Nash diffeomorphism `φ : (Fin m → ℝ) → (Fin (2 * n) → ℝ)` on an open domain `U`
with `(Complex.euclideanComplexToReal n).symm` produces a `ContDiffOn ℝ k` map into
`EuclideanSpace ℂ (Fin n)` for every smoothness order `k`. -/
theorem contDiffOn_comp_euclideanComplexToReal_symm_of_isNashDiffeomorphismOn
    {m n d' : ℕ} {φ : (Fin m → ℝ) → (Fin (2 * n) → ℝ)} {U : Set (Fin m → ℝ)}
    {T : Set (Fin (2 * n) → ℝ)} (hφ : RealAlgebraic.IsNashDiffeomorphismOn m d' φ U T)
    (hU : IsOpen U) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k ((euclideanComplexToReal n).symm ∘ φ) U :=
  ((euclideanComplexToReal n).symm.toContinuousLinearMap.contDiff.of_le le_top).comp_contDiffOn
    (hφ.contDiffOn_of_isOpen hU)

/-- Composing a Nash diffeomorphism `φ : (Fin m → ℝ) → (Fin (2 * n) → ℝ)` on an open domain `U`
with `(Complex.euclideanComplexToReal n).symm` produces a `C^1` map into
`EuclideanSpace ℂ (Fin n)`. -/
theorem contDiffOn_one_comp_euclideanComplexToReal_symm_of_isNashDiffeomorphismOn
    {m n d' : ℕ} {φ : (Fin m → ℝ) → (Fin (2 * n) → ℝ)} {U : Set (Fin m → ℝ)}
    {T : Set (Fin (2 * n) → ℝ)} (hφ : RealAlgebraic.IsNashDiffeomorphismOn m d' φ U T)
    (hU : IsOpen U) :
    ContDiffOn ℝ 1 ((euclideanComplexToReal n).symm ∘ φ) U :=
  contDiffOn_comp_euclideanComplexToReal_symm_of_isNashDiffeomorphismOn hφ hU

/-- Composing a Nash diffeomorphism `φ : (Fin m → ℝ) → (Fin (2 * n) → ℝ)` on an open domain `U`
with `(Complex.euclideanComplexToReal n).symm` preserves non-singularity. -/
theorem isNonSingularOn_comp_euclideanComplexToReal_symm_of_isNashDiffeomorphismOn
    {m n d' : ℕ} {φ : (Fin m → ℝ) → (Fin (2 * n) → ℝ)} {U : Set (Fin m → ℝ)}
    {T : Set (Fin (2 * n) → ℝ)} (hφ : RealAlgebraic.IsNashDiffeomorphismOn m d' φ U T)
    (hU : IsOpen U) :
    IsNonSingularOn ((euclideanComplexToReal n).symm ∘ φ) U := by
  rw [isNonSingularOn_comp_continuousLinearEquiv]
  exact fun x hx ↦ hφ.injective_fderiv_of_isOpen hU hx

/-- Specialization to `RealAlgebraic.openCube m`: any Nash diffeomorphism
`φ : (Fin m → ℝ) → (Fin (2 * n) → ℝ)` from `RealAlgebraic.openCube m` onto `T` whose lift
`(Complex.euclideanComplexToReal n).symm ∘ φ` maps into `Metric.sphere 0 1` and is
complex-tangential on `RealAlgebraic.openCube m` satisfies `m ≤ n - 1`. -/
theorem le_sub_one_of_isComplexTangentialOn_isNashDiffeomorphismOn_openCube
    {m n d' : ℕ} {φ : (Fin m → ℝ) → (Fin (2 * n) → ℝ)} {T : Set (Fin (2 * n) → ℝ)}
    (hφ : RealAlgebraic.IsNashDiffeomorphismOn m d' φ (RealAlgebraic.openCube m) T)
    (hS : MapsTo ((euclideanComplexToReal n).symm ∘ φ)
      (RealAlgebraic.openCube m) (Metric.sphere 0 1))
    (hct : IsComplexTangentialOn ((euclideanComplexToReal n).symm ∘ φ) (RealAlgebraic.openCube m)) :
    m ≤ n - 1 :=
  le_sub_one_of_isComplexTangentialOn (RealAlgebraic.isOpen_openCube m)
    (RealAlgebraic.openCube_nonempty m)
    (contDiffOn_one_comp_euclideanComplexToReal_symm_of_isNashDiffeomorphismOn hφ
      (RealAlgebraic.isOpen_openCube m))
    hS hct
    (isNonSingularOn_comp_euclideanComplexToReal_symm_of_isNashDiffeomorphismOn hφ
      (RealAlgebraic.isOpen_openCube m))

end CoordinateBridge

/-! ### 5. Non-Vacuity and Negative Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Positive witness map `t ↦ (cos t, sin t)` from `Fin 1 → ℝ` into `EuclideanSpace ℂ (Fin 2)`:
`C^∞`, non-singular, taking values on the unit sphere `S₂`, and complex-tangential. -/
noncomputable def realCircleMap (x : Fin 1 → ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(Real.cos (x 0) : ℂ), (Real.sin (x 0) : ℂ)]

/-- Positive witness curve `t ↦ (cos t, sin t)` in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def realCircleCurve (t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(Real.cos t : ℂ), (Real.sin t : ℂ)]

/-- Negative witness map `t ↦ (e^{it}, 0)` from `Fin 1 → ℝ` into `EuclideanSpace ℂ (Fin 2)`:
`C^∞`, non-singular, taking values on the unit sphere `S₂`, and NOT complex-tangential. -/
noncomputable def complexCircleMap (x : Fin 1 → ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[Complex.exp (Complex.I * (x 0 : ℂ)), 0]

/-- Negative witness curve `t ↦ (e^{it}, 0)` in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def complexCircleCurve (t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[Complex.exp (Complex.I * (t : ℂ)), 0]

private lemma norm_toLp_two_finTwo (a b : ℂ) :
    ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma inner_toLp_two_finTwo (a₁ b₁ a₂ b₂ : ℂ) :
    inner ℂ (WithLp.toLp 2 ![a₁, b₁]) (WithLp.toLp 2 ![a₂, b₂]) =
      star a₁ * a₂ + star b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, starRingEnd_apply]
  change a₂ * star a₁ + b₂ * star b₁ = star a₁ * a₂ + star b₁ * b₂
  ring

/-- `Complex.realCircleMap` maps all of `Fin 1 → ℝ` into `Metric.sphere 0 1`. -/
theorem mapsTo_realCircleMap_sphere :
    MapsTo realCircleMap univ (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
  intro x _
  rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    realCircleMap, norm_toLp_two_finTwo, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]

/-- `Complex.realCircleMap` is globally smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_realCircleMap : ContDiff ℝ ⊤ realCircleMap := by
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have h0 : ContDiff ℝ ⊤ (fun x : Fin 1 → ℝ ↦ (Real.cos (x 0) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp proj0.contDiff)
  have h1 : ContDiff ℝ ⊤ (fun x : Fin 1 → ℝ ↦ (Real.sin (x 0) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp proj0.contDiff)
  change ContDiff ℝ ⊤
    (fun x : Fin 1 → ℝ ↦ WithLp.toLp 2 ![(Real.cos (x 0) : ℂ), (Real.sin (x 0) : ℂ)])
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact h0
  · exact h1

private lemma hasDerivAt_realCircleCurve (t : ℝ) :
    HasDerivAt realCircleCurve !₂[(-Real.sin t : ℂ), (Real.cos t : ℂ)] t := by
  have hc : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) (-Real.sin t : ℂ) t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
  have hs : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) (Real.cos t : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
  have hpi : HasDerivAt (fun s : ℝ ↦ ![(Real.cos s : ℂ), (Real.sin s : ℂ)])
      ![(-Real.sin t : ℂ), (Real.cos t : ℂ)] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> assumption
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.hasFDerivAt).comp_hasDerivAt
    t hpi

private lemma hasFDerivAt_realCircleMap (x : Fin 1 → ℝ) :
    HasFDerivAt realCircleMap
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).smulRight
        !₂[(-Real.sin (x 0) : ℂ), (Real.cos (x 0) : ℂ)]) x := by
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have hcomp := (hasDerivAt_realCircleCurve (x 0)).hasFDerivAt.comp x proj0.hasFDerivAt
  change HasFDerivAt (realCircleCurve ∘ ⇑proj0) _ x
  convert hcomp using 1
  ext h
  simp [proj0]

/-- `Complex.realCircleMap` is non-singular everywhere on `Fin 1 → ℝ`. -/
theorem isNonSingularOn_realCircleMap : IsNonSingularOn realCircleMap univ := by
  intro x _ h₁ h₂ hEq
  rw [(hasFDerivAt_realCircleMap x).fderiv] at hEq
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply] at hEq
  have hne : !₂[(-Real.sin (x 0) : ℂ), (Real.cos (x 0) : ℂ)] ≠ 0 := by
    intro hz
    have hnorm := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z‖ ^ 2) hz
    rw [norm_toLp_two_finTwo, norm_zero, zero_pow two_ne_zero, norm_neg, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.sin_sq_add_cos_sq] at hnorm
    norm_num at hnorm
  have hh0 : h₁ 0 = h₂ 0 := smul_left_injective ℝ hne hEq
  ext i
  rw [Fin.fin_one_eq_zero i]
  exact hh0

/-- `Complex.realCircleMap` is complex-tangential everywhere on `Fin 1 → ℝ`. -/
theorem isComplexTangentialOn_realCircleMap : IsComplexTangentialOn realCircleMap univ := by
  intro x _ h
  rw [(hasFDerivAt_realCircleMap x).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    inner_smul_right_eq_smul]
  have h0 : inner ℂ (realCircleMap x) !₂[(-Real.sin (x 0) : ℂ), (Real.cos (x 0) : ℂ)] = 0 := by
    rw [realCircleMap, inner_toLp_two_finTwo]
    simp only [star_def, Complex.conj_ofReal]
    ring
  rw [h0, smul_zero]

/-- `Complex.realCircleCurve` is complex-tangential on `univ`. -/
theorem isComplexTangentialCurveOn_realCircleCurve :
    IsComplexTangentialCurveOn realCircleCurve univ := by
  rw [isComplexTangentialCurveOn_iff_deriv_of_isOpen isOpen_univ]
  intro t _
  rw [(hasDerivAt_realCircleCurve t).deriv, realCircleCurve, inner_toLp_two_finTwo]
  simp only [star_def, Complex.conj_ofReal]
  ring

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: there exists a smooth, non-singular,
complex-tangential map `Φ : (Fin 1 → ℝ) → EuclideanSpace ℂ (Fin 2)` into `Metric.sphere 0 1`
(illustrating the sharp bound `1 ≤ 2 - 1`). -/
theorem exists_isComplexTangentialOn_isNonSingularOn_sphere :
    ∃ Φ : (Fin 1 → ℝ) → EuclideanSpace ℂ (Fin 2),
      ContDiffOn ℝ 1 Φ univ ∧ MapsTo Φ univ (Metric.sphere 0 1) ∧
        IsComplexTangentialOn Φ univ ∧ IsNonSingularOn Φ univ :=
  ⟨realCircleMap, (contDiff_realCircleMap.of_le le_top).contDiffOn,
    mapsTo_realCircleMap_sphere, isComplexTangentialOn_realCircleMap,
    isNonSingularOn_realCircleMap⟩

/-- `Complex.complexCircleMap` maps all of `Fin 1 → ℝ` into `Metric.sphere 0 1`. -/
theorem mapsTo_complexCircleMap_sphere :
    MapsTo complexCircleMap univ (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
  intro x _
  rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    complexCircleMap, norm_toLp_two_finTwo]
  have hnorm : ‖Complex.exp (Complex.I * (x 0 : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I (x 0)
  simp [hnorm]

/-- `Complex.complexCircleMap` is globally smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_complexCircleMap : ContDiff ℝ ⊤ complexCircleMap := by
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have h0 : ContDiff ℝ ⊤ (fun x : Fin 1 → ℝ ↦ Complex.exp (Complex.I * (x 0 : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp proj0.contDiff)).cexp
  have h1 : ContDiff ℝ ⊤ (fun _ : Fin 1 → ℝ ↦ (0 : ℂ)) := contDiff_const
  change ContDiff ℝ ⊤
    (fun x : Fin 1 → ℝ ↦ WithLp.toLp 2 ![Complex.exp (Complex.I * (x 0 : ℂ)), (0 : ℂ)])
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact h0
  · exact h1

private lemma hasDerivAt_complexCircleCurve (t : ℝ) :
    HasDerivAt complexCircleCurve !₂[Complex.I * Complex.exp (Complex.I * (t : ℂ)), 0] t := by
  have hin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul
      Complex.I
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    rw [mul_comm Complex.I]
    exact (Complex.hasDerivAt_exp _).comp t hin
  have hpi : HasDerivAt (fun s : ℝ ↦ ![Complex.exp (Complex.I * (s : ℂ)), (0 : ℂ)])
      ![Complex.I * Complex.exp (Complex.I * (t : ℂ)), (0 : ℂ)] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hexp
    · exact hasDerivAt_const _ _
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.hasFDerivAt).comp_hasDerivAt
    t hpi

private lemma hasFDerivAt_complexCircleMap (x : Fin 1 → ℝ) :
    HasFDerivAt complexCircleMap
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).smulRight
        !₂[Complex.I * Complex.exp (Complex.I * (x 0 : ℂ)), 0]) x := by
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have hcomp := (hasDerivAt_complexCircleCurve (x 0)).hasFDerivAt.comp x proj0.hasFDerivAt
  change HasFDerivAt (complexCircleCurve ∘ ⇑proj0) _ x
  convert hcomp using 1
  ext h
  simp [proj0]

/-- `Complex.complexCircleMap` is non-singular everywhere on `Fin 1 → ℝ`. -/
theorem isNonSingularOn_complexCircleMap : IsNonSingularOn complexCircleMap univ := by
  intro x _ h₁ h₂ hEq
  rw [(hasFDerivAt_complexCircleMap x).fderiv] at hEq
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply] at hEq
  have hne : !₂[Complex.I * Complex.exp (Complex.I * (x 0 : ℂ)), 0] ≠ 0 := by
    intro hz
    have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) hz
    simp [Complex.I_ne_zero, Complex.exp_ne_zero] at h0
  have hh0 : h₁ 0 = h₂ 0 := smul_left_injective ℝ hne hEq
  ext i
  rw [Fin.fin_one_eq_zero i]
  exact hh0

/-- `Complex.complexCircleMap` is NOT complex-tangential on any nonempty subset `Ω` (in
particular, not on `univ`). -/
theorem not_isComplexTangentialOn_complexCircleMap {Ω : Set (Fin 1 → ℝ)} (hΩ : Ω.Nonempty) :
    ¬ IsComplexTangentialOn complexCircleMap Ω := by
  obtain ⟨x, hx⟩ := hΩ
  intro hct
  have h0 := hct x hx (fun _ ↦ 1)
  rw [(hasFDerivAt_complexCircleMap x).fderiv] at h0
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, one_smul] at h0
  rw [complexCircleMap, inner_toLp_two_finTwo] at h0
  have hnorm : star (Complex.exp (Complex.I * (x 0 : ℂ))) *
      (Complex.I * Complex.exp (Complex.I * (x 0 : ℂ))) = Complex.I := by
    have hmul : star (Complex.exp (Complex.I * (x 0 : ℂ))) *
        Complex.exp (Complex.I * (x 0 : ℂ)) = 1 := by
      rw [star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, mul_comm,
        Complex.norm_exp_ofReal_mul_I]
      norm_num
    calc
      star (Complex.exp (Complex.I * (x 0 : ℂ))) * (Complex.I * Complex.exp (Complex.I * (x 0 : ℂ)))
          = Complex.I * (star (Complex.exp (Complex.I * (x 0 : ℂ))) *
              Complex.exp (Complex.I * (x 0 : ℂ))) := by ring
      _ = Complex.I * 1 := by rw [hmul]
      _ = Complex.I := mul_one _
  simp only [star_zero, zero_mul, add_zero, hnorm] at h0
  exact Complex.I_ne_zero h0

/-- `Complex.complexCircleCurve` is NOT complex-tangential on `univ`. -/
theorem not_isComplexTangentialCurveOn_complexCircleCurve :
    ¬ IsComplexTangentialCurveOn complexCircleCurve univ := by
  rw [isComplexTangentialCurveOn_iff_deriv_of_isOpen isOpen_univ]
  intro hct
  have h0 := hct 0 (mem_univ 0)
  rw [(hasDerivAt_complexCircleCurve 0).deriv, complexCircleCurve] at h0
  simp [inner_toLp_two_finTwo] at h0

/-- Non-tautology witness on `EuclideanSpace ℂ (Fin 2)`: there exists a smooth, non-singular map
into `Metric.sphere 0 1` that is NOT complex-tangential. -/
theorem exists_not_isComplexTangentialOn_isNonSingularOn_sphere :
    ∃ Φ : (Fin 1 → ℝ) → EuclideanSpace ℂ (Fin 2),
      ContDiffOn ℝ 1 Φ univ ∧ MapsTo Φ univ (Metric.sphere 0 1) ∧
        ¬ IsComplexTangentialOn Φ univ ∧ IsNonSingularOn Φ univ :=
  ⟨complexCircleMap, (contDiff_complexCircleMap.of_le le_top).contDiffOn,
    mapsTo_complexCircleMap_sphere, not_isComplexTangentialOn_complexCircleMap univ_nonempty,
    isNonSingularOn_complexCircleMap⟩

end Witnesses

end Complex
