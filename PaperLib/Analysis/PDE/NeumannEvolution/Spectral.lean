module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainLipschitz
public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Rellich–Kondrachov Compactness and Spectral Decomposition of the Neumann Laplacian

For any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), this module establishes global
Rellich–Kondrachov compactness of the Sobolev embedding `W^{1,2}(Ω) ↪ L²(Ω)`, compactness of
closures of `W^{1,2}`-bounded sets in `L²(Ω)`, and the countable orthonormal eigenbasis of the
homogeneous Neumann Laplacian on `L²(Ω)` together with its induced orthonormal Hilbert basis of
`W^{1,2}(Ω)` and Parseval gradient identities.

## Main declarations

* `TauCeti.PDE.denseRange_valueL_two`: `W1p.value` (`p = 2`) has dense range in `L²(Ω)` for every
  open subset `Ω` of a finite-dimensional real inner product space.
* `TauCeti.PDE.inner_w1p_eq_neumannForm_one`: the Hilbert inner product on `W^{1,2}(Ω)` equals the
  unit-shifted Neumann form `neumannForm Ω 1`.
* `TauCeti.PDE.isCompactOperator_valueL_of_isSmoothBoundedDomain`: global Rellich–Kondrachov
  compactness of `W1p.value : W^{1,2}(Ω) →L[ℝ] L²(Ω)` on any smooth bounded domain (`N ≥ 1`).
* `TauCeti.PDE.isCompact_closure_value_image_of_isBounded`: bounded subsets of `W^{1,2}(Ω)` have
  compact closure in `L²(Ω)`.
* `TauCeti.PDE.hilbertBasisW1pOfNeumannEigenbasis`: the rescaled eigenfunctions
  `(1 + μ_i)^{-1/2} e_i` form an orthonormal `HilbertBasis` of `W^{1,2}(Ω)`.
* `TauCeti.PDE.hasSum_mul_inner_mul_inner_gradient` and
  `TauCeti.PDE.hasSum_mul_inner_sq_norm_gradient_sq`: spectral Parseval identities for
  `⟪∇u, ∇v⟫_{L²}` and `‖∇u‖_{L²}²`.
* `TauCeti.PDE.exists_neumannEigenbasis_of_isSmoothBoundedDomain`: existence of a countable
  orthonormal eigenbasis of the homogeneous Neumann Laplacian on `L²(Ω)` with nonnegative
  eigenvalues and `W^{1,2}` Parseval identities.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Density and Hilbert inner product of `W^{1,2}(Ω)` -/

section GeneralOpen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For every open set `Ω` in a finite-dimensional real inner product space, the value inclusion
`W^{1,2}(Ω) →L[ℝ] L²(Ω)` has dense range. -/
theorem denseRange_valueL_two (Ω : Opens E) :
    DenseRange (W1p.value (mu := volume) (Omega := Ω) (p := 2)) := by
  refine (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).mono ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨(w : W1p volume Ω 2), by rw [W1p0.valueL_apply]⟩

/-- The Hilbert inner product on `W^{1,2}(Ω)` equals the unit-shifted Neumann form
`neumannForm Ω 1 u v = ⟪∇u, ∇v⟫_{L²} + ⟪u, v⟫_{L²}`. -/
theorem inner_w1p_eq_neumannForm_one (Ω : Opens E) (u v : W1p volume Ω 2) :
    ⟪u, v⟫_ℝ = neumannForm Ω 1 u v := by
  rw [W1p.inner_eq_inner_value_add_inner_gradient, neumannForm_apply, one_mul, add_comm]

end GeneralOpen

/-! ### Global Rellich–Kondrachov compactness on smooth bounded domains -/

section RellichKondrachov

variable {N : ℕ}

/-- **Global Rellich–Kondrachov compactness.** On any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`),
the Sobolev value embedding `W1p.value : W^{1,2}(Ω) →L[ℝ] L²(Ω)` is a compact linear operator. -/
theorem isCompactOperator_valueL_of_isSmoothBoundedDomain (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) := by
  obtain ⟨E, hE⟩ := exists_extensionL_of_isSmoothBoundedDomain hN hΩ
  have hloc : IsCompactOperator
      ((W1p.value (mu := volume) (Omega := Ω) (p := 2)).comp
        (W1p.restrictL (le_top : Ω ≤ ⊤))) :=
    W1p.isCompactOperator_value_restrictL hΩ.isCompact_closure (subset_univ _)
  have hfac : W1p.value (mu := volume) (Omega := Ω) (p := 2) =
      ((W1p.value (mu := volume) (Omega := Ω) (p := 2)).comp
        (W1p.restrictL (le_top : Ω ≤ ⊤))).comp E := by
    rw [ContinuousLinearMap.comp_assoc, hE, ContinuousLinearMap.comp_id]
  rw [hfac]
  exact hloc.comp_clm E

/-- Every `W^{1,2}(Ω)`-bounded set on a smooth bounded domain (`N ≥ 1`) has compact closure in
`L²(Ω)`. -/
theorem isCompact_closure_value_image_of_isBounded (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {S : Set (W1p volume Ω 2)} (hS : Bornology.IsBounded S) :
    IsCompact (closure (W1p.value '' S)) :=
  (isCompactOperator_valueL_of_isSmoothBoundedDomain hN hΩ).isCompact_closure_image_of_bounded hS

end RellichKondrachov

/-! ### Induced `W^{1,2}(Ω)` Hilbert basis and Parseval gradient identities -/

section SpectralBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma orthonormal_rescaled_eigenbasis {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ) :
    Orthonormal ℝ (fun i ↦ (Real.sqrt (1 + μ i))⁻¹ • e i) := by
  have hpos : ∀ i, 0 < 1 + μ i := fun i ↦ by linarith [hμ i]
  have hsqpos : ∀ i, 0 < Real.sqrt (1 + μ i) := fun i ↦ Real.sqrt_pos.mpr (hpos i)
  have hinner_e : ∀ i (v : W1p volume Ω 2),
      ⟪e i, v⟫_ℝ = (1 + μ i) * ⟪b i, W1p.value v⟫_ℝ := fun i v ↦ by
    rw [inner_w1p_eq_neumannForm_one, neumannForm_apply, one_mul, he_eig i v, he_val i]
    ring
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hnorm_sq : ‖(Real.sqrt (1 + μ i))⁻¹ • e i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
        hinner_e i (e i), he_val i, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      have hsq : Real.sqrt (1 + μ i) ^ 2 = 1 + μ i := Real.sq_sqrt (hpos i).le
      field_simp [(hsqpos i).ne']
      exact hsq.symm
    nlinarith [norm_nonneg ((Real.sqrt (1 + μ i))⁻¹ • e i)]
  · simp only [real_inner_smul_left, real_inner_smul_right, hinner_e i (e j), he_val j,
      b.orthonormal.2 hij, mul_zero]

private lemma top_le_span_rescaled_eigenbasis {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ) :
    ⊤ ≤ (Submodule.span ℝ (Set.range fun i ↦
      (Real.sqrt (1 + μ i))⁻¹ • e i)).topologicalClosure := by
  have hpos : ∀ i, 0 < 1 + μ i := fun i ↦ by linarith [hμ i]
  have hsqpos : ∀ i, 0 < Real.sqrt (1 + μ i) := fun i ↦ Real.sqrt_pos.mpr (hpos i)
  have hinner_e : ∀ i (v : W1p volume Ω 2),
      ⟪e i, v⟫_ℝ = (1 + μ i) * ⟪b i, W1p.value v⟫_ℝ := fun i v ↦ by
    rw [inner_w1p_eq_neumannForm_one, neumannForm_apply, one_mul, he_eig i v, he_val i]
    ring
  suffices h : (Submodule.span ℝ (Set.range fun i ↦
      (Real.sqrt (1 + μ i))⁻¹ • e i)).topologicalClosure = ⊤ from h.ge
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro w hw
  have hb0 : ∀ i, ⟪b i, W1p.value w⟫_ℝ = 0 := fun i ↦ by
    have hfw : ⟪(Real.sqrt (1 + μ i))⁻¹ • e i, w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ w).mp hw _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [real_inner_smul_left, hinner_e i w] at hfw
    have hne : (Real.sqrt (1 + μ i))⁻¹ * (1 + μ i) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hsqpos i).ne') (hpos i).ne'
    exact (mul_eq_zero.mp (by rwa [← mul_assoc] at hfw)).resolve_left hne
  have hval0 : W1p.value w = 0 := by
    apply b.repr.injective
    ext i
    rw [map_zero, FunLike.coe_zero, Pi.zero_apply, b.repr_apply_apply, hb0 i]
  exact W1p.ext_value (by simpa using hval0)

/-- Given an orthonormal `L²(Ω)` eigenbasis `b` with `W^{1,2}(Ω)` lifts `e` and nonnegative
Neumann eigenvalues `μ`, the rescaled eigenfunctions `(1 + μ_i)^{-1/2} e_i` form an orthonormal
`HilbertBasis` of `W^{1,2}(Ω)`. -/
def hilbertBasisW1pOfNeumannEigenbasis {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ) :
    HilbertBasis ι ℝ (W1p volume Ω 2) :=
  HilbertBasis.mk
    (orthonormal_rescaled_eigenbasis Ω b e μ hμ he_val he_eig)
    (top_le_span_rescaled_eigenbasis Ω b e μ hμ he_val he_eig)

/-- Evaluation of `hilbertBasisW1pOfNeumannEigenbasis` on index `i`. -/
@[simp]
theorem hilbertBasisW1pOfNeumannEigenbasis_apply {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ)
    (i : ι) :
    hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig i =
      (Real.sqrt (1 + μ i))⁻¹ • e i := by
  rw [hilbertBasisW1pOfNeumannEigenbasis, HilbertBasis.coe_mk]

/-- Coefficient formula for `hilbertBasisW1pOfNeumannEigenbasis`:
`f.repr u i = √(1 + μ_i) * ⟪W1p.value u, b i⟫_ℝ`. -/
@[simp]
theorem hilbertBasisW1pOfNeumannEigenbasis_repr_apply {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ)
    (u : W1p volume Ω 2) (i : ι) :
    (hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig).repr u i =
      Real.sqrt (1 + μ i) * ⟪W1p.value u, b i⟫_ℝ := by
  have hpos : 0 < 1 + μ i := by linarith [hμ i]
  have hsqpos : 0 < Real.sqrt (1 + μ i) := Real.sqrt_pos.mpr hpos
  rw [HilbertBasis.repr_apply_apply, hilbertBasisW1pOfNeumannEigenbasis_apply,
    real_inner_smul_left, inner_w1p_eq_neumannForm_one, neumannForm_apply, one_mul,
    he_eig i u, he_val i, real_inner_comm (b i) (W1p.value u)]
  have hsq : Real.sqrt (1 + μ i) ^ 2 = 1 + μ i := Real.sq_sqrt hpos.le
  field_simp [hsqpos.ne']
  rw [hsq]
  ring

/-- **Bilinear Parseval gradient identity** for a Neumann eigenbasis:
`∑' i, μ_i * ⟪u, b_i⟫ * ⟪v, b_i⟫ = ⟪∇u, ∇v⟫_{L²}`. -/
theorem hasSum_mul_inner_mul_inner_gradient {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ)
    (u v : W1p volume Ω 2) :
    HasSum (fun i ↦ μ i * ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ)
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  let f := hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig
  have hf := f.hasSum_inner_mul_inner u v
  have hb := b.hasSum_inner_mul_inner (W1p.value u) (W1p.value v)
  have hsub := hf.sub hb
  have hval_sum : ⟪u, v⟫_ℝ - ⟪W1p.value u, W1p.value v⟫_ℝ =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
    rw [inner_w1p_eq_neumannForm_one, neumannForm_apply, one_mul]; ring
  rw [hval_sum] at hsub
  refine hsub.congr_fun fun i ↦ ?_
  have hfu : ⟪u, f i⟫_ℝ = Real.sqrt (1 + μ i) * ⟪W1p.value u, b i⟫_ℝ := by
    rw [real_inner_comm, ← HilbertBasis.repr_apply_apply]
    exact hilbertBasisW1pOfNeumannEigenbasis_repr_apply Ω b e μ hμ he_val he_eig u i
  have hfv : ⟪f i, v⟫_ℝ = Real.sqrt (1 + μ i) * ⟪W1p.value v, b i⟫_ℝ := by
    rw [← HilbertBasis.repr_apply_apply]
    exact hilbertBasisW1pOfNeumannEigenbasis_repr_apply Ω b e μ hμ he_val he_eig v i
  have hcomm : ⟪b i, W1p.value v⟫_ℝ = ⟪W1p.value v, b i⟫_ℝ := real_inner_comm _ _
  have hsq : Real.sqrt (1 + μ i) * Real.sqrt (1 + μ i) = 1 + μ i :=
    Real.mul_self_sqrt (by linarith [hμ i])
  symm
  rw [hfu, hfv, hcomm]
  calc Real.sqrt (1 + μ i) * ⟪W1p.value u, b i⟫_ℝ * (Real.sqrt (1 + μ i) * ⟪W1p.value v, b i⟫_ℝ) -
        ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ
      = (Real.sqrt (1 + μ i) * Real.sqrt (1 + μ i)) * ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ -
        ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ := by ring
    _ = (1 + μ i) * ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ -
        ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ := by rw [hsq]
    _ = μ i * ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ := by ring

/-- **Quadratic Parseval gradient identity** for a Neumann eigenbasis:
`HasSum (fun i ↦ μ_i * ⟪u, b_i⟫²) ‖∇u‖_{L²}²`. -/
theorem hasSum_mul_inner_sq_norm_gradient_sq {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ)
    (u : W1p volume Ω 2) :
    HasSum (fun i ↦ μ i * ⟪W1p.value u, b i⟫_ℝ ^ 2) (‖W1p.gradient u‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  exact (hasSum_mul_inner_mul_inner_gradient Ω b e μ hμ he_val he_eig u u).congr_fun fun i ↦ by
    ring

/-- **Series form of the Parseval gradient identity**:
`‖∇u‖_{L²}² = ∑' i, μ_i * ⟪u, b_i⟫²`. -/
theorem tsum_mul_inner_sq_eq_norm_gradient_sq {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ)
    (u : W1p volume Ω 2) :
    ∑' i, μ i * ⟪W1p.value u, b i⟫_ℝ ^ 2 = ‖W1p.gradient u‖ ^ 2 :=
  (hasSum_mul_inner_sq_norm_gradient_sq Ω b e μ hμ he_val he_eig u).tsum_eq

end SpectralBasis

/-! ### Existence of a countable Neumann eigenbasis on smooth bounded domains -/

section EigenbasisExistence

/-- **Existence of a countable orthonormal Neumann eigenbasis.** On any smooth bounded domain
`Ω ⊂ ℝ^N` (`N ≥ 1`), there exist a countable index type `ι`, an orthonormal `HilbertBasis`
`b` of `L²(Ω)`, eigenfunctions `e : ι → W^{1,2}(Ω)`, and nonnegative eigenvalues `μ : ι → ℝ`
such that `W1p.value (e i) = b i`, `⟪∇(e i), ∇v⟫ = μ_i ⟪e i, v⟫` for all `v ∈ W^{1,2}(Ω)`,
and the bilinear and quadratic Parseval gradient identities hold on `W^{1,2}(Ω)`. -/
theorem exists_neumannEigenbasis_of_isSmoothBoundedDomain {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ (ι : Type) (_ : Countable ι)
      (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
      (e : ι → W1p volume Ω 2) (μ : ι → ℝ),
      (∀ i, 0 ≤ μ i) ∧
      (∀ i, W1p.value (e i) = b i) ∧
      (∀ i (v : W1p volume Ω 2),
        ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ) ∧
      (∀ u : W1p volume Ω 2,
        HasSum (fun i ↦ μ i * ⟪W1p.value u, b i⟫_ℝ ^ 2) (‖W1p.gradient u‖ ^ 2)) ∧
      (∀ u v : W1p volume Ω 2,
        HasSum (fun i ↦ μ i * ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ)
          ⟪W1p.gradient u, W1p.gradient v⟫_ℝ) := by
  have hcoerc := isCoercive_neumannForm Ω one_pos
  have hcomp := isCompactOperator_valueL_of_isSmoothBoundedDomain hN hΩ
  have hdense := denseRange_valueL_two Ω
  have hsymm := neumannForm_symm Ω 1
  obtain ⟨s, b, κ, e, hb, hκ_pos, _, he_val, he_eig, _⟩ :=
    hcoerc.exists_hilbertBasis_forall_apply_eq_smul_inner hcomp hdense hsymm
  have hval_b : ∀ i : s, W1p.value (e i) = b i := fun i ↦ by
    have hbi : b i = (i : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :=
      congrFun hb i
    rw [hbi]
    exact he_val i
  have he_neumann : ∀ (i : s) (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = (κ i - 1) * ⟪W1p.value (e i), W1p.value v⟫_ℝ := by
    intro i v
    have h := he_eig i v
    rw [neumannForm_apply, one_mul] at h
    linarith
  have hμ_nonneg : ∀ i : s, 0 ≤ κ i - 1 := fun i ↦ by
    have hdiag := he_neumann i (e i)
    rw [real_inner_self_eq_norm_sq, hval_b i, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
      one_pow, mul_one] at hdiag
    nlinarith [sq_nonneg ‖W1p.gradient (e i)‖]
  have hcount : Countable s := by
    have huniv : (Set.univ : Set s) = ⋃ n : ℕ, {i : s | κ i ≤ (n + 1 : ℝ)} := by
      ext i
      simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_ge (κ i)
      exact ⟨n, by linarith⟩
    refine countable_univ_iff.mp ?_
    rw [huniv]
    exact Set.countable_iUnion fun n ↦
      (hcoerc.finite_setOf_le_of_orthonormal hcomp b.orthonormal hκ_pos hval_b he_eig _).countable
  exact ⟨s, hcount, b, e, fun i ↦ κ i - 1, hμ_nonneg, hval_b, he_neumann,
    fun u ↦ hasSum_mul_inner_sq_norm_gradient_sq Ω b e (fun i ↦ κ i - 1) hμ_nonneg hval_b
      he_neumann u,
    fun u v ↦ hasSum_mul_inner_mul_inner_gradient Ω b e (fun i ↦ κ i - 1) hμ_nonneg hval_b
      he_neumann u v⟩

/-- Any Hilbert space admitting a countable `HilbertBasis` is separable. -/
theorem separableSpace_of_hilbertBasis {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) : TopologicalSpace.SeparableSpace H :=
  b.separableSpace_iff_countable.mpr ‹Countable ι›

/-- On any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), `L²(Ω)` is a separable Hilbert space. -/
theorem separableSpace_lp_two_of_isSmoothBoundedDomain {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    TopologicalSpace.SeparableSpace
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) := by
  have _ := hN
  have _ := hΩ
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  infer_instance

end EigenbasisExistence

end TauCeti.PDE
