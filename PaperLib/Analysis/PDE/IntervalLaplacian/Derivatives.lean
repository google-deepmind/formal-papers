module

public import PaperLib.Analysis.PDE.IntervalLaplacian.Spectrum
public import PaperLib.Analysis.UnboundedOperator.SpectralInterpolation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Spatial Derivatives and Intertwining Identities for 1D Laplacians

First-order spatial derivative operators and fractional-order intertwining identities for the
self-adjoint Dirichlet Laplacian $A = \mathrm{dirichletLaplacian1D}$ on $L^2(a, b; \mathbb{C})$
and zero-mean Neumann Laplacian $A_* = \mathrm{neumannZeroMeanLaplacian1D}$ on
$L^2_*(a, b; \mathbb{C})$ ($a < b$):

1. **Unitary eigenbasis intertwining**: `dirichletNeumannBasisIso a b hab` identifies
   $L^2(a, b; \mathbb{C}) \simeqₗᵢ[\mathbb{C}] L^2_*(a, b; \mathbb{C})$ via $e_n \mapsto e_n^*$
   and intertwines all real fractional powers $A^\sigma$ and $A_*^\sigma$ ($\sigma \in \mathbb{R}$).
2. **Spatial derivative operators**:
   - `dirichletDeriv1D a b hab` maps $\mathrm{dom}(A^{1/2}) \to L^2_*(a, b; \mathbb{C})$
     bijectively and isometrically against $\|A^{1/2} u\|$, acting in Fourier coordinates by
     $\langle e_n^*, \partial_x u \rangle = \sigma_n \langle e_n, u \rangle$.
   - `neumannZeroMeanDeriv1D a b hab` maps $\mathrm{dom}(A_*^{1/2}) \to L^2(a, b; \mathbb{C})$
     bijectively and isometrically against $\|A_*^{1/2} v\|$, acting in Fourier coordinates by
     $\langle e_n, \partial_x v \rangle = -\sigma_n \langle e_n^*, v \rangle$.
3. **Fractional-order identities and integration by parts**:
   - $\|A_*^\sigma \partial_x u\| = \|A^{\sigma + 1/2} u\|$ (`norm_rpow_dirichletDeriv1D`) and
     $\|A^\sigma \partial_x v\| = \|A_*^{\sigma + 1/2} v\|$ (`norm_rpow_neumannZeroMeanDeriv1D`)
     for all $\sigma \in \mathbb{R}$.
   - $\langle A_*^\sigma v, \partial_x u \rangle = -\langle \partial_x v, A^\sigma u \rangle$
     (`inner_rpow_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D`) and base case
     $\langle v, \partial_x u \rangle = -\langle \partial_x v, u \rangle$.
   - Factorization of $A$ and $A_*$ through $-\partial_x \circ \partial_x$.

Sobolev characterizations of $\mathrm{dom}(A^{1/2})$ and $\mathrm{dom}(A_*^{1/2})$, Poincaré
bounds, variational elliptic recovery, and finite Fourier truncation convergence live in
`PaperLib.Analysis.PDE.IntervalLaplacian.Sobolev`.

## Main declarations

* `IntervalLaplacian.dirichletNeumannBasisIso`,
  `IntervalLaplacian.mem_rpow_neumann_domain_iff_dirichlet`,
  `IntervalLaplacian.rpow_neumann_dirichletNeumannBasisIso`,
  `IntervalLaplacian.rpow_dirichlet_dirichletNeumannBasisIso_symm`.
* `IntervalLaplacian.dirichletDeriv1D`, `IntervalLaplacian.neumannZeroMeanDeriv1D`,
  `IntervalLaplacian.norm_dirichletDeriv1D`, `IntervalLaplacian.norm_neumannZeroMeanDeriv1D`,
  `IntervalLaplacian.dirichletDeriv1D_bijective`,
  `IntervalLaplacian.neumannZeroMeanDeriv1D_bijective`.
* `IntervalLaplacian.norm_rpow_dirichletDeriv1D`,
  `IntervalLaplacian.norm_rpow_neumannZeroMeanDeriv1D`,
  `IntervalLaplacian.inner_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D`,
  `IntervalLaplacian.inner_rpow_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D`,
  `IntervalLaplacian.dirichletLaplacian1D_eq_neg_neumannZeroMeanDeriv1D`,
  `IntervalLaplacian.neumannZeroMeanLaplacian1D_eq_neg_dirichletDeriv1D`.

## References

* Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero,
  Santos Richard Wieller Sanguino Bejarano, *Analyticity for Double Wall Carbon Nanotubes
  Modeled as Timoshenko Beams with Kelvin-Voigt and Intermediate Damping*, arXiv:2510.09865
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal InnerProductSpace _root_.LinearPMap Topology

namespace IntervalLaplacian

/-! ### 1. Eigenbasis Intertwining: `dirichletLaplacian1D` and `neumannZeroMeanLaplacian1D` -/

section Intertwining

theorem dirichlet_eigenbasis_spec (a b : ℝ) (hab : a < b) (n : ℕ) :
    ∃ h : intervalSineBasis a b hab n ∈ (dirichletLaplacian1D a b hab).domain,
      dirichletLaplacian1D a b hab ⟨intervalSineBasis a b hab n, h⟩ =
        (intervalEigenvalue a b n : ℂ) • intervalSineBasis a b hab n :=
  ⟨intervalSineBasis_mem_dirichletLaplacian1D_domain a b hab n,
    dirichletLaplacian1D_intervalSineBasis a b hab n⟩

theorem neumann_eigenbasis_spec (a b : ℝ) (hab : a < b) (n : ℕ) :
    ∃ h : intervalCosineZeroMeanBasis a b hab n ∈ (neumannZeroMeanLaplacian1D a b hab).domain,
      neumannZeroMeanLaplacian1D a b hab ⟨intervalCosineZeroMeanBasis a b hab n, h⟩ =
        (intervalEigenvalue a b n : ℂ) • intervalCosineZeroMeanBasis a b hab n :=
  ⟨intervalCosineZeroMeanBasis_mem_neumannZeroMeanLaplacian1D_domain a b hab n,
    neumannZeroMeanLaplacian1D_intervalCosineZeroMeanBasis a b hab n⟩

theorem intervalEigenvalue_rpow_half {a b : ℝ} (hab : a < b) (n : ℕ) :
    intervalEigenvalue a b n ^ (1 / 2 : ℝ) = intervalFreq a b n := by
  rw [intervalEigenvalue_apply, ← Real.rpow_natCast (intervalFreq a b n) 2,
    ← Real.rpow_mul (intervalFreq_pos hab n).le]
  norm_num

private lemma spectralGap_const_pos {a b : ℝ} (hab : a < b) : 0 < (Real.pi / (b - a)) ^ 2 :=
  sq_pos_of_pos (div_pos Real.pi_pos (sub_pos.2 hab))

/-- Canonical unitary linear isometry equivalence `L²(a, b; ℂ) ≃ₗᵢ[ℂ] L²_*(a, b; ℂ)`
mapping the Dirichlet sine basis vector `e_n` to the zero-mean Neumann cosine basis vector
`e_n^*`. -/
def dirichletNeumannBasisIso (a b : ℝ) (hab : a < b) :
    intervalL2 a b ≃ₗᵢ[ℂ] intervalZeroMeanL2 a b hab :=
  (intervalSineBasis a b hab).repr.trans (intervalCosineZeroMeanBasis a b hab).repr.symm

theorem dirichletNeumannBasisIso_def (a b : ℝ) (hab : a < b) :
    dirichletNeumannBasisIso a b hab =
      (intervalSineBasis a b hab).repr.trans (intervalCosineZeroMeanBasis a b hab).repr.symm :=
  rfl

@[simp, grind =]
theorem cosineBasis_repr_dirichletNeumannBasisIso (a b : ℝ) (hab : a < b) (u : intervalL2 a b) :
    (intervalCosineZeroMeanBasis a b hab).repr (dirichletNeumannBasisIso a b hab u) =
      (intervalSineBasis a b hab).repr u := by
  simp [dirichletNeumannBasisIso_def]

@[simp, grind =]
theorem sineBasis_repr_dirichletNeumannBasisIso_symm (a b : ℝ) (hab : a < b)
    (v : intervalZeroMeanL2 a b hab) :
    (intervalSineBasis a b hab).repr ((dirichletNeumannBasisIso a b hab).symm v) =
      (intervalCosineZeroMeanBasis a b hab).repr v := by
  simp [dirichletNeumannBasisIso_def]

@[simp, grind =]
theorem dirichletNeumannBasisIso_sineMode (a b : ℝ) (hab : a < b) (n : ℕ) :
    dirichletNeumannBasisIso a b hab (intervalSineModeLp a b hab n) =
      intervalCosineZeroMeanModeLp a b hab n := by
  rw [← intervalSineBasis_apply, ← intervalCosineZeroMeanBasis_apply]
  apply (intervalCosineZeroMeanBasis a b hab).repr.injective
  ext k
  rw [cosineBasis_repr_dirichletNeumannBasisIso, HilbertBasis.repr_self, HilbertBasis.repr_self]

theorem dirichletNeumannBasisIso_sineBasis (a b : ℝ) (hab : a < b) (n : ℕ) :
    dirichletNeumannBasisIso a b hab (intervalSineBasis a b hab n) =
      intervalCosineZeroMeanBasis a b hab n := by
  simp [dirichletNeumannBasisIso_sineMode]

@[simp, grind =]
theorem dirichletNeumannBasisIso_symm_cosineMode (a b : ℝ) (hab : a < b) (n : ℕ) :
    (dirichletNeumannBasisIso a b hab).symm (intervalCosineZeroMeanModeLp a b hab n) =
      intervalSineModeLp a b hab n := by
  rw [← dirichletNeumannBasisIso_sineMode a b hab n, LinearIsometryEquiv.symm_apply_apply]

theorem dirichletNeumannBasisIso_symm_cosineBasis (a b : ℝ) (hab : a < b) (n : ℕ) :
    (dirichletNeumannBasisIso a b hab).symm (intervalCosineZeroMeanBasis a b hab n) =
      intervalSineBasis a b hab n := by
  simp [dirichletNeumannBasisIso_symm_cosineMode]

theorem inner_dirichletNeumannBasisIso_left (a b : ℝ) (hab : a < b) (u : intervalL2 a b)
    (v : intervalZeroMeanL2 a b hab) :
    ⟪dirichletNeumannBasisIso a b hab u, v⟫_ℂ =
      ⟪u, (dirichletNeumannBasisIso a b hab).symm v⟫_ℂ := by
  have h1 := (dirichletNeumannBasisIso a b hab).inner_map_map u
    ((dirichletNeumannBasisIso a b hab).symm v)
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  exact h1

/-- `dirichletNeumannBasisIso` intertwines the fractional power domains of `dirichletLaplacian1D`
and `neumannZeroMeanLaplacian1D` for every real exponent `σ`. -/
theorem mem_rpow_neumann_domain_iff_dirichlet (a b : ℝ) (hab : a < b) (σ : ℝ)
    (u : intervalL2 a b) :
    dirichletNeumannBasisIso a b hab u ∈
        ((neumannZeroMeanLaplacian1D a b hab).rpow
          (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
          (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ).domain ↔
      u ∈ ((dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) σ).domain := by
  rw [_root_.LinearPMap.mem_rpow_domain_iff_summable_of_hilbertBasis
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
      (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab),
    _root_.LinearPMap.mem_rpow_domain_iff_summable_of_hilbertBasis
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab)
      (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab)]
  refine summable_congr fun n ↦ ?_
  have hrepr : ⟪intervalCosineZeroMeanBasis a b hab n,
      dirichletNeumannBasisIso a b hab u⟫_ℂ = ⟪intervalSineBasis a b hab n, u⟫_ℂ := by
    rw [← (intervalCosineZeroMeanBasis a b hab).repr_apply_apply,
      cosineBasis_repr_dirichletNeumannBasisIso, (intervalSineBasis a b hab).repr_apply_apply]
  rw [hrepr]

/-- Symmetric domain intertwining for `(dirichletNeumannBasisIso a b hab).symm`. -/
theorem mem_rpow_dirichlet_domain_iff_neumann (a b : ℝ) (hab : a < b) (σ : ℝ)
    (v : intervalZeroMeanL2 a b hab) :
    (dirichletNeumannBasisIso a b hab).symm v ∈
        ((dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) σ).domain ↔
      v ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
          (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
          (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ).domain := by
  have h := (mem_rpow_neumann_domain_iff_dirichlet a b hab σ
    ((dirichletNeumannBasisIso a b hab).symm v)).symm
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h

/-- `dirichletNeumannBasisIso` intertwines fractional powers of `dirichletLaplacian1D` and
`neumannZeroMeanLaplacian1D` for every real exponent `σ`. -/
theorem rpow_neumann_dirichletNeumannBasisIso (a b : ℝ) (hab : a < b) (σ : ℝ)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) σ).domain) :
    (neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ
        ⟨dirichletNeumannBasisIso a b hab (u : intervalL2 a b),
          (mem_rpow_neumann_domain_iff_dirichlet a b hab σ (u : intervalL2 a b)).2 u.property⟩ =
      dirichletNeumannBasisIso a b hab
        ((dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) σ u) := by
  apply (intervalCosineZeroMeanBasis a b hab).repr.injective
  ext n
  have hL : (intervalCosineZeroMeanBasis a b hab).repr
      ((neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ
        ⟨dirichletNeumannBasisIso a b hab (u : intervalL2 a b),
          (mem_rpow_neumann_domain_iff_dirichlet a b hab σ (u : intervalL2 a b)).2 u.property⟩) n =
      (((intervalEigenvalue a b n) ^ σ : ℝ) : ℂ) *
        (intervalSineBasis a b hab).repr (u : intervalL2 a b) n := by
    rw [(intervalCosineZeroMeanBasis a b hab).repr_apply_apply,
      _root_.LinearPMap.inner_eigenbasis_rpow_apply
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
        (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab),
      ← (intervalCosineZeroMeanBasis a b hab).repr_apply_apply,
      cosineBasis_repr_dirichletNeumannBasisIso]
  have hR : (intervalCosineZeroMeanBasis a b hab).repr
      (dirichletNeumannBasisIso a b hab
        ((dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) σ u)) n =
      (((intervalEigenvalue a b n) ^ σ : ℝ) : ℂ) *
        (intervalSineBasis a b hab).repr (u : intervalL2 a b) n := by
    rw [cosineBasis_repr_dirichletNeumannBasisIso,
      (intervalSineBasis a b hab).repr_apply_apply,
      _root_.LinearPMap.inner_eigenbasis_rpow_apply
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab)
        (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab),
      ← (intervalSineBasis a b hab).repr_apply_apply]
  exact hL.trans hR.symm

/-- Inverse intertwining formula for `(dirichletNeumannBasisIso a b hab).symm`. -/
theorem rpow_dirichlet_dirichletNeumannBasisIso_symm (a b : ℝ) (hab : a < b) (σ : ℝ)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ).domain) :
    (dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) σ
        ⟨(dirichletNeumannBasisIso a b hab).symm (v : intervalZeroMeanL2 a b hab),
          (mem_rpow_dirichlet_domain_iff_neumann a b hab σ
            (v : intervalZeroMeanL2 a b hab)).2 v.property⟩ =
      (dirichletNeumannBasisIso a b hab).symm
        ((neumannZeroMeanLaplacian1D a b hab).rpow
          (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
          (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ v) := by
  have h := congrArg (dirichletNeumannBasisIso a b hab).symm
    (rpow_neumann_dirichletNeumannBasisIso a b hab σ
      ⟨(dirichletNeumannBasisIso a b hab).symm (v : intervalZeroMeanL2 a b hab),
        (mem_rpow_dirichlet_domain_iff_neumann a b hab σ
          (v : intervalZeroMeanL2 a b hab)).2 v.property⟩)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  refine h.symm.trans ?_
  have hsub :
      (⟨dirichletNeumannBasisIso a b hab
          ((dirichletNeumannBasisIso a b hab).symm (v : intervalZeroMeanL2 a b hab)),
        (mem_rpow_neumann_domain_iff_dirichlet a b hab σ
          ((dirichletNeumannBasisIso a b hab).symm (v : intervalZeroMeanL2 a b hab))).2
          ((mem_rpow_dirichlet_domain_iff_neumann a b hab σ
            (v : intervalZeroMeanL2 a b hab)).2 v.property)⟩ :
        ((neumannZeroMeanLaplacian1D a b hab).rpow
          (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
          (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ).domain) = v :=
    Subtype.ext (LinearIsometryEquiv.apply_symm_apply _ _)
  rw [hsub]

end Intertwining

/-! ### 2. First-Order Spatial Derivatives `dirichletDeriv1D` and `neumannZeroMeanDeriv1D` -/

section Derivatives

/-- First-order spatial derivative $\partial_x \colon \mathrm{dom}(A^{1/2}) \to L^2_*(a, b;
\mathbb{C})$ on the Dirichlet energy space, defined by $\partial_x u = J(A^{1/2} u)$ so that
$\langle e_n^*, \partial_x u \rangle = \sigma_n \langle e_n, u \rangle$. -/
def dirichletDeriv1D (a b : ℝ) (hab : a < b) :
    ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain →ₗ[ℂ]
      intervalZeroMeanL2 a b hab where
  toFun u :=
    dirichletNeumannBasisIso a b hab
      ((dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2) u)
  map_add' u₁ u₂ := by rw [_root_.LinearPMap.map_add, map_add]
  map_smul' c u := by rw [_root_.LinearPMap.map_smul, map_smul, RingHom.id_apply]

theorem dirichletDeriv1D_def (a b : ℝ) (hab : a < b)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain) :
    dirichletDeriv1D a b hab u =
      dirichletNeumannBasisIso a b hab
        ((dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2) u) := rfl

/-- Exact Hilbert-space isometry `‖∂_x u‖_{L^2_*} = ‖A^{1/2} u‖_{L^2}` on
$\mathrm{dom}(A^{1/2})$. -/
theorem norm_dirichletDeriv1D (a b : ℝ) (hab : a < b)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain) :
    ‖dirichletDeriv1D a b hab u‖ =
      ‖(dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2) u‖ :=
  (dirichletNeumannBasisIso a b hab).norm_map _

/-- Exact inner-product preservation `⟪∂_x u₁, ∂_x u₂⟫_{L^2_*} = ⟪A^{1/2} u₁, A^{1/2} u₂⟫_{L^2}`
on $\mathrm{dom}(A^{1/2})$. -/
theorem inner_dirichletDeriv1D (a b : ℝ) (hab : a < b)
    (u₁ u₂ : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain) :
    ⟪dirichletDeriv1D a b hab u₁, dirichletDeriv1D a b hab u₂⟫_ℂ =
      ⟪(dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2) u₁,
        (dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2) u₂⟫_ℂ :=
  (dirichletNeumannBasisIso a b hab).inner_map_map _ _

/-- Cosine Fourier coefficients of `dirichletDeriv1D a b hab u`:
`⟪e_n^*, ∂_x u⟫ = σ_n ⟪e_n, u⟫`. -/
@[simp, grind =]
theorem intervalCosineZeroMeanBasis_repr_dirichletDeriv1D (a b : ℝ) (hab : a < b)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain)
    (n : ℕ) :
    (intervalCosineZeroMeanBasis a b hab).repr (dirichletDeriv1D a b hab u) n =
      (intervalFreq a b n : ℂ) *
        (intervalSineBasis a b hab).repr (u : intervalL2 a b) n := by
  rw [dirichletDeriv1D_def, cosineBasis_repr_dirichletNeumannBasisIso,
    (intervalSineBasis a b hab).repr_apply_apply,
    _root_.LinearPMap.inner_eigenbasis_rpow_apply
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab)
      (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab),
    intervalEigenvalue_rpow_half hab n, (intervalSineBasis a b hab).repr_apply_apply]

/-- `dirichletDeriv1D a b hab` maps `intervalSineBasis n` to `(intervalFreq a b n : ℂ) • e_n^*`.
-/
theorem dirichletDeriv1D_intervalSineBasis (a b : ℝ) (hab : a < b) (n : ℕ) :
    dirichletDeriv1D a b hab
        ⟨intervalSineBasis a b hab n,
          _root_.LinearPMap.rpow_eigenbasis_mem_domain
            (isSelfAdjoint_dirichletLaplacian1D a b hab)
            (isNonnegative_dirichletLaplacian1D a b hab)
            (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab) (1 / 2) n⟩ =
      (intervalFreq a b n : ℂ) • intervalCosineZeroMeanBasis a b hab n := by
  rw [dirichletDeriv1D_def,
    _root_.LinearPMap.rpow_eigenbasis_apply
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab)
      (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab) (1 / 2) n,
    intervalEigenvalue_rpow_half hab n, map_smul, dirichletNeumannBasisIso_sineBasis]

/-- `dirichletDeriv1D a b hab : dom(A^{1/2}) →ₗ[ℂ] L^2_*(a, b; ℂ)` is a linear bijection. -/
theorem dirichletDeriv1D_bijective (a b : ℝ) (hab : a < b) :
    Function.Bijective (dirichletDeriv1D a b hab) := by
  have hhalf := _root_.LinearPMap.rpow_spectralGap
    (isSelfAdjoint_dirichletLaplacian1D a b hab)
    (isNonnegative_dirichletLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_dirichletLaplacian1D a b hab)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hres := _root_.LinearPMap.isResolventAt_resolvent hhalf.2.2.1
  constructor
  · intro u₁ u₂ h
    have heq := (dirichletNeumannBasisIso a b hab).injective h
    have h1 := hres.apply_smul_sub u₁
    have h2 := hres.apply_smul_sub u₂
    rw [zero_smul, zero_sub, map_neg] at h1 h2
    exact Subtype.ext (by rw [← neg_neg (u₁ : intervalL2 a b), ← h1, heq, h2, neg_neg])
  · intro w
    let x := -((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).resolvent 0
      ((dirichletNeumannBasisIso a b hab).symm w)
    have hx_mem : x ∈ ((dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain :=
      Submodule.neg_mem _ (hres.mem_domain _)
    refine ⟨⟨x, hx_mem⟩, ?_⟩
    rw [dirichletDeriv1D_def]
    have hsub := hres.smul_sub_apply ((dirichletNeumannBasisIso a b hab).symm w)
    rw [zero_smul, zero_sub] at hsub
    have hmap : (dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2) ⟨x, hx_mem⟩ =
        (dirichletNeumannBasisIso a b hab).symm w := by
      have hmk : (⟨x, hx_mem⟩ : ((dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain) =
          -⟨_, hres.mem_domain ((dirichletNeumannBasisIso a b hab).symm w)⟩ := rfl
      rw [hmk, _root_.LinearPMap.map_neg]
      exact hsub
    rw [hmap, LinearIsometryEquiv.apply_symm_apply]

/-- First-order spatial derivative $\partial_x \colon \mathrm{dom}(A_*^{1/2}) \to L^2(a, b;
\mathbb{C})$ on the zero-mean Neumann energy space, defined by $\partial_x v = -J^{-1}(A_*^{1/2} v)$
so that $\langle e_n, \partial_x v \rangle = -\sigma_n \langle e_n^*, v \rangle$. -/
def neumannZeroMeanDeriv1D (a b : ℝ) (hab : a < b) :
    ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain →ₗ[ℂ]
      intervalL2 a b where
  toFun v :=
    -(dirichletNeumannBasisIso a b hab).symm
      ((neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2) v)
  map_add' v₁ v₂ := by rw [_root_.LinearPMap.map_add, map_add, neg_add]
  map_smul' c v := by rw [_root_.LinearPMap.map_smul, map_smul, smul_neg, RingHom.id_apply]

theorem neumannZeroMeanDeriv1D_def (a b : ℝ) (hab : a < b)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain) :
    neumannZeroMeanDeriv1D a b hab v =
      -(dirichletNeumannBasisIso a b hab).symm
        ((neumannZeroMeanLaplacian1D a b hab).rpow
          (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
          (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2) v) := rfl

/-- Exact Hilbert-space isometry `‖∂_x v‖_{L^2} = ‖A_*^{1/2} v‖_{L^2_*}` on
$\mathrm{dom}(A_*^{1/2})$. -/
@[simp, grind =]
theorem norm_neumannZeroMeanDeriv1D (a b : ℝ) (hab : a < b)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain) :
    ‖neumannZeroMeanDeriv1D a b hab v‖ =
      ‖(neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2) v‖ := by
  rw [neumannZeroMeanDeriv1D_def, norm_neg, (dirichletNeumannBasisIso a b hab).symm.norm_map]

/-- Exact inner-product preservation `⟪∂_x v₁, ∂_x v₂⟫_{L^2} = ⟪A_*^{1/2} v₁, A_*^{1/2} v₂⟫`
on $\mathrm{dom}(A_*^{1/2})$. -/
@[simp, grind =]
theorem inner_neumannZeroMeanDeriv1D (a b : ℝ) (hab : a < b)
    (v₁ v₂ : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain) :
    ⟪neumannZeroMeanDeriv1D a b hab v₁, neumannZeroMeanDeriv1D a b hab v₂⟫_ℂ =
      ⟪(neumannZeroMeanLaplacian1D a b hab).rpow
          (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
          (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2) v₁,
        (neumannZeroMeanLaplacian1D a b hab).rpow
          (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
          (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2) v₂⟫_ℂ := by
  rw [neumannZeroMeanDeriv1D_def, neumannZeroMeanDeriv1D_def, inner_neg_neg,
    (dirichletNeumannBasisIso a b hab).symm.inner_map_map]

/-- Sine Fourier coefficients of `neumannZeroMeanDeriv1D a b hab v`:
`⟪e_n, ∂_x v⟫ = -σ_n ⟪e_n^*, v⟫`. -/
@[simp, grind =]
theorem intervalSineBasis_repr_neumannZeroMeanDeriv1D (a b : ℝ) (hab : a < b)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain)
    (n : ℕ) :
    (intervalSineBasis a b hab).repr (neumannZeroMeanDeriv1D a b hab v) n =
      -(intervalFreq a b n : ℂ) *
        (intervalCosineZeroMeanBasis a b hab).repr (v : intervalZeroMeanL2 a b hab) n := by
  rw [neumannZeroMeanDeriv1D_def, map_neg, FunLike.coe_neg, Pi.neg_apply,
    sineBasis_repr_dirichletNeumannBasisIso_symm,
    (intervalCosineZeroMeanBasis a b hab).repr_apply_apply,
    _root_.LinearPMap.inner_eigenbasis_rpow_apply
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
      (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab),
    intervalEigenvalue_rpow_half hab n, (intervalCosineZeroMeanBasis a b hab).repr_apply_apply,
    neg_mul]

/-- `neumannZeroMeanDeriv1D a b hab` maps `intervalCosineZeroMeanBasis n` to
`-(intervalFreq a b n : ℂ) • e_n`. -/
theorem neumannZeroMeanDeriv1D_intervalCosineZeroMeanBasis (a b : ℝ) (hab : a < b) (n : ℕ) :
    neumannZeroMeanDeriv1D a b hab
        ⟨intervalCosineZeroMeanBasis a b hab n,
          _root_.LinearPMap.rpow_eigenbasis_mem_domain
            (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
            (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
            (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab) (1 / 2) n⟩ =
      -(intervalFreq a b n : ℂ) • intervalSineBasis a b hab n := by
  rw [neumannZeroMeanDeriv1D_def,
    _root_.LinearPMap.rpow_eigenbasis_apply
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
      (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab) (1 / 2) n,
    intervalEigenvalue_rpow_half hab n, map_smul, dirichletNeumannBasisIso_symm_cosineBasis,
    ← neg_smul]

/-- `neumannZeroMeanDeriv1D a b hab : dom(A_*^{1/2}) →ₗ[ℂ] L^2(a, b; ℂ)` is a linear bijection. -/
theorem neumannZeroMeanDeriv1D_bijective (a b : ℝ) (hab : a < b) :
    Function.Bijective (neumannZeroMeanDeriv1D a b hab) := by
  have hhalf := _root_.LinearPMap.rpow_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
    (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_neumannZeroMeanLaplacian1D a b hab)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hres := _root_.LinearPMap.isResolventAt_resolvent hhalf.2.2.1
  constructor
  · intro v₁ v₂ h
    have heq := (dirichletNeumannBasisIso a b hab).symm.injective (neg_inj.mp h)
    have h1 := hres.apply_smul_sub v₁
    have h2 := hres.apply_smul_sub v₂
    rw [zero_smul, zero_sub, map_neg] at h1 h2
    exact Subtype.ext
      (by rw [← neg_neg (v₁ : intervalZeroMeanL2 a b hab), ← h1, heq, h2, neg_neg])
  · intro y
    let x := ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).resolvent 0
      (dirichletNeumannBasisIso a b hab y)
    have hx_mem : x ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain := hres.mem_domain _
    refine ⟨⟨x, hx_mem⟩, ?_⟩
    rw [neumannZeroMeanDeriv1D_def]
    have hsub := hres.smul_sub_apply (dirichletNeumannBasisIso a b hab y)
    rw [zero_smul, zero_sub] at hsub
    have hmap : (neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2) ⟨x, hx_mem⟩ =
        -(dirichletNeumannBasisIso a b hab y) := by
      have hneg := congrArg Neg.neg hsub
      rw [neg_neg] at hneg
      exact hneg
    rw [hmap, map_neg, LinearIsometryEquiv.symm_apply_apply, neg_neg]

end Derivatives

/-! ### 3. Fractional-Order Intertwining and Integration by Parts -/

section FractionalIdentities

/-- Domain equivalence $\partial_x u \in \mathrm{dom}(A_*^\sigma) \iff u \in
\mathrm{dom}(A^{\sigma + 1/2})$ for $u \in \mathrm{dom}(A^{1/2})$ and any $\sigma \in \mathbb{R}$.
-/
theorem dirichletDeriv1D_mem_rpow_domain_iff (a b : ℝ) (hab : a < b) (σ : ℝ)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain) :
    dirichletDeriv1D a b hab u ∈
        ((neumannZeroMeanLaplacian1D a b hab).rpow
          (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
          (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ).domain ↔
      (u : intervalL2 a b) ∈
        ((dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) (σ + 1 / 2)).domain := by
  rw [dirichletDeriv1D_def, mem_rpow_neumann_domain_iff_dirichlet]
  exact _root_.LinearPMap.rpow_rpow_mem_domain_iff_of_spectralGap
    (isSelfAdjoint_dirichletLaplacian1D a b hab)
    (isNonnegative_dirichletLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_dirichletLaplacian1D a b hab) σ (1 / 2) u

/-- Intertwining identity $A_*^\sigma \partial_x u = J(A^{\sigma + 1/2} u)$ for all
$\sigma \in \mathbb{R}$, $u \in \mathrm{dom}(A^{1/2}) \cap \mathrm{dom}(A^{\sigma + 1/2})$. -/
theorem rpow_dirichletDeriv1D_eq (a b : ℝ) (hab : a < b) (σ : ℝ)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain)
    (hu : (u : intervalL2 a b) ∈ ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (σ + 1 / 2)).domain) :
    (neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ
        ⟨dirichletDeriv1D a b hab u,
          (dirichletDeriv1D_mem_rpow_domain_iff a b hab σ u).2 hu⟩ =
      dirichletNeumannBasisIso a b hab
        ((dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) (σ + 1 / 2) ⟨(u : intervalL2 a b), hu⟩) := by
  have hmem_pos : (dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2) u ∈
      ((dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) σ).domain :=
    (_root_.LinearPMap.rpow_rpow_mem_domain_iff_of_spectralGap
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab)
      (spectralGap_const_pos hab) (spectralGap_dirichletLaplacian1D a b hab) σ (1 / 2) u).2 hu
  have h1 := rpow_neumann_dirichletNeumannBasisIso a b hab σ
    ⟨(dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2) u,
      hmem_pos⟩
  have h2 := _root_.LinearPMap.rpow_rpow_apply_of_spectralGap
    (isSelfAdjoint_dirichletLaplacian1D a b hab)
    (isNonnegative_dirichletLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_dirichletLaplacian1D a b hab) σ (1 / 2) u hu
  have hdom :
      (⟨dirichletNeumannBasisIso a b hab
          ((dirichletLaplacian1D a b hab).rpow
            (isSelfAdjoint_dirichletLaplacian1D a b hab)
            (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2) u),
        (mem_rpow_neumann_domain_iff_dirichlet a b hab σ _).2 hmem_pos⟩ :
        ((neumannZeroMeanLaplacian1D a b hab).rpow
          (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
          (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ).domain) =
      ⟨dirichletDeriv1D a b hab u,
        (dirichletDeriv1D_mem_rpow_domain_iff a b hab σ u).2 hu⟩ := Subtype.ext rfl
  exact hdom ▸ h1.trans (congrArg (dirichletNeumannBasisIso a b hab) h2)

/-- Exact Parseval-fractional norm identity `‖A_*^σ ∂_x u‖ = ‖A^(σ + 1/2) u‖` for all
`σ : ℝ`, `u ∈ dom(A^(1/2)) ∩ dom(A^(σ + 1/2))`. -/
theorem norm_rpow_dirichletDeriv1D (a b : ℝ) (hab : a < b) (σ : ℝ)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain)
    (hu : (u : intervalL2 a b) ∈ ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (σ + 1 / 2)).domain) :
    ‖(neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ
        ⟨dirichletDeriv1D a b hab u,
          (dirichletDeriv1D_mem_rpow_domain_iff a b hab σ u).2 hu⟩‖ =
      ‖(dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (σ + 1 / 2) ⟨(u : intervalL2 a b), hu⟩‖ := by
  rw [rpow_dirichletDeriv1D_eq a b hab σ u hu, (dirichletNeumannBasisIso a b hab).norm_map]

/-- Specialization of `norm_rpow_dirichletDeriv1D` for nonnegative `0 ≤ σ`, where
`u ∈ dom(A^(σ + 1/2))` automatically entails `u ∈ dom(A^(1/2))`. -/
theorem norm_rpow_dirichletDeriv1D_of_nonneg (a b : ℝ) (hab : a < b) {σ : ℝ} (hσ : 0 ≤ σ)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (σ + 1 / 2)).domain) :
    ∃ hu_half : (u : intervalL2 a b) ∈ ((dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain,
      ∃ hdu : dirichletDeriv1D a b hab ⟨(u : intervalL2 a b), hu_half⟩ ∈
          ((neumannZeroMeanLaplacian1D a b hab).rpow
            (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
            (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ).domain,
        ‖(neumannZeroMeanLaplacian1D a b hab).rpow
            (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
            (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ
            ⟨dirichletDeriv1D a b hab ⟨(u : intervalL2 a b), hu_half⟩, hdu⟩‖ =
          ‖(dirichletLaplacian1D a b hab).rpow
            (isSelfAdjoint_dirichletLaplacian1D a b hab)
            (isNonnegative_dirichletLaplacian1D a b hab) (σ + 1 / 2) u‖ := by
  have hu_half := _root_.LinearPMap.rpow_domain_le_of_le_of_spectralGap
    (isSelfAdjoint_dirichletLaplacian1D a b hab)
    (isNonnegative_dirichletLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_dirichletLaplacian1D a b hab)
    (le_add_of_nonneg_left hσ) u.property
  exact ⟨hu_half,
    (dirichletDeriv1D_mem_rpow_domain_iff a b hab σ ⟨(u : intervalL2 a b), hu_half⟩).2 u.property,
    norm_rpow_dirichletDeriv1D a b hab σ ⟨(u : intervalL2 a b), hu_half⟩ u.property⟩

/-- Domain equivalence $\partial_x v \in \mathrm{dom}(A^\sigma) \iff v \in
\mathrm{dom}(A_*^{\sigma + 1/2})$ for $v \in \mathrm{dom}(A_*^{1/2})$ and any
$\sigma \in \mathbb{R}$. -/
theorem neumannZeroMeanDeriv1D_mem_rpow_domain_iff (a b : ℝ) (hab : a < b) (σ : ℝ)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain) :
    neumannZeroMeanDeriv1D a b hab v ∈
        ((dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) σ).domain ↔
      (v : intervalZeroMeanL2 a b hab) ∈
        ((neumannZeroMeanLaplacian1D a b hab).rpow
          (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
          (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (σ + 1 / 2)).domain := by
  rw [neumannZeroMeanDeriv1D_def, Submodule.neg_mem_iff,
    mem_rpow_dirichlet_domain_iff_neumann]
  exact _root_.LinearPMap.rpow_rpow_mem_domain_iff_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
    (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_neumannZeroMeanLaplacian1D a b hab) σ (1 / 2) v

/-- Intertwining identity $A^\sigma \partial_x v = -J^{-1}(A_*^{\sigma + 1/2} v)$ for all
$\sigma \in \mathbb{R}$, $v \in \mathrm{dom}(A_*^{1/2}) \cap \mathrm{dom}(A_*^{\sigma + 1/2})$. -/
theorem rpow_neumannZeroMeanDeriv1D_eq (a b : ℝ) (hab : a < b) (σ : ℝ)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain)
    (hv : (v : intervalZeroMeanL2 a b hab) ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (σ + 1 / 2)).domain) :
    (dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) σ
        ⟨neumannZeroMeanDeriv1D a b hab v,
          (neumannZeroMeanDeriv1D_mem_rpow_domain_iff a b hab σ v).2 hv⟩ =
      -(dirichletNeumannBasisIso a b hab).symm
        ((neumannZeroMeanLaplacian1D a b hab).rpow
          (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
          (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (σ + 1 / 2)
          ⟨(v : intervalZeroMeanL2 a b hab), hv⟩) := by
  have hmem_pos : (dirichletNeumannBasisIso a b hab).symm
      ((neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2) v) ∈
      ((dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) σ).domain := by
    rw [mem_rpow_dirichlet_domain_iff_neumann]
    exact (_root_.LinearPMap.rpow_rpow_mem_domain_iff_of_spectralGap
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
      (spectralGap_const_pos hab) (spectralGap_neumannZeroMeanLaplacian1D a b hab) σ (1 / 2)
      v).2 hv
  have h1 := rpow_dirichlet_dirichletNeumannBasisIso_symm a b hab σ
    ⟨(neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2) v,
      (mem_rpow_dirichlet_domain_iff_neumann a b hab σ _).1 hmem_pos⟩
  have h2 := _root_.LinearPMap.rpow_rpow_apply_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
    (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_neumannZeroMeanLaplacian1D a b hab) σ (1 / 2) v hv
  have hneg : (⟨neumannZeroMeanDeriv1D a b hab v,
      (neumannZeroMeanDeriv1D_mem_rpow_domain_iff a b hab σ v).2 hv⟩ :
      ((dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) σ).domain) =
      -⟨(dirichletNeumannBasisIso a b hab).symm
        ((neumannZeroMeanLaplacian1D a b hab).rpow
          (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
          (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2) v), hmem_pos⟩ := rfl
  rw [hneg, _root_.LinearPMap.map_neg, h1, h2]

/-- Exact Parseval-fractional norm identity `‖A^σ ∂_x v‖ = ‖A_*^(σ + 1/2) v‖` for all
`σ : ℝ`, `v ∈ dom(A_*^(1/2)) ∩ dom(A_*^(σ + 1/2))`. -/
theorem norm_rpow_neumannZeroMeanDeriv1D (a b : ℝ) (hab : a < b) (σ : ℝ)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain)
    (hv : (v : intervalZeroMeanL2 a b hab) ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (σ + 1 / 2)).domain) :
    ‖(dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) σ
        ⟨neumannZeroMeanDeriv1D a b hab v,
          (neumannZeroMeanDeriv1D_mem_rpow_domain_iff a b hab σ v).2 hv⟩‖ =
      ‖(neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (σ + 1 / 2)
        ⟨(v : intervalZeroMeanL2 a b hab), hv⟩‖ := by
  rw [rpow_neumannZeroMeanDeriv1D_eq a b hab σ v hv, norm_neg,
    (dirichletNeumannBasisIso a b hab).symm.norm_map]

/-- Specialization of `norm_rpow_neumannZeroMeanDeriv1D` for nonnegative `0 ≤ σ`, where
`v ∈ dom(A_*^(σ + 1/2))` automatically entails `v ∈ dom(A_*^(1/2))`. -/
theorem norm_rpow_neumannZeroMeanDeriv1D_of_nonneg (a b : ℝ) (hab : a < b) {σ : ℝ} (hσ : 0 ≤ σ)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (σ + 1 / 2)).domain) :
    ∃ hv_half : (v : intervalZeroMeanL2 a b hab) ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain,
      ∃ hdv : neumannZeroMeanDeriv1D a b hab ⟨(v : intervalZeroMeanL2 a b hab), hv_half⟩ ∈
          ((dirichletLaplacian1D a b hab).rpow
            (isSelfAdjoint_dirichletLaplacian1D a b hab)
            (isNonnegative_dirichletLaplacian1D a b hab) σ).domain,
        ‖(dirichletLaplacian1D a b hab).rpow
            (isSelfAdjoint_dirichletLaplacian1D a b hab)
            (isNonnegative_dirichletLaplacian1D a b hab) σ
            ⟨neumannZeroMeanDeriv1D a b hab ⟨(v : intervalZeroMeanL2 a b hab), hv_half⟩,
              hdv⟩‖ =
          ‖(neumannZeroMeanLaplacian1D a b hab).rpow
            (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
            (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (σ + 1 / 2) v‖ := by
  have hv_half := _root_.LinearPMap.rpow_domain_le_of_le_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
    (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_neumannZeroMeanLaplacian1D a b hab)
    (le_add_of_nonneg_left hσ) v.property
  exact ⟨hv_half,
    (neumannZeroMeanDeriv1D_mem_rpow_domain_iff a b hab σ
      ⟨(v : intervalZeroMeanL2 a b hab), hv_half⟩).2 v.property,
    norm_rpow_neumannZeroMeanDeriv1D a b hab σ ⟨(v : intervalZeroMeanL2 a b hab), hv_half⟩
        v.property⟩

/-- Fractional integration by parts on `dom(A^{1/2}) ∩ dom(A^σ)` and
`dom(A_*^{1/2}) ∩ dom(A_*^σ)`: `⟪A_*^σ v, ∂_x u⟫_{L^2_*} = -⟪∂_x v, A^σ u⟫_{L^2}` for every
`σ : ℝ`. -/
theorem inner_rpow_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D (a b : ℝ) (hab : a < b)
    (σ : ℝ)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain)
    (huσ : (u : intervalL2 a b) ∈ ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) σ).domain)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain)
    (hvσ : (v : intervalZeroMeanL2 a b hab) ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ).domain) :
    ⟪(neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ
        ⟨(v : intervalZeroMeanL2 a b hab), hvσ⟩,
      dirichletDeriv1D a b hab u⟫_ℂ =
      -⟪neumannZeroMeanDeriv1D a b hab v,
        (dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) σ
          ⟨(u : intervalL2 a b), huσ⟩⟫_ℂ := by
  have hL : ⟪(neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ
      ⟨(v : intervalZeroMeanL2 a b hab), hvσ⟩,
      dirichletDeriv1D a b hab u⟫_ℂ =
    ⟪dirichletNeumannBasisIso a b hab
        ((dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) σ
          ⟨(dirichletNeumannBasisIso a b hab).symm (v : intervalZeroMeanL2 a b hab),
            (mem_rpow_dirichlet_domain_iff_neumann a b hab σ _).2 hvσ⟩),
      dirichletNeumannBasisIso a b hab
        ((dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2) u)⟫_ℂ := by
    rw [dirichletDeriv1D_def, rpow_dirichlet_dirichletNeumannBasisIso_symm a b hab σ
        ⟨(v : intervalZeroMeanL2 a b hab), hvσ⟩,
      LinearIsometryEquiv.apply_symm_apply]
  have hsplit := _root_.LinearPMap.inner_rpow_rpow_eq_of_add_eq_of_spectralGap
    (isSelfAdjoint_dirichletLaplacian1D a b hab)
    (isNonnegative_dirichletLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_dirichletLaplacian1D a b hab)
    (p := σ) (q := 1 / 2) (r := 1 / 2) (s := σ) (add_comm σ (1 / 2))
    ⟨(dirichletNeumannBasisIso a b hab).symm (v : intervalZeroMeanL2 a b hab),
      (mem_rpow_dirichlet_domain_iff_neumann a b hab σ _).2 hvσ⟩
    ((mem_rpow_dirichlet_domain_iff_neumann a b hab (1 / 2) _).2 v.property)
    u huσ
  rw [hL, (dirichletNeumannBasisIso a b hab).inner_map_map, hsplit, neumannZeroMeanDeriv1D_def,
    inner_neg_left, rpow_dirichlet_dirichletNeumannBasisIso_symm a b hab (1 / 2) v, neg_neg]

/-- Symmetric `max σ (1 / 2)` form of fractional integration by parts matching `σ_0 = max σ (1/2)`:
for `u ∈ dom(A^{max σ (1/2)})` and `v ∈ dom(A_*^{max σ (1/2)})`,
`⟪A_*^σ v, ∂_x u⟫_{L^2_*} = -⟪∂_x v, A^σ u⟫_{L^2}`. -/
theorem inner_rpow_dirichletDeriv1D_eq_neg_of_max (a b : ℝ) (hab : a < b) (σ : ℝ)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (max σ (1 / 2))).domain)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (max σ (1 / 2))).domain) :
    ∃ hu_half : (u : intervalL2 a b) ∈ ((dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain,
      ∃ huσ : (u : intervalL2 a b) ∈ ((dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) σ).domain,
        ∃ hv_half : (v : intervalZeroMeanL2 a b hab) ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
            (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
            (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain,
          ∃ hvσ : (v : intervalZeroMeanL2 a b hab) ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
              (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
              (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ).domain,
            ⟪(neumannZeroMeanLaplacian1D a b hab).rpow
                (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
                (isNonnegative_neumannZeroMeanLaplacian1D a b hab) σ
                ⟨(v : intervalZeroMeanL2 a b hab), hvσ⟩,
              dirichletDeriv1D a b hab ⟨(u : intervalL2 a b), hu_half⟩⟫_ℂ =
              -⟪neumannZeroMeanDeriv1D a b hab ⟨(v : intervalZeroMeanL2 a b hab), hv_half⟩,
                (dirichletLaplacian1D a b hab).rpow
                  (isSelfAdjoint_dirichletLaplacian1D a b hab)
                  (isNonnegative_dirichletLaplacian1D a b hab) σ
                  ⟨(u : intervalL2 a b), huσ⟩⟫_ℂ := by
  have hu_half := _root_.LinearPMap.rpow_domain_le_of_le_of_spectralGap
    (isSelfAdjoint_dirichletLaplacian1D a b hab)
    (isNonnegative_dirichletLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_dirichletLaplacian1D a b hab)
    (le_max_right σ (1 / 2)) u.property
  have huσ := _root_.LinearPMap.rpow_domain_le_of_le_of_spectralGap
    (isSelfAdjoint_dirichletLaplacian1D a b hab)
    (isNonnegative_dirichletLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_dirichletLaplacian1D a b hab)
    (le_max_left σ (1 / 2)) u.property
  have hv_half := _root_.LinearPMap.rpow_domain_le_of_le_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
    (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_neumannZeroMeanLaplacian1D a b hab)
    (le_max_right σ (1 / 2)) v.property
  have hvσ := _root_.LinearPMap.rpow_domain_le_of_le_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
    (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_neumannZeroMeanLaplacian1D a b hab)
    (le_max_left σ (1 / 2)) v.property
  exact ⟨hu_half, huσ, hv_half, hvσ,
    inner_rpow_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D a b hab σ
      ⟨(u : intervalL2 a b), hu_half⟩ huσ
      ⟨(v : intervalZeroMeanL2 a b hab), hv_half⟩ hvσ⟩

/-- Base integration-by-parts identity between `dirichletDeriv1D` and `neumannZeroMeanDeriv1D`
in `L^2_*(a, b; ℂ)` / `L^2(a, b; ℂ)`:
`⟪v, ∂_x u⟫ = -⟪∂_x v, u⟫` for `u ∈ dom(A^{1/2})` and `v ∈ dom(A_*^{1/2})`. -/
theorem inner_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D (a b : ℝ) (hab : a < b)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain) :
    ⟪(v : intervalZeroMeanL2 a b hab), dirichletDeriv1D a b hab u⟫_ℂ =
      -⟪neumannZeroMeanDeriv1D a b hab v, (u : intervalL2 a b)⟫_ℂ := by
  have hu0 : (u : intervalL2 a b) ∈ ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) 0).domain :=
    (_root_.LinearPMap.mem_rpow_zero_domain_iff _ _ _).mpr trivial
  have hv0 : (v : intervalZeroMeanL2 a b hab) ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) 0).domain :=
    (_root_.LinearPMap.mem_rpow_zero_domain_iff _ _ _).mpr trivial
  have h := inner_rpow_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D a b hab 0 u hu0 v hv0
  simpa only [_root_.LinearPMap.rpow_zero_apply] using h

/-- Ambient `intervalL2` inner-product version of
`inner_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D`. -/
theorem inner_coe_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D (a b : ℝ) (hab : a < b)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain) :
    ⟪((v : intervalZeroMeanL2 a b hab) : intervalL2 a b),
        ((dirichletDeriv1D a b hab u : intervalZeroMeanL2 a b hab) : intervalL2 a b)⟫_ℂ =
      -⟪neumannZeroMeanDeriv1D a b hab v, (u : intervalL2 a b)⟫_ℂ := by
  change ⟪(v : intervalZeroMeanL2 a b hab), dirichletDeriv1D a b hab u⟫_ℂ = _
  exact inner_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D a b hab u v

/-- Swapped ambient integration-by-parts identity:
`⟪∂_x u, v⟫ = -⟪u, ∂_x v⟫`. -/
theorem inner_dirichletDeriv1D_coe_eq_neg_inner_neumannZeroMeanDeriv1D_symm (a b : ℝ) (hab : a < b)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain) :
    ⟪((dirichletDeriv1D a b hab u : intervalZeroMeanL2 a b hab) : intervalL2 a b),
        ((v : intervalZeroMeanL2 a b hab) : intervalL2 a b)⟫_ℂ =
      -⟪(u : intervalL2 a b), neumannZeroMeanDeriv1D a b hab v⟫_ℂ := by
  rw [← inner_conj_symm ((dirichletDeriv1D a b hab u : intervalZeroMeanL2 a b hab) : intervalL2 a b)
      ((v : intervalZeroMeanL2 a b hab) : intervalL2 a b),
    inner_coe_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D a b hab u v, map_neg,
    inner_conj_symm]

/-- Factorization of `dirichletLaplacian1D` through first-order spatial derivatives:
for `u ∈ dom(A)`, `∂_x u ∈ dom(A_*^{1/2})` and `A u = -∂_x^N(∂_x^D u)`. -/
theorem dirichletLaplacian1D_eq_neg_neumannZeroMeanDeriv1D (a b : ℝ) (hab : a < b)
    (u : (dirichletLaplacian1D a b hab).domain) :
    ∃ hu_half : (u : intervalL2 a b) ∈ ((dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain,
      ∃ hdu : dirichletDeriv1D a b hab ⟨(u : intervalL2 a b), hu_half⟩ ∈
          ((neumannZeroMeanLaplacian1D a b hab).rpow
            (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
            (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain,
        dirichletLaplacian1D a b hab u =
          -neumannZeroMeanDeriv1D a b hab
            ⟨dirichletDeriv1D a b hab ⟨(u : intervalL2 a b), hu_half⟩, hdu⟩ := by
  have hu1 : (u : intervalL2 a b) ∈ ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) 1).domain := by
    rw [_root_.LinearPMap.rpow_one]; exact u.property
  have hu_half := _root_.LinearPMap.rpow_domain_le_of_le_of_spectralGap
    (isSelfAdjoint_dirichletLaplacian1D a b hab)
    (isNonnegative_dirichletLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_dirichletLaplacian1D a b hab)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hu1
  have hu_add : (u : intervalL2 a b) ∈ ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2 + 1 / 2)).domain := by
    simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using hu1
  have hdu := (dirichletDeriv1D_mem_rpow_domain_iff a b hab (1 / 2)
    ⟨(u : intervalL2 a b), hu_half⟩).2 hu_add
  refine ⟨hu_half, hdu, ?_⟩
  rw [neumannZeroMeanDeriv1D_def, neg_neg,
    rpow_dirichletDeriv1D_eq a b hab (1 / 2) ⟨(u : intervalL2 a b), hu_half⟩ hu_add,
    LinearIsometryEquiv.symm_apply_apply]
  have heq := (_root_.LinearPMap.ext_iff.mp (_root_.LinearPMap.rpow_one
    (isSelfAdjoint_dirichletLaplacian1D a b hab)
    (isNonnegative_dirichletLaplacian1D a b hab))).2
    (hf := hu1) (hg := u.property)
  have h12 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have heq2 : (dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2 + 1 / 2)
      ⟨(u : intervalL2 a b), hu_add⟩ =
      (dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) 1 ⟨(u : intervalL2 a b), hu1⟩ := by
    apply (intervalSineBasis a b hab).repr.injective
    ext n
    rw [(intervalSineBasis a b hab).repr_apply_apply,
      _root_.LinearPMap.inner_eigenbasis_rpow_apply
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab)
        (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab),
      (intervalSineBasis a b hab).repr_apply_apply,
      _root_.LinearPMap.inner_eigenbasis_rpow_apply
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab)
        (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab)]
    dsimp only
    rw [h12]
  exact heq.symm.trans heq2.symm

/-- Factorization of `neumannZeroMeanLaplacian1D` through first-order spatial derivatives:
for `v ∈ dom(A_*)`, `∂_x v ∈ dom(A^{1/2})` and `A_* v = -∂_x^D(∂_x^N v)`. -/
theorem neumannZeroMeanLaplacian1D_eq_neg_dirichletDeriv1D (a b : ℝ) (hab : a < b)
    (v : (neumannZeroMeanLaplacian1D a b hab).domain) :
    ∃ hv_half : (v : intervalZeroMeanL2 a b hab) ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain,
      ∃ hdv : neumannZeroMeanDeriv1D a b hab ⟨(v : intervalZeroMeanL2 a b hab), hv_half⟩ ∈
          ((dirichletLaplacian1D a b hab).rpow
            (isSelfAdjoint_dirichletLaplacian1D a b hab)
            (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain,
        neumannZeroMeanLaplacian1D a b hab v =
          -dirichletDeriv1D a b hab
            ⟨neumannZeroMeanDeriv1D a b hab ⟨(v : intervalZeroMeanL2 a b hab), hv_half⟩, hdv⟩ := by
  have hv1 : (v : intervalZeroMeanL2 a b hab) ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) 1).domain := by
    rw [_root_.LinearPMap.rpow_one]; exact v.property
  have hv_half := _root_.LinearPMap.rpow_domain_le_of_le_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
    (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
    (spectralGap_const_pos hab) (spectralGap_neumannZeroMeanLaplacian1D a b hab)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hv1
  have hv_add : (v : intervalZeroMeanL2 a b hab) ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2 + 1 / 2)).domain := by
    simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using hv1
  have hdv := (neumannZeroMeanDeriv1D_mem_rpow_domain_iff a b hab (1 / 2)
    ⟨(v : intervalZeroMeanL2 a b hab), hv_half⟩).2 hv_add
  refine ⟨hv_half, hdv, ?_⟩
  rw [dirichletDeriv1D_def,
    rpow_neumannZeroMeanDeriv1D_eq a b hab (1 / 2) ⟨(v : intervalZeroMeanL2 a b hab), hv_half⟩
      hv_add,
    map_neg, LinearIsometryEquiv.apply_symm_apply, neg_neg]
  have heq := (_root_.LinearPMap.ext_iff.mp (_root_.LinearPMap.rpow_one
    (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
    (isNonnegative_neumannZeroMeanLaplacian1D a b hab))).2
    (hf := hv1) (hg := v.property)
  have h12 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have heq2 : (neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2 + 1 / 2)
      ⟨(v : intervalZeroMeanL2 a b hab), hv_add⟩ =
      (neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) 1
      ⟨(v : intervalZeroMeanL2 a b hab), hv1⟩ := by
    apply (intervalCosineZeroMeanBasis a b hab).repr.injective
    ext n
    rw [(intervalCosineZeroMeanBasis a b hab).repr_apply_apply,
      _root_.LinearPMap.inner_eigenbasis_rpow_apply
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
        (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab),
      (intervalCosineZeroMeanBasis a b hab).repr_apply_apply,
      _root_.LinearPMap.inner_eigenbasis_rpow_apply
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
        (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab)]
    dsimp only
    rw [h12]
  exact heq.symm.trans heq2.symm

end FractionalIdentities

end IntervalLaplacian

end
