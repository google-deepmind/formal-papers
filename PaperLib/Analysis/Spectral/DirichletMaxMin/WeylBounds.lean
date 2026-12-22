/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Basic

/-!
# Spectral Energy Expansion, Courant–Fischer Enumeration, and Weyl Bounds on `W^{1,2}_0(Ω)`

This module connects any `L²(Ω)`-orthonormal weak Dirichlet Laplacian eigenbasis on an open domain
`Ω ⊆ ℝ^d` to the `W^{1,2}_0(Ω)` Hilbert graph structure and the Courant–Fischer variational
max-min eigenvalues `λ_n(Ω)`, and establishes explicit positive two-sided Weyl polynomial bounds
`c₁ j^{2/d} ≤ λ_j(Ω) ≤ c₂ j^{2/d}` on arbitrary nonempty bounded open domains `Ω ⊆ ℝ^d` (`d ≥ 1`).

## Main declarations

* `TauCeti.PDE.dirichletBilin_eq_mul_dirichletL2Inner_of_eigenbasis`,
  `TauCeti.PDE.dirichletL2Inner_of_eigenbasis`, `TauCeti.PDE.dirichletL2NormSq_of_eigenbasis`,
  `TauCeti.PDE.dirichletEnergy_of_eigenbasis`,
  `TauCeti.PDE.dirichletBilin_eq_zero_of_ne_of_eigenbasis`: `L²` orthonormality and Dirichlet
  form orthogonality of weak Dirichlet eigenbases.
* `TauCeti.PDE.orthonormal_rescaled_eigenbasis`,
  `TauCeti.PDE.orthogonal_span_rescaled_eigenbasis_eq_bot`,
  `TauCeti.PDE.w1p0EigenHilbertBasis`, `TauCeti.PDE.w1p0EigenHilbertBasis_apply`,
  `TauCeti.PDE.w1p0EigenHilbertBasis_repr_apply`, `TauCeti.PDE.dense_span_range_of_eigenbasis`,
  `TauCeti.PDE.hasSum_dirichletEnergy_of_eigenbasis`: the rescaled `HilbertBasis`
  `k ↦ (1 + κ_k)^{-1/2} u_k` of `W^{1,2}_0(Ω)`, density of `span {u_k}` in `W^{1,2}_0(Ω)`, and
  the Dirichlet energy Parseval expansion `∑_k κ_k ⟨e_k, v⟩² = ‖∇v‖²_{L²(Ω)}`.
* `TauCeti.PDE.bessel_dirichletEnergy_sum_le`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_succ_eq_of_eigenbasis`: Bessel-type Dirichlet
  energy inequality and Courant–Fischer variational identification `λ_{k+1}(Ω) = κ_k` for every
  nondecreasing weak Dirichlet eigenbasis.
* `TauCeti.PDE.dirichletVariationalEigenvalue_openBox_succ_eq`,
  `TauCeti.PDE.exists_openBox_dirichletVariationalEigenvalue_eq`,
  `TauCeti.PDE.exists_openBox_variationalEigenvalue_eq`,
  `TauCeti.PDE.openBox_cube_eigenvalue_lower_bound`,
  `TauCeti.PDE.openBox_cube_eigenvalue_upper_bound`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_openBox_cube_bounds`,
  `TauCeti.PDE.exists_weyl_bounds_dirichletVariationalEigenvalue_openBox`: variational enumeration,
  explicit open-cube constants `(π/L)^2` and `4 d (π/L)^2`, and two-sided polynomial Weyl bounds
  on open coordinate boxes `∏_i (a_i, b_i)`.
* `TauCeti.PDE.exists_openCube_subset_of_isOpen_nonempty`,
  `TauCeti.PDE.exists_subset_openCube_of_isBounded`,
  `TauCeti.PDE.exists_weyl_bounds_dirichletVariationalEigenvalue`,
  `TauCeti.PDE.exists_courantHilbert_bounds_dirichletVariationalEigenvalue`,
  `TauCeti.PDE.exists_courantHilbert_bounds_of_hilbertBasis`,
  `TauCeti.PDE.exists_courantHilbert_ratio_bounds_of_hilbertBasis`,
  `TauCeti.PDE.exists_dirichletEigenbasis_laplacian_with_weyl_bounds`: inner/outer cube
  enclosures, two-sided polynomial Weyl bounds `c₁ j^{2/d} ≤ λ_j(Ω) ≤ c₂ j^{2/d}`, consecutive
  eigenvalue ratio bounds, and the complete Dirichlet Laplacian spectral package on any nonempty
  bounded open domain `Ω ⊆ ℝ^d` (`d ≥ 1`).
* `TauCeti.PDE.dirichletVariationalEigenvalue_intervalDomain`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_intervalDomain_zero_one_eq`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_fin_zero`,
  `TauCeti.PDE.not_exists_pos_weyl_lower_bound_fin_zero`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_top_eq_zero`,
  `TauCeti.PDE.not_exists_courantHilbert_lower_bound_top`: exact all-index benchmark on `(a, b)`
  and `(0, 1)`, zero-dimensional sharpness witness for `[NeZero d]`, and whole-space sharpness
  witness showing boundedness is essential.

## References

* Marco Zank, *A note on the space-time variational formulation for the wave equation with
  source term in $L^2(Q)$*, arXiv:2512.23807 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Dirichlet Eigenbasis Orthogonality, `W^{1,2}_0` Hilbert Basis, and Energy Parseval -/

section EigenbasisOrthogonality

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

/-- Weak Dirichlet Laplacian eigenfunctions satisfy
`dirichletBilin (u k) v = kappa k * dirichletL2Inner (u k) v` for every `v ∈ W^{1,2}_0(Ω)`. -/
theorem dirichletBilin_eq_mul_dirichletL2Inner_of_eigenbasis
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (k : ℕ) (v : W1p0 volume Omega 2) :
    dirichletBilin (u k) v = kappa k * dirichletL2Inner (u k) v := by
  rw [dirichletBilin_eq_energyFormH1, heig k v, dirichletL2Inner_def]

/-- `L²(Ω)` orthonormality of a sequence `u : ℕ → W^{1,2}_0(Ω)` whose values form a
`HilbertBasis` of `L²(Ω)`. -/
theorem dirichletL2Inner_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k) (j k : ℕ) :
    dirichletL2Inner (u j) (u k) = if j = k then 1 else 0 := by
  rw [dirichletL2Inner_def, hval j, hval k]
  exact orthonormal_iff_ite.1 basis.orthonormal j k

/-- Each mode `u k` of an `L²(Ω)`-orthonormal eigenbasis has unit squared `L²(Ω)` norm. -/
theorem dirichletL2NormSq_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k) (k : ℕ) :
    dirichletL2NormSq (u k) = 1 := by
  rw [← dirichletL2Inner_self, dirichletL2Inner_of_eigenbasis hval, ite_eq_left rfl]

/-- Each mode `u k` of an `L²(Ω)`-orthonormal Dirichlet eigenbasis has Dirichlet energy
`kappa k`. -/
theorem dirichletEnergy_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (k : ℕ) :
    dirichletEnergy (u k) = kappa k := by
  rw [← dirichletBilin_self, dirichletBilin_eq_mul_dirichletL2Inner_of_eigenbasis heig,
    dirichletL2Inner_self, dirichletL2NormSq_of_eigenbasis hval, mul_one]

/-- Distinct modes of an `L²(Ω)`-orthonormal Dirichlet eigenbasis are orthogonal in the Dirichlet
bilinear form. -/
theorem dirichletBilin_eq_zero_of_ne_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {j k : ℕ} (hjk : j ≠ k) :
    dirichletBilin (u j) (u k) = 0 := by
  rw [dirichletBilin_eq_mul_dirichletL2Inner_of_eigenbasis heig,
    dirichletL2Inner_of_eigenbasis hval, ite_eq_right hjk, mul_zero]

private theorem norm_add_energy_of_jet_add (x y z : W1p0 volume Omega 2)
    (hz : (z : Sobolev1JetLp volume Omega 2) =
      (x : Sobolev1JetLp volume Omega 2) + (y : Sobolev1JetLp volume Omega 2)) :
    dirichletL2NormSq z + dirichletEnergy z =
      (dirichletL2NormSq x + dirichletEnergy x) +
      (dirichletL2NormSq y + dirichletEnergy y) +
      2 * (dirichletL2Inner x y + dirichletBilin x y) := by
  have hxy : z = x + y := Subtype.ext (Subtype.ext hz)
  subst hxy
  have hL2 : dirichletL2NormSq (x + y) =
      dirichletL2NormSq x + 2 * dirichletL2Inner x y + dirichletL2NormSq y := by
    rw [← dirichletL2Inner_self, dirichletL2Inner_add_left, dirichletL2Inner_add_right,
      dirichletL2Inner_add_right, dirichletL2Inner_comm y x, dirichletL2Inner_self,
      dirichletL2Inner_self]
    ring
  have hEn : dirichletEnergy (x + y) =
      dirichletEnergy x + 2 * dirichletBilin x y + dirichletEnergy y := by
    rw [← dirichletBilin_self, dirichletBilin_add_left, dirichletBilin_add_right,
      dirichletBilin_add_right, dirichletBilin_comm y x, dirichletBilin_self,
      dirichletBilin_self]
    ring
  linarith

end EigenbasisOrthogonality

section W1p0HilbertBasis

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private theorem norm_sq_w1p0_eq (u : W1p0 volume Omega 2) :
    ‖u‖ ^ 2 = dirichletL2NormSq u + dirichletEnergy u := by
  rw [← Submodule.norm_coe, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← dirichletL2NormSq_def, ← dirichletEnergy_def]

private theorem inner_w1p0_eq (u v : W1p0 volume Omega 2) :
    ⟪u, v⟫_ℝ = dirichletL2Inner u v + dirichletBilin u v := by
  have hnorm := norm_add_sq_real u v
  rw [norm_sq_w1p0_eq (u + v), norm_sq_w1p0_eq u, norm_sq_w1p0_eq v] at hnorm
  have hadd := norm_add_energy_of_jet_add u v (u + v) rfl
  linarith

private theorem inner_w1p0_eigenbasis_left
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (k : ℕ) (v : W1p0 volume Omega 2) :
    ⟪u k, v⟫_ℝ = (1 + kappa k) * basis.repr (W1p.value (v : W1p volume Omega 2)) k := by
  rw [inner_w1p0_eq, dirichletBilin_eq_mul_dirichletL2Inner_of_eigenbasis heig,
    dirichletL2Inner_def, hval k, ← basis.repr_apply_apply]
  ring

/-- The rescaled eigenfunctions `k ↦ (1 + kappa k)^{-1/2} • u k` are orthonormal in
`W^{1,2}_0(Ω)` with respect to its Sobolev graph inner product. -/
theorem orthonormal_rescaled_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    Orthonormal ℝ (fun k : ℕ ↦ (1 / Real.sqrt (1 + kappa k)) • u k) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [real_inner_smul_left, real_inner_smul_right, inner_w1p0_eigenbasis_left hval heig,
    basis.repr_apply_apply, hval k, orthonormal_iff_ite.1 basis.orthonormal j k]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, mul_one]
    have h1 : 0 < 1 + kappa j := by linarith [hpos j]
    have hsq : Real.sqrt (1 + kappa j) * Real.sqrt (1 + kappa j) = 1 + kappa j :=
      Real.mul_self_sqrt h1.le
    calc 1 / Real.sqrt (1 + kappa j) * (1 / Real.sqrt (1 + kappa j) * (1 + kappa j))
        = (1 + kappa j) / (Real.sqrt (1 + kappa j) * Real.sqrt (1 + kappa j)) := by ring
      _ = 1 := by rw [hsq, div_self h1.ne']
  · rw [ite_eq_right hjk, mul_zero, mul_zero, mul_zero]

/-- The orthogonal complement of `span {(1 + kappa k)^{-1/2} • u k}` in `W^{1,2}_0(Ω)` is
trivial. -/
theorem orthogonal_span_rescaled_eigenbasis_eq_bot
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    (Submodule.span ℝ (Set.range (fun k : ℕ ↦ (1 / Real.sqrt (1 + kappa k)) • u k)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hval0 : W1p.value (v : W1p volume Omega 2) = 0 := by
    apply basis.repr.injective
    rw [map_zero]
    ext k
    rw [FunLike.coe_zero, Pi.zero_apply]
    have hin := (Submodule.mem_orthogonal _ _).1 hv _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [real_inner_smul_left, inner_w1p0_eigenbasis_left hval heig] at hin
    have h1 : 0 < 1 + kappa k := by linarith [hpos k]
    have hfac : 0 < 1 / Real.sqrt (1 + kappa k) := div_pos one_pos (Real.sqrt_pos.2 h1)
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hin).resolve_left hfac.ne')).resolve_left h1.ne'
  refine Subtype.ext (W1p.ext_value ?_)
  rw [hval0, Submodule.coe_zero, map_zero]

/-- **Hilbert basis of `W^{1,2}_0(Ω)` induced by an `L²(Ω)`-orthonormal Dirichlet eigenbasis.**
Rescaling `u k` by `(1 + kappa k)^{-1/2}` produces a `HilbertBasis` of `W^{1,2}_0(Ω)` for its
Sobolev graph inner product `⟪v, w⟫_{L²(Ω)} + ⟪∇v, ∇w⟫_{L²(Ω)}`. -/
def w1p0EigenHilbertBasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    HilbertBasis ℕ ℝ (W1p0 volume Omega 2) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_rescaled_eigenbasis hpos hval heig)
    (orthogonal_span_rescaled_eigenbasis_eq_bot hpos hval heig)

theorem w1p0EigenHilbertBasis_def
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    w1p0EigenHilbertBasis hpos hval heig =
      HilbertBasis.mkOfOrthogonalEqBot
        (orthonormal_rescaled_eigenbasis hpos hval heig)
        (orthogonal_span_rescaled_eigenbasis_eq_bot hpos hval heig) := by rfl

@[simp, grind =]
theorem w1p0EigenHilbertBasis_apply
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (k : ℕ) :
    w1p0EigenHilbertBasis hpos hval heig k = (1 / Real.sqrt (1 + kappa k)) • u k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k

@[simp, grind =]
theorem w1p0EigenHilbertBasis_repr_apply
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (v : W1p0 volume Omega 2) (k : ℕ) :
    (w1p0EigenHilbertBasis hpos hval heig).repr v k =
      Real.sqrt (1 + kappa k) * basis.repr (W1p.value (v : W1p volume Omega 2)) k := by
  rw [HilbertBasis.repr_apply_apply, w1p0EigenHilbertBasis_apply, real_inner_smul_left,
    inner_w1p0_eigenbasis_left hval heig, ← mul_assoc]
  have h1 : 0 < 1 + kappa k := by linarith [hpos k]
  have hsqrt_ne : Real.sqrt (1 + kappa k) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  have hscalar : 1 / Real.sqrt (1 + kappa k) * (1 + kappa k) = Real.sqrt (1 + kappa k) := by
    calc 1 / Real.sqrt (1 + kappa k) * (1 + kappa k)
        = (Real.sqrt (1 + kappa k) * Real.sqrt (1 + kappa k)) / Real.sqrt (1 + kappa k) := by
          rw [Real.mul_self_sqrt h1.le, one_div_mul_eq_div]
      _ = Real.sqrt (1 + kappa k) := mul_div_cancel_right₀ _ hsqrt_ne
  rw [hscalar]

/-- **Dirichlet energy Parseval identity.** Along any `L²(Ω)`-orthonormal weak Dirichlet Laplacian
eigenbasis `(u_k)` with positive eigenvalues `(κ_k)`, every `v ∈ W^{1,2}_0(Ω)` satisfies
`∑_k κ_k ⟨e_k, v⟩_{L²(Ω)}² = dirichletEnergy v`. -/
theorem hasSum_dirichletEnergy_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (v : W1p0 volume Omega 2) :
    HasSum (fun k ↦ kappa k * (basis.repr (W1p.value (v : W1p volume Omega 2)) k) ^ 2)
      (dirichletEnergy v) := by
  let B := w1p0EigenHilbertBasis hpos hval heig
  have hH1 : HasSum
      (fun k ↦ (1 + kappa k) * (basis.repr (W1p.value (v : W1p volume Omega 2)) k) ^ 2)
      (dirichletL2NormSq v + dirichletEnergy v) := by
    have hterm (k : ℕ) :
        ⟪v, B k⟫_ℝ * ⟪B k, v⟫_ℝ =
          (1 + kappa k) * (basis.repr (W1p.value (v : W1p volume Omega 2)) k) ^ 2 := by
      have h1 : 0 ≤ 1 + kappa k := by linarith [hpos k]
      rw [real_inner_comm (B k) v, ← B.repr_apply_apply, ← sq,
        w1p0EigenHilbertBasis_repr_apply, mul_pow, Real.sq_sqrt h1]
    have hlim : ⟪v, v⟫_ℝ = dirichletL2NormSq v + dirichletEnergy v := by
      rw [real_inner_self_eq_norm_sq, norm_sq_w1p0_eq]
    simpa only [hterm, hlim] using B.hasSum_inner_mul_inner v v
  have hL2 : HasSum
      (fun k ↦ (basis.repr (W1p.value (v : W1p volume Omega 2)) k) ^ 2)
      (dirichletL2NormSq v) := by
    let fv := W1p.value (v : W1p volume Omega 2)
    have hterm (k : ℕ) : ⟪fv, basis k⟫_ℝ * ⟪basis k, fv⟫_ℝ = (basis.repr fv k) ^ 2 := by
      rw [real_inner_comm (basis k) fv, ← basis.repr_apply_apply, sq]
    have hlim : ⟪fv, fv⟫_ℝ = dirichletL2NormSq v := by
      rw [real_inner_self_eq_norm_sq, dirichletL2NormSq_def]
    simpa only [hterm, hlim] using basis.hasSum_inner_mul_inner fv fv
  convert hH1.sub hL2 using 1
  · ext k; ring
  · ring

/-- **Density of the algebraic span of a Dirichlet eigenbasis in `W^{1,2}_0(Ω)`.** -/
theorem dense_span_range_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    Dense (Submodule.span ℝ (Set.range u) : Set (W1p0 volume Omega 2)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  have hval0 : W1p.value (v : W1p volume Omega 2) = 0 := by
    apply basis.repr.injective
    rw [map_zero]
    ext k
    rw [FunLike.coe_zero, Pi.zero_apply]
    have hin := (Submodule.mem_orthogonal _ _).1 hv _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [inner_w1p0_eigenbasis_left hval heig] at hin
    have h1 : 0 < 1 + kappa k := by linarith [hpos k]
    exact (mul_eq_zero.1 hin).resolve_left h1.ne'
  refine Subtype.ext (W1p.ext_value ?_)
  rw [hval0, Submodule.coe_zero, map_zero]

end W1p0HilbertBasis

section VariationalIdentification

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

private theorem norm_sq_map_sum_smul {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (T : V →ₗ[ℝ] H) (Φ : Fin N → V) (c : Fin N → ℝ) :
    ‖T (∑ j, c j • Φ j)‖ ^ 2 = ∑ j, ∑ k, c j * c k * ⟪T (Φ j), T (Φ k)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_left, inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, real_inner_smul_right]; ring

private theorem dirichletL2NormSq_sum_smul_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    {N : ℕ} (c : Fin N → ℝ) :
    dirichletL2NormSq (∑ i : Fin N, c i • u i.val) = ∑ i : Fin N, (c i) ^ 2 := by
  have hsum : dirichletL2NormSq (∑ i : Fin N, c i • u i.val) =
      ∑ i : Fin N, ∑ j : Fin N, c i * c j * dirichletL2Inner (u i.val) (u j.val) := by
    simpa only [ContinuousLinearMap.coe_coe, W1p0.valueL_apply, ← dirichletL2NormSq_def,
      ← dirichletL2Inner_def] using
      norm_sq_map_sum_smul (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap
        (fun i : Fin N ↦ u i.val) c
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim),
    dirichletL2Inner_of_eigenbasis hval, ite_eq_left rfl]
  · ring
  · rw [dirichletL2Inner_of_eigenbasis hval, ite_eq_right (Fin.val_ne_of_ne hji.symm), mul_zero]

private theorem dirichletEnergy_sum_smul_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {N : ℕ} (c : Fin N → ℝ) :
    dirichletEnergy (∑ i : Fin N, c i • u i.val) = ∑ i : Fin N, (c i) ^ 2 * kappa i.val := by
  have hsum : dirichletEnergy (∑ i : Fin N, c i • u i.val) =
      ∑ i : Fin N, ∑ j : Fin N, c i * c j * dirichletBilin (u i.val) (u j.val) := by
    simpa only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.coe_subtype, ← dirichletEnergy_def, ← dirichletBilin_def] using
      norm_sq_map_sum_smul
        ((W1p.gradient (mu := volume) (Omega := Omega) (p := 2)).toLinearMap.comp
          (w1p0Submodule volume Omega 2).toSubmodule.subtype)
        (fun i : Fin N ↦ u i.val) c
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim),
    dirichletBilin_self, dirichletEnergy_of_eigenbasis hval heig]
  · ring
  · rw [dirichletBilin_eq_zero_of_ne_of_eigenbasis hval heig (Fin.val_ne_of_ne hji.symm), mul_zero]

private theorem exists_nonzero_mem_inter_ker_abstract {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : Submodule ℝ V} [FiniteDimensional ℝ L] {m : ℕ} (hm : m < Module.finrank ℝ L)
    (F : V →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ w ∈ L, w ≠ 0 ∧ w ∈ LinearMap.ker F := by
  let G : L →ₗ[ℝ] (Fin m → ℝ) := F.comp L.subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker G
  have hrg : Module.finrank ℝ (LinearMap.range G) ≤ m :=
    (Submodule.finrank_le _).trans_eq (by simp)
  have : Nontrivial (LinearMap.ker G) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨⟨w, hwL⟩, hwG⟩, hwne⟩ := exists_ne (0 : LinearMap.ker G)
  exact ⟨w, hwL, fun h ↦ hwne (Subtype.ext (Subtype.ext h)),
    by simpa [G, LinearMap.mem_ker] using hwG⟩

private theorem eq_sSup_of_forall_le_of_mem_ge {S : Set ℝ} {c m₀ : ℝ}
    (hupper : ∀ m ∈ S, m ≤ c) (hm₀ : m₀ ∈ S) (hlower : c ≤ m₀) :
    sSup S = c :=
  le_antisymm (csSup_le ⟨m₀, hm₀⟩ hupper) (hlower.trans (le_csSup ⟨c, hupper⟩ hm₀))

private theorem dirichletBilin_zero_left (v : W1p0 volume Omega 2) :
    dirichletBilin 0 v = 0 := by
  simpa only [zero_smul, zero_mul] using
    dirichletBilin_smul_left (0 : ℝ) (0 : W1p0 volume Omega 2) v

private theorem dirichletBilin_sum_smul_left {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → W1p0 volume Omega 2) (v : W1p0 volume Omega 2) :
    dirichletBilin (∑ k ∈ s, c k • f k) v = ∑ k ∈ s, c k * dirichletBilin (f k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dirichletBilin_zero_left]
  | insert k s hks ih =>
    rw [Finset.sum_insert hks, dirichletBilin_add_left, dirichletBilin_smul_left,
      Finset.sum_insert hks, ih]

private theorem dirichletBilin_sum_smul_right {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : W1p0 volume Omega 2) (f : ι → W1p0 volume Omega 2) :
    dirichletBilin v (∑ k ∈ s, c k • f k) = ∑ k ∈ s, c k * dirichletBilin v (f k) := by
  rw [dirichletBilin_comm, dirichletBilin_sum_smul_left]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dirichletBilin_comm]

private theorem dirichletEnergy_add_neg_smul_eq (v w : W1p0 volume Omega 2) :
    dirichletEnergy (v + (-1 : ℝ) • w) =
      dirichletEnergy v - 2 * dirichletBilin v w + dirichletBilin w w := by
  let gv := W1p.gradient (v : W1p volume Omega 2)
  let gw := W1p.gradient (w : W1p volume Omega 2)
  have hgrad : W1p.gradient ((v + (-1 : ℝ) • w : W1p0 volume Omega 2) : W1p volume Omega 2) =
      gv + (-1 : ℝ) • gw := by
    rw [Submodule.coe_add, SetLike.val_smul, map_add, map_smul]
  have hvv : dirichletEnergy v = ⟪gv, gv⟫_ℝ := by rw [← dirichletBilin_self, dirichletBilin_def]
  have hvw : dirichletBilin v w = ⟪gv, gw⟫_ℝ := dirichletBilin_def v w
  have hww : dirichletBilin w w = ⟪gw, gw⟫_ℝ := dirichletBilin_def w w
  rw [← dirichletBilin_self, dirichletBilin_def, hgrad, hvv, hvw, hww, inner_add_left,
    inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm gw gv]
  ring

/-- **Bessel-type Dirichlet energy inequality**: for any weak $H^1_0(\Omega)$ Dirichlet eigenbasis
`(basis, κ, u)` and any `v ∈ W^{1,2}_0(Ω)`, the partial energy sum
`∑ k < N, κ k * ⟪basis k, v⟫_{L²(Ω)}^2` is bounded above by `dirichletEnergy v`. -/
theorem bessel_dirichletEnergy_sum_le
    (basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪basis k, W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (v : W1p0 volume Omega 2) (N : ℕ) :
    ∑ k ∈ Finset.range N, kappa k * (basis.repr (W1p.value (v : W1p volume Omega 2)) k) ^ 2 ≤
      dirichletEnergy v := by
  have heig' : ∀ (k : ℕ) (w : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (w : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (w : W1p volume Omega 2)⟫_ℝ :=
    fun k w ↦ by simpa only [hval k] using heig k w
  let c : ℕ → ℝ := fun k ↦ basis.repr (W1p.value (v : W1p volume Omega 2)) k
  let w : W1p0 volume Omega 2 := ∑ k ∈ Finset.range N, c k • u k
  have hvw : dirichletBilin v w = ∑ k ∈ Finset.range N, kappa k * (c k) ^ 2 := by
    rw [dirichletBilin_sum_smul_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dirichletBilin_comm, dirichletBilin_eq_mul_dirichletL2Inner_of_eigenbasis heig' k v,
      dirichletL2Inner_def, hval k, ← basis.repr_apply_apply]
    dsimp only [c]; ring
  have hww : dirichletBilin w w = ∑ k ∈ Finset.range N, kappa k * (c k) ^ 2 := by
    rw [dirichletBilin_sum_smul_left]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [dirichletBilin_sum_smul_right]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
        rw [dirichletBilin_eq_zero_of_ne_of_eigenbasis hval heig' hkj.symm, mul_zero])
      (fun h ↦ (h hj).elim), dirichletBilin_self, dirichletEnergy_of_eigenbasis hval heig']
    ring
  have hdiff : dirichletEnergy (v + (-1 : ℝ) • w) =
      dirichletEnergy v - ∑ k ∈ Finset.range N, kappa k * (c k) ^ 2 := by
    rw [dirichletEnergy_add_neg_smul_eq v w, hvw, hww]; ring
  linarith [dirichletEnergy_nonneg (v + (-1 : ℝ) • w), hdiff]

/-- **Variational identification for weak `W^{1,2}_0(Ω)` Dirichlet eigenbases**: if `basis` is a
Hilbert basis of `L²(Ω)` represented by weak eigenfunctions `u_k` with nondecreasing eigenvalues
`κ_k`, then `dirichletVariationalEigenvalue Ω (n + 1) = κ_n` for every `n ∈ ℕ`. -/
theorem dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis
    (basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hmono : Monotone kappa)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪basis k, W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (n : ℕ) :
    dirichletVariationalEigenvalue Omega (n + 1) = kappa n := by
  have heig' : ∀ (k : ℕ) (w : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (w : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (w : W1p volume Omega 2)⟫_ℝ :=
    fun k w ↦ by simpa only [hval k] using heig k w
  let Φ : Fin (n + 1) → W1p0 volume Omega 2 := fun i ↦ u i.val
  let L : Submodule ℝ (W1p0 volume Omega 2) := Submodule.span ℝ (Set.range Φ)
  have : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
  have hli : LinearIndependent ℝ Φ :=
    linearIndependent_of_almostOrthonormalL2 (ε₀ := 0) le_rfl (by simp) fun i j ↦ by
      rw [dirichletL2Inner_of_eigenbasis hval]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
        simp [hij, hne]
  have hrank : Module.finrank ℝ L = n + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hRayL : ∀ w ∈ L, w ≠ 0 → dirichletRayleighQuotient w ≤ kappa n := by
    intro w hwL hw0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hwL
    rw [dirichletRayleighQuotient_def, div_le_iff₀ (dirichletL2NormSq_pos_iff.2 hw0),
      dirichletEnergy_sum_smul_eigenbasis hval heig' c,
      dirichletL2NormSq_sum_smul_eigenbasis hval c, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (kappa n)]
    exact mul_le_mul_of_nonneg_left (hmono (Nat.lt_succ_iff.1 i.isLt)) (sq_nonneg _)
  let F : W1p0 volume Omega 2 →ₗ[ℝ] (Fin ((n + 1) - 1) → ℝ) :=
    { toFun := fun w i ↦ dirichletL2Inner (u i.val) w
      map_add' := fun x y ↦ by ext i; exact dirichletL2Inner_add_right (u i.val) x y
      map_smul' := fun r x ↦ by ext i; exact dirichletL2Inner_smul_right r (u i.val) x }
  have hun_ker : u n ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker]
    ext i
    change dirichletL2Inner (u i.val) (u n) = 0
    rw [dirichletL2Inner_of_eigenbasis hval, ite_eq_right (by omega)]
  have hun_ne0 : u n ≠ 0 :=
    dirichletL2NormSq_pos_iff.1 (by rw [dirichletL2NormSq_of_eigenbasis hval]; exact zero_lt_one)
  have hkerF : (LinearMap.ker F : Set (W1p0 volume Omega 2)).Nontrivial :=
    ⟨u n, hun_ker, 0, (LinearMap.ker F).zero_mem, hun_ne0⟩
  have hker_ge : kappa n ≤ subspaceRayleighInf (LinearMap.ker F) := by
    refine le_subspaceRayleighInf hkerF fun v hvF hv0 ↦ ?_
    rw [dirichletRayleighQuotient_def, le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hv0)]
    let fv := W1p.value (v : W1p volume Omega 2)
    have hc_lt : ∀ k : ℕ, k < n → basis.repr fv k = 0 := fun k hk ↦ by
      have hFv := congrFun (LinearMap.mem_ker.1 hvF) ⟨k, by omega⟩
      simpa only [F, LinearMap.coe_mk, AddHom.coe_mk, dirichletL2Inner_def, hval k,
        ← basis.repr_apply_apply, Pi.zero_apply] using hFv
    have hsum_le (N : ℕ) :
        kappa n * ∑ k ∈ Finset.range N, (basis.repr fv k) ^ 2 ≤ dirichletEnergy v := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
        (bessel_dirichletEnergy_sum_le basis hval heig v N)
      by_cases hk : k < n
      · change kappa n * (basis.repr fv k) ^ 2 ≤ kappa k * (basis.repr fv k) ^ 2
        rw [hc_lt k hk]; simp
      · exact mul_le_mul_of_nonneg_right (hmono (not_lt.1 hk)) (sq_nonneg _)
    have hparseval := basis.hasSum_norm_inner_sq fv
    have hsum_eq : (fun N : ℕ ↦ kappa n * ∑ k ∈ Finset.range N, (basis.repr fv k) ^ 2) =
        fun N : ℕ ↦ kappa n * ∑ k ∈ Finset.range N, ‖⟪basis k, fv⟫_ℝ‖ ^ 2 := by
      ext N
      refine congrArg (kappa n * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    have htend : Tendsto (fun N : ℕ ↦ kappa n * ∑ k ∈ Finset.range N, (basis.repr fv k) ^ 2)
        atTop (𝓝 (kappa n * dirichletL2NormSq v)) := by
      rw [hsum_eq, dirichletL2NormSq_def]
      exact tendsto_const_nhds.mul hparseval.tendsto_sum_nat
    exact le_of_tendsto htend (Eventually.of_forall hsum_le)
  rw [dirichletVariationalEigenvalue_def]
  refine eq_sSup_of_forall_le_of_mem_ge (fun m hm ↦ hm.elim fun F' hF' ↦ hF'.2 ▸ ?_)
    ⟨F, hkerF, rfl⟩ hker_ge
  obtain ⟨w, hwL, hw0, hwF'⟩ := exists_nonzero_mem_inter_ker_abstract
    (L := L) (by omega) F'
  exact (subspaceRayleighInf_le hwF' hw0).trans (hRayL w hwL hw0)

/-- **Courant–Fischer variational identification.** Along any `L²(Ω)`-orthonormal weak Dirichlet
Laplacian eigenbasis `(u_k)` with positive nondecreasing eigenvalues `κ_0 ≤ κ_1 ≤ ⋯`, the
`(k + 1)`-st variational max-min Dirichlet eigenvalue equals `κ_k` for every `k : ℕ`. -/
theorem dirichletVariationalEigenvalue_succ_eq_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k) (hmono : Monotone kappa)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (k : ℕ) :
    dirichletVariationalEigenvalue Omega (k + 1) = kappa k := by
  let _ := hpos
  exact dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis basis hmono hval
    (fun m v ↦ by simpa only [hval m] using heig m v) k

end VariationalIdentification

/-! ### Variational Enumeration and Two-Sided Weyl Bounds on Open Coordinate Boxes -/

section OpenBoxWeyl

/-- Variational identification of `TauCeti.PDE.dirichletVariationalEigenvalue` on an arbitrary
nonempty open coordinate box along any nondecreasing `ℕ`-enumeration `e` of
`TauCeti.PDE.openBoxDirichletEigenvalue`. -/
theorem dirichletVariationalEigenvalue_openBox_succ_eq {d : ℕ}
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {e : ℕ ≃ (Fin d → ℕ)} (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e)) (n : ℕ) :
    dirichletVariationalEigenvalue (openBox a b) (n + 1) =
      (openBoxDirichletEigenvalue a b ∘ e) n := by
  let B₀ := openBoxSineHilbertBasis hab
  let B : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d))))) :=
    HilbertBasis.mk (B₀.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, B₀.dense_span])
  have hB : ∀ k, B k = B₀ (e k) := fun k ↦ by
    simp only [B, HilbertBasis.coe_mk, Function.comp_apply]
  choose u hu_val hu_eig using fun k ↦ exists_w1p0_openBoxSineHilbertBasis hab (e k)
  refine dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis B hmono
    (fun k ↦ (hu_val k).trans (hB k).symm) (fun k v ↦ ?_) n
  rw [hu_eig k v, hu_val k, ← hB k, Function.comp_apply]

/-- Existence of a monotone `ℕ`-enumeration of the open-box Dirichlet sine Hilbert basis matching
`TauCeti.PDE.dirichletVariationalEigenvalue` at every index `n + 1`. -/
theorem exists_openBox_dirichletVariationalEigenvalue_eq {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ∃ (e : ℕ ≃ (Fin d → ℕ))
      (B : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))))),
      Monotone (openBoxDirichletEigenvalue a b ∘ e) ∧
      Tendsto (openBoxDirichletEigenvalue a b ∘ e) atTop atTop ∧
      (∀ n, B n = openBoxSineHilbertBasis hab (e n)) ∧
      ∀ n, dirichletVariationalEigenvalue (openBox a b) (n + 1) =
        (openBoxDirichletEigenvalue a b ∘ e) n := by
  obtain ⟨e, B, hmono, htend, hB, _⟩ := exists_openBoxSineHilbertBasis_nat_monotone hab
  exact ⟨e, B, hmono, htend, hB, fun n ↦ dirichletVariationalEigenvalue_openBox_succ_eq hab hmono n⟩

/-- **Courant–Fischer enumeration on an open coordinate box.** For `d ≥ 1` and `a_i < b_i`, there
is a bijection `e : ℕ ≃ (Fin d → ℕ)` ordering `openBoxDirichletEigenvalue a b` nondecreasingly
such that `dirichletVariationalEigenvalue (openBox a b) (k + 1) = openBoxDirichletEigenvalue a b
(e k)` for every `k : ℕ`. -/
theorem exists_openBox_variationalEigenvalue_eq {d : ℕ} [NeZero d] {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, a i < b i) :
    ∃ e : ℕ ≃ (Fin d → ℕ),
      Monotone (openBoxDirichletEigenvalue a b ∘ e) ∧
      ∀ k : ℕ,
        dirichletVariationalEigenvalue (openBox a b) (k + 1) =
          openBoxDirichletEigenvalue a b (e k) := by
  obtain ⟨e, _, hmono, _, _, heq⟩ := exists_openBox_dirichletVariationalEigenvalue_eq hab
  exact ⟨e, hmono, heq⟩

private theorem card_piFinset_range (d M : ℕ) :
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range M).card = M ^ d := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_range]

private theorem openBoxDirichletEigenvalue_cube_eq {d : ℕ}
    {a b : Fin d → ℝ} {L : ℝ} (hcube : ∀ i, b i - a i = L) (k : Fin d → ℕ) :
    openBoxDirichletEigenvalue a b k =
      (Real.pi / L) ^ 2 * ∑ i : Fin d, ((k i + 1 : ℕ) : ℝ) ^ 2 := by
  rw [openBoxDirichletEigenvalue_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcube i]
  ring

private theorem openBox_eigenvalue_lower_bound_of_le {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {α : ℝ} (hα_pos : 0 < α)
    (hΛ_lower : ∀ m : Fin d → ℕ,
      α * ∑ i : Fin d, ((m i + 1 : ℕ) : ℝ) ^ 2 ≤ openBoxDirichletEigenvalue a b m)
    {e : ℕ ≃ (Fin d → ℕ)} (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e)) (n : ℕ) :
    α * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤ (openBoxDirichletEigenvalue a b ∘ e) n := by
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  let R : ℝ := (openBoxDirichletEigenvalue a b ∘ e) n
  have hR_pos : 0 < R := openBoxDirichletEigenvalue_pos hab (e n)
  let M : ℕ := Nat.floor (Real.sqrt (R / α))
  have hsub : (Finset.range (n + 1)).image e ⊆
      Fintype.piFinset (fun _ : Fin d ↦ Finset.range M) := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hj_le : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hRj : openBoxDirichletEigenvalue a b (e j) ≤ R := hmono hj_le
    have hcoord : α * ((e j i + 1 : ℕ) : ℝ) ^ 2 ≤ R := by
      have hsingle : ((e j i + 1 : ℕ) : ℝ) ^ 2 ≤ ∑ l : Fin d, ((e j l + 1 : ℕ) : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun l : Fin d ↦ ((e j l + 1 : ℕ) : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact (mul_le_mul_of_nonneg_left hsingle hα_pos.le).trans ((hΛ_lower (e j)).trans hRj)
    have hsq : ((e j i + 1 : ℕ) : ℝ) ^ 2 ≤ R / α := (le_div_iff₀ hα_pos).2 (by linarith)
    exact Nat.lt_of_succ_le (Nat.le_floor (Real.le_sqrt_of_sq_le hsq))
  have hcard : n + 1 ≤ M ^ d := by
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ e.injective, Finset.card_range,
      card_piFinset_range] at h1
  have hcast : (n + 1 : ℝ) ≤ (Real.sqrt (R / α)) ^ d := by
    have h1 : (n + 1 : ℝ) ≤ (M : ℝ) ^ d := by exact_mod_cast hcard
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg M) (Nat.floor_le (Real.sqrt_nonneg _)) d)
  have hrpow : (n + 1 : ℝ) ^ (2 / (d : ℝ)) ≤ R / α := by
    calc (n + 1 : ℝ) ^ (2 / (d : ℝ))
        ≤ ((Real.sqrt (R / α)) ^ d) ^ (2 / (d : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hcast (by positivity)
      _ = (Real.sqrt (R / α)) ^ ((d : ℝ) * (2 / (d : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
      _ = (Real.sqrt (R / α)) ^ (2 : ℝ) := by rw [mul_div_cancel₀ _ hd_rpos.ne']
      _ = R / α := by rw [Real.rpow_two, Real.sq_sqrt (div_nonneg hR_pos.le hα_pos.le)]
  rw [mul_comm]
  exact (le_div_iff₀ hα_pos).1 hrpow

private theorem openBox_eigenvalue_upper_bound_of_le {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} {β : ℝ} (hβ_nn : 0 ≤ β)
    (hΛ_upper : ∀ m : Fin d → ℕ,
      openBoxDirichletEigenvalue a b m ≤ β * ∑ i : Fin d, ((m i + 1 : ℕ) : ℝ) ^ 2)
    {e : ℕ ≃ (Fin d → ℕ)} (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e)) (n : ℕ) :
    (openBoxDirichletEigenvalue a b ∘ e) n ≤
      4 * (d : ℝ) * β * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
  have hd_pos : 0 < d := NeZero.pos d
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  let x : ℝ := (n + 1 : ℝ) ^ (1 / (d : ℝ))
  have hx_nn : 0 ≤ x := by positivity
  let N : ℕ := Nat.floor x + 1
  have hxd_lt : (n + 1 : ℝ) < (N : ℝ) ^ d := by
    have hlt : x < (N : ℝ) := by
      dsimp only [N]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one x
    calc (n + 1 : ℝ)
        = x ^ (d : ℝ) := by
          dsimp only [x]
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n + 1),
            one_div_mul_cancel hd_rpos.ne', Real.rpow_one]
      _ = x ^ d := Real.rpow_natCast x d
      _ < (N : ℝ) ^ d := pow_lt_pow_left₀ hlt hx_nn hd_pos.ne'
  have hn_lt_Nd : n < N ^ d := by
    have hn1 : n + 1 < N ^ d := by exact_mod_cast hxd_lt
    omega
  let TN : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d ↦ Finset.range N)
  let PN : Finset ℕ := TN.map e.symm.toEmbedding
  have hnot_sub : ¬ PN ⊆ Finset.range n := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, card_piFinset_range, Finset.card_range] at hle
    omega
  obtain ⟨k, hkPN, hk_not⟩ := Finset.not_subset.1 hnot_sub
  have hn_le_k : n ≤ k := not_lt.1 (by simpa only [Finset.mem_range] using hk_not)
  obtain ⟨m, hmTN, hmk⟩ := Finset.mem_map.1 hkPN
  have hek_eq : e k = m := by rw [← hmk]; exact e.apply_symm_apply m
  have hek_le (i : Fin d) : ((e k i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    have hlt : m i < N := Finset.mem_range.1 ((Fintype.mem_piFinset.1 hmTN) i)
    rw [hek_eq]
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hN_le : (N : ℝ) ≤ 2 * x := by
    have h1 : (1 : ℝ) ≤ x := Real.one_le_rpow (by exact_mod_cast Nat.succ_pos n) (by positivity)
    dsimp only [N]; rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hx_nn]
  have hN_sq : (N : ℝ) ^ 2 ≤ 4 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
    calc (N : ℝ) ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2
      _ = 4 * (x ^ (2 : ℝ)) := by rw [mul_pow, ← Real.rpow_two x]; norm_num
      _ = 4 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
          dsimp only [x]
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n + 1),
            show (1 : ℝ) / (d : ℝ) * 2 = 2 / (d : ℝ) by ring]
  calc (openBoxDirichletEigenvalue a b ∘ e) n
      ≤ openBoxDirichletEigenvalue a b (e k) := hmono hn_le_k
    _ ≤ β * ∑ i : Fin d, ((e k i + 1 : ℕ) : ℝ) ^ 2 := hΛ_upper (e k)
    _ ≤ β * ∑ _ : Fin d, (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (hek_le i) 2)
          hβ_nn
    _ = β * ((d : ℝ) * (N : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ β * ((d : ℝ) * (4 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_sq hd_rpos.le) hβ_nn
    _ = 4 * (d : ℝ) * β * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by ring

/-- **Lower Courant–Hilbert Weyl bound on an open cube**: for an open cube `openBox a b` in
`ℝ^d` (`d ≥ 1`) of side length `L > 0` and any monotone enumeration `e` of its Dirichlet
eigenvalues, `(π / L)^2 * (n + 1)^{2/d} ≤ (λ ∘ e)(n)` for every `n ∈ ℕ`. -/
theorem openBox_cube_eigenvalue_lower_bound {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} {L : ℝ} (hL : 0 < L) (hcube : ∀ i, b i - a i = L)
    {e : ℕ ≃ (Fin d → ℕ)} (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e)) (n : ℕ) :
    (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤
      (openBoxDirichletEigenvalue a b ∘ e) n :=
  openBox_eigenvalue_lower_bound_of_le
    (fun i ↦ sub_pos.1 (by rw [hcube i]; exact hL))
    (sq_pos_of_pos (div_pos Real.pi_pos hL))
    (fun m ↦ le_of_eq (openBoxDirichletEigenvalue_cube_eq hcube m).symm)
    hmono n

/-- **Upper Courant–Hilbert Weyl bound on an open cube**: for an open cube `openBox a b` in
`ℝ^d` (`d ≥ 1`) of side length `L > 0` and any monotone enumeration `e` of its Dirichlet
eigenvalues, `(λ ∘ e)(n) ≤ 4 * d * (π / L)^2 * (n + 1)^{2/d}` for every `n ∈ ℕ`. -/
theorem openBox_cube_eigenvalue_upper_bound {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} {L : ℝ} (_hL : 0 < L) (hcube : ∀ i, b i - a i = L)
    {e : ℕ ≃ (Fin d → ℕ)} (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e)) (n : ℕ) :
    (openBoxDirichletEigenvalue a b ∘ e) n ≤
      4 * (d : ℝ) * (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) :=
  openBox_eigenvalue_upper_bound_of_le
    (sq_nonneg _)
    (fun m ↦ le_of_eq (openBoxDirichletEigenvalue_cube_eq hcube m))
    hmono n

/-- **Two-sided Courant–Hilbert Weyl bounds for `dirichletVariationalEigenvalue` on an open cube**:
`(π / L)^2 * (n + 1)^{2/d} ≤ λ_{n+1}(Q) ≤ 4 * d * (π / L)^2 * (n + 1)^{2/d}`. -/
theorem dirichletVariationalEigenvalue_openBox_cube_bounds {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} {L : ℝ} (hL : 0 < L) (hcube : ∀ i, b i - a i = L) (n : ℕ) :
    (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤
      dirichletVariationalEigenvalue (openBox a b) (n + 1) ∧
    dirichletVariationalEigenvalue (openBox a b) (n + 1) ≤
      4 * (d : ℝ) * (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
  have hab : ∀ i, a i < b i := fun i ↦ sub_pos.1 (by rw [hcube i]; exact hL)
  obtain ⟨e, _, hmono, _, _, heq⟩ := exists_openBox_dirichletVariationalEigenvalue_eq hab
  rw [heq n]
  exact ⟨openBox_cube_eigenvalue_lower_bound hL hcube hmono n,
    openBox_cube_eigenvalue_upper_bound hL hcube hmono n⟩

/-- **Two-sided polynomial Weyl bounds on an open coordinate box.** For `d ≥ 1` and `a_i < b_i`,
there exist constants `c₁, c₂ > 0` such that
`c₁ * j ^ (2 / d) ≤ dirichletVariationalEigenvalue (openBox a b) j ≤ c₂ * j ^ (2 / d)`
for every `j ≥ 1`. -/
theorem exists_weyl_bounds_dirichletVariationalEigenvalue_openBox {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} (hab : ∀ i : Fin d, a i < b i) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ j : ℕ, 1 ≤ j →
        c₁ * (j : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤
          dirichletVariationalEigenvalue (openBox a b) j ∧
        dirichletVariationalEigenvalue (openBox a b) j ≤
          c₂ * (j : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  obtain ⟨e, hmono, hvar⟩ := exists_openBox_variationalEigenvalue_eq hab
  let Lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ b i - a i)
  let Lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ b i - a i)
  have hLmin_pos : 0 < Lmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ sub_pos.2 (hab i)
  have hLmin_le (i : Fin d) : Lmin ≤ b i - a i :=
    Finset.inf'_le (fun j : Fin d ↦ b j - a j) (Finset.mem_univ i)
  have hle_Lmax (i : Fin d) : b i - a i ≤ Lmax :=
    Finset.le_sup' (fun j : Fin d ↦ b j - a j) (Finset.mem_univ i)
  have hLmax_pos : 0 < Lmax := hLmin_pos.trans_le ((hLmin_le 0).trans (hle_Lmax 0))
  let α : ℝ := (π / Lmax) ^ 2
  let β : ℝ := (π / Lmin) ^ 2
  have hα_pos : 0 < α := sq_pos_of_pos (div_pos Real.pi_pos hLmax_pos)
  have hβ_pos : 0 < β := sq_pos_of_pos (div_pos Real.pi_pos hLmin_pos)
  have hΛ_lower (m : Fin d → ℕ) :
      α * ∑ i : Fin d, ((m i + 1 : ℕ) : ℝ) ^ 2 ≤ openBoxDirichletEigenvalue a b m := by
    rw [openBoxDirichletEigenvalue_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiv : π / Lmax ≤ π / (b i - a i) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (sub_pos.2 (hab i)) (hle_Lmax i)
    calc (π / Lmax) ^ 2 * ((m i + 1 : ℕ) : ℝ) ^ 2
        = ((π / Lmax) * ((m i + 1 : ℕ) : ℝ)) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ ((π / (b i - a i)) * ((m i + 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)) 2
      _ = (((m i + 1 : ℕ) : ℝ) * π / (b i - a i)) ^ 2 := by ring
  have hΛ_upper (m : Fin d → ℕ) :
      openBoxDirichletEigenvalue a b m ≤ β * ∑ i : Fin d, ((m i + 1 : ℕ) : ℝ) ^ 2 := by
    rw [openBoxDirichletEigenvalue_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hba : 0 < b i - a i := sub_pos.2 (hab i)
    have hdiv : π / (b i - a i) ≤ π / Lmin :=
      div_le_div_of_nonneg_left Real.pi_pos.le hLmin_pos (hLmin_le i)
    calc (((m i + 1 : ℕ) : ℝ) * π / (b i - a i)) ^ 2
        = ((π / (b i - a i)) * ((m i + 1 : ℕ) : ℝ)) ^ 2 := by ring
      _ ≤ ((π / Lmin) * ((m i + 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)) 2
      _ = (π / Lmin) ^ 2 * ((m i + 1 : ℕ) : ℝ) ^ 2 := mul_pow _ _ 2
  refine ⟨α, 4 * (d : ℝ) * β, hα_pos, by positivity, fun j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [hvar k, Nat.cast_add, Nat.cast_one]
  exact ⟨openBox_eigenvalue_lower_bound_of_le hab hα_pos hΛ_lower hmono k,
    openBox_eigenvalue_upper_bound_of_le hβ_pos.le hΛ_upper hmono k⟩

end OpenBoxWeyl

/-! ### Two-Sided Weyl Bounds and Eigenbasis Package on Bounded Open Domains -/

section DomainWeyl

/-- Every nonempty open set `Ω ⊆ ℝ^d` contains a nonempty open coordinate cube `openBox a b ≤ Ω`
of positive side length `L > 0`. -/
theorem exists_openCube_subset_of_isOpen_nonempty {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ (a b : Fin d → ℝ) (L : ℝ), 0 < L ∧ (∀ i, b i - a i = L) ∧ openBox a b ≤ Omega := by
  obtain ⟨x₀, hx₀⟩ := hOmega
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  let r : ℝ := ε / ((d : ℝ) + 1)
  have hr : 0 < r := by positivity
  refine ⟨fun i ↦ x₀ i - r, fun i ↦ x₀ i + r, 2 * r, by positivity, fun i ↦ by ring,
    fun x hx ↦ hball ?_⟩
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  refine (Real.sqrt_lt' hε).2 ?_
  have hterm : ∀ i : Fin d, ‖(x - x₀) i‖ ^ 2 ≤ r ^ 2 := fun i ↦ by
    have hxi := (mem_openBox_iff _ _ _).1 hx i
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    exact sq_le_sq.2 (by rw [abs_of_pos hr]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  have hsum : ∑ i : Fin d, ‖(x - x₀) i‖ ^ 2 ≤ (d : ℝ) * r ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hlt : (d : ℝ) * r ^ 2 < ε ^ 2 := by
    have hr_sq : r ^ 2 * ((d : ℝ) + 1) ^ 2 = ε ^ 2 := by dsimp only [r]; field_simp
    have hdl : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
    calc (d : ℝ) * r ^ 2
        < ((d : ℝ) + 1) ^ 2 * r ^ 2 := mul_lt_mul_of_pos_right hdl (sq_pos_of_pos hr)
      _ = ε ^ 2 := by linarith
  exact hsum.trans_lt hlt

/-- Every bounded open set `Ω ⊆ ℝ^d` is contained in a nonempty open coordinate cube
`Ω ≤ openBox a b` of positive side length `L > 0`. -/
theorem exists_subset_openCube_of_isBounded {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (a b : Fin d → ℝ) (L : ℝ), 0 < L ∧ (∀ i, b i - a i = L) ∧ Omega ≤ openBox a b := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hOmega
  let r : ℝ := max R 0 + 1
  have hr : 0 < r := by positivity
  refine ⟨fun _ ↦ -r, fun _ ↦ r, 2 * r, by positivity, fun _ ↦ by ring,
    fun x hx ↦ (mem_openBox_iff _ _ _).2 fun i ↦ ?_⟩
  have hnorm : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hx
  have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hlt : |x i| < r :=
    hi.trans_lt (hnorm.trans_lt (lt_add_of_le_of_pos (le_max_left R 0) zero_lt_one))
  exact abs_lt.1 hlt

/-- **Two-sided Weyl polynomial bounds on nonempty bounded open domains.** For `d ≥ 1` and any
nonempty bounded open set `Ω ⊆ ℝ^d`, there exist constants `c₁, c₂ > 0` such that
`c₁ * j ^ (2 / d) ≤ dirichletVariationalEigenvalue Ω j ≤ c₂ * j ^ (2 / d)` for all `j ≥ 1`. -/
theorem exists_weyl_bounds_dirichletVariationalEigenvalue {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_bdd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ j : ℕ, 1 ≤ j →
        c₁ * (j : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ dirichletVariationalEigenvalue Omega j ∧
        dirichletVariationalEigenvalue Omega j ≤ c₂ * (j : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  obtain ⟨a₁, b₁, L₁, hL₁, hcube₁, hsub₁⟩ := exists_openCube_subset_of_isOpen_nonempty hOmega_ne
  obtain ⟨a₂, b₂, L₂, hL₂, hcube₂, hsub₂⟩ := exists_subset_openCube_of_isBounded hOmega_bdd
  have hQ₁_ne : (openBox a₁ b₁ : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    (nonempty_openBox_iff a₁ b₁).2 fun i ↦ sub_pos.1 (by rw [hcube₁ i]; exact hL₁)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  refine ⟨(Real.pi / L₂) ^ 2, 4 * (d : ℝ) * (Real.pi / L₁) ^ 2,
    sq_pos_of_pos (div_pos Real.pi_pos hL₂),
    mul_pos (mul_pos (by positivity) hd_pos) (sq_pos_of_pos (div_pos Real.pi_pos hL₁)),
    fun j hj ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.cast_add, Nat.cast_one]
  exact ⟨(dirichletVariationalEigenvalue_openBox_cube_bounds hL₂ hcube₂ n).1.trans
      (dirichletVariationalEigenvalue_anti_domain hsub₂ hOmega_ne (n + 1)),
    (dirichletVariationalEigenvalue_anti_domain hsub₁ hQ₁_ne (n + 1)).trans
      (dirichletVariationalEigenvalue_openBox_cube_bounds hL₁ hcube₁ n).2⟩

/-- **Global Courant–Hilbert Weyl bounds for `dirichletVariationalEigenvalue`**: for any nonempty
bounded open domain `Ω ⊆ ℝ^d` (`d ≥ 1`), there exist constants `e₁, e₂ > 0` such that
`e₁ * (n + 1)^{2/d} ≤ λ_{n+1}(Ω) ≤ e₂ * (n + 1)^{2/d}` for all `n ∈ ℕ`. -/
theorem exists_courantHilbert_bounds_dirichletVariationalEigenvalue {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ e₁ e₂ : ℝ, 0 < e₁ ∧ 0 < e₂ ∧ ∀ n : ℕ,
      e₁ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤ dirichletVariationalEigenvalue Omega (n + 1) ∧
      dirichletVariationalEigenvalue Omega (n + 1) ≤ e₂ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hweyl⟩ :=
    exists_weyl_bounds_dirichletVariationalEigenvalue hOmega_bdd hOmega_ne
  refine ⟨c₁, c₂, hc₁, hc₂, fun n ↦ ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hweyl (n + 1) (Nat.succ_pos n)

/-- **Global Courant–Hilbert Weyl bounds for any weak Dirichlet eigenbasis**: on any nonempty
bounded open domain `Ω ⊆ ℝ^d` (`d ≥ 1`), any monotone weak `W^{1,2}_0(Ω)` Dirichlet eigenbasis
`(κ_n)` satisfies `e₁ * (n + 1)^{2/d} ≤ κ_n ≤ e₂ * (n + 1)^{2/d}` for all `n ∈ ℕ` with constants
`e₁, e₂ > 0`. -/
theorem exists_courantHilbert_bounds_of_hilbertBasis {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hmono : Monotone kappa)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪basis k, W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    ∃ e₁ e₂ : ℝ, 0 < e₁ ∧ 0 < e₂ ∧ ∀ n : ℕ,
      e₁ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) ≤ kappa n ∧
      kappa n ≤ e₂ * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) := by
  obtain ⟨e₁, e₂, he₁, he₂, hbounds⟩ :=
    exists_courantHilbert_bounds_dirichletVariationalEigenvalue hOmega_ne hOmega_bdd
  refine ⟨e₁, e₂, he₁, he₂, fun n ↦ ?_⟩
  rw [← dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis basis hmono hval heig n]
  exact hbounds n

/-- **Consecutive eigenvalue ratio bounds**: for any monotone weak `W^{1,2}_0(Ω)` Dirichlet
eigenbasis on a nonempty bounded open domain `Ω ⊆ ℝ^d` (`d ≥ 1`), there exist `e₁, e₂ > 0` such
that for every `n ∈ ℕ`,
`(e₁ / e₂) * (1 / 2)^{2/d} ≤ (e₁ / e₂) * ((n + 1) / (n + 2))^{2/d} ≤ κ_n / κ_{n+1} ≤ 1 ≤
e₂ / e₁`. -/
theorem exists_courantHilbert_ratio_bounds_of_hilbertBasis {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hmono : Monotone kappa)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪basis k, W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    ∃ e₁ e₂ : ℝ, 0 < e₁ ∧ 0 < e₂ ∧ ∀ n : ℕ,
      (e₁ / e₂) * (1 / 2 : ℝ) ^ (2 / (d : ℝ)) ≤
        (e₁ / e₂) * (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 / (d : ℝ))) ∧
      (e₁ / e₂) * (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 / (d : ℝ))) ≤ kappa n / kappa (n + 1) ∧
      kappa n / kappa (n + 1) ≤ 1 ∧
      kappa n / kappa (n + 1) ≤ e₂ / e₁ := by
  obtain ⟨e₁, e₂, he₁, he₂, hbounds⟩ :=
    exists_courantHilbert_bounds_of_hilbertBasis hOmega_ne hOmega_bdd basis hmono hval heig
  refine ⟨e₁, e₂, he₁, he₂, fun n ↦ ?_⟩
  have hκ_pos : ∀ k : ℕ, 0 < kappa k := fun k ↦
    lt_of_lt_of_le (mul_pos he₁ (Real.rpow_pos_of_pos (by positivity) _)) (hbounds k).1
  have hhalf : (1 / 2 : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    linarith
  have hpow_le : (1 / 2 : ℝ) ^ (2 / (d : ℝ)) ≤ ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 / (d : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hhalf (by positivity)
  have h1 : (e₁ / e₂) * (1 / 2 : ℝ) ^ (2 / (d : ℝ)) ≤
      (e₁ / e₂) * (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 / (d : ℝ))) :=
    mul_le_mul_of_nonneg_left hpow_le (div_pos he₁ he₂).le
  have h2 :
      (e₁ / e₂) * (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 / (d : ℝ))) ≤ kappa n / kappa (n + 1) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      show (e₁ / e₂) * (((n + 1 : ℝ) ^ (2 / (d : ℝ))) / ((n + 2 : ℝ) ^ (2 / (d : ℝ)))) =
        (e₁ * ((n + 1 : ℝ) ^ (2 / (d : ℝ)))) / (e₂ * ((n + 2 : ℝ) ^ (2 / (d : ℝ)))) by ring]
    rw [div_le_div_iff₀ (by positivity) (hκ_pos (n + 1))]
    have hupper_next : kappa (n + 1) ≤ e₂ * ((n + 2 : ℝ) ^ (2 / (d : ℝ))) := by
      simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using (hbounds (n + 1)).2
    exact mul_le_mul (hbounds n).1 hupper_next (hκ_pos (n + 1)).le (hκ_pos n).le
  have h3 : kappa n / kappa (n + 1) ≤ 1 :=
    div_le_one_of_le₀ (hmono (Nat.le_succ n)) (hκ_pos (n + 1)).le
  have h0 := hbounds 0
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
  have he_le : (1 : ℝ) ≤ e₂ / e₁ := (one_le_div he₁).2 (h0.1.trans h0.2)
  exact ⟨h1, h2, h3, h3.trans he_le⟩

/-- **Dirichlet Laplacian eigenbasis with Courant–Fischer identification and two-sided Weyl
bounds.** On any nonempty bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), there exist an `L²(Ω)`
`HilbertBasis` `basis`, a positive nondecreasing sequence `kappa → ∞`, and weak eigenfunctions
`u : ℕ → W^{1,2}_0(Ω)` with dense span in `W^{1,2}_0(Ω)`, Dirichlet energy Parseval expansion,
exact Courant–Fischer equality `λ_{k+1}(Ω) = kappa k`, and two-sided Weyl polynomial bounds
`c₁ (k + 1)^{2/d} ≤ kappa k ≤ c₂ (k + 1)^{2/d}`. -/
theorem exists_dirichletEigenbasis_laplacian_with_weyl_bounds {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_bdd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
      (kappa : ℕ → ℝ) (u : ℕ → W1p0 volume Omega 2),
      (∀ k, 0 < kappa k) ∧
      Monotone kappa ∧
      Tendsto kappa atTop atTop ∧
      (∀ k, W1p.value (u k : W1p volume Omega 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 volume Omega 2),
        dirichletBilin (u k) v = kappa k * dirichletL2Inner (u k) v) ∧
      Dense (Submodule.span ℝ (Set.range u) : Set (W1p0 volume Omega 2)) ∧
      (∀ v : W1p0 volume Omega 2,
        HasSum (fun k ↦ kappa k * (basis.repr (W1p.value (v : W1p volume Omega 2)) k) ^ 2)
          (dirichletEnergy v)) ∧
      (∀ k : ℕ, dirichletVariationalEigenvalue Omega (k + 1) = kappa k) ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ k : ℕ,
          c₁ * ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ kappa k ∧
          kappa k ≤ c₂ * ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hweyl⟩ :=
    exists_weyl_bounds_dirichletVariationalEigenvalue hOmega_bdd hOmega_ne
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone
      hOmega_bdd hOmega_ne).elim fun basis h ↦ h.elim fun kappa h ↦ h.elim fun u h ↦ ?_
    have hpos : ∀ k, 0 < kappa k := fun k ↦ h.1.trans_le (h.2.1 (Nat.zero_le k))
    have hmono : Monotone kappa := h.2.1
    have htend : Tendsto kappa atTop atTop := h.2.2.1
    have hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k := h.2.2.2.2.1
    have heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
        energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
          kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ :=
      h.2.2.2.2.2.1
    have hvar : ∀ k : ℕ, dirichletVariationalEigenvalue Omega (k + 1) = kappa k :=
      dirichletVariationalEigenvalue_succ_eq_of_eigenbasis hpos hmono hval heig
    refine ⟨basis, kappa, u, hpos, hmono, htend, hval,
      dirichletBilin_eq_mul_dirichletL2Inner_of_eigenbasis heig,
      dense_span_range_of_eigenbasis hpos hval heig,
      hasSum_dirichletEnergy_of_eigenbasis hpos hval heig, hvar,
      c₁, c₂, hc₁, hc₂, fun k ↦ ?_⟩
    rw [← hvar k]
    exact hweyl (k + 1) (Nat.succ_pos k)

end DomainWeyl

/-! ### Exact 1D Interval Spectrum and Dimension-Zero Sharpness Witness -/

section BenchmarksAndSharpness

private theorem sSup_eq_zero_of_forall_eq_zero {S : Set ℝ} (hS : ∀ m ∈ S, m = 0) :
    sSup S = 0 := by
  rcases S.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · rw [h, Real.sSup_empty]
  · have h0 : (0 : ℝ) ∈ S := hS m hm ▸ hm
    exact le_antisymm (csSup_le ⟨0, h0⟩ fun x hx ↦ (hS x hx).le)
      (le_csSup ⟨0, fun x hx ↦ (hS x hx).le⟩ h0)

/-- **Exact variational Dirichlet spectrum on `(a, b) ⊆ ℝ`.** For `a < b` and every `j ≥ 1`,
`dirichletVariationalEigenvalue (intervalDomain a b) j = (j * π / (b - a)) ^ 2`. -/
theorem dirichletVariationalEigenvalue_intervalDomain {a b : ℝ} (hab : a < b) {j : ℕ}
    (hj : 1 ≤ j) :
    dirichletVariationalEigenvalue (intervalDomain a b) j = ((j : ℝ) * Real.pi / (b - a)) ^ 2 := by
  let a₁ : Fin 1 → ℝ := fun _ ↦ a
  let b₁ : Fin 1 → ℝ := fun _ ↦ b
  have hab₁ : ∀ i : Fin 1, a₁ i < b₁ i := fun _ ↦ hab
  have hdom : intervalDomain a b = openBox a₁ b₁ := by
    ext x
    simp [mem_intervalDomain, a₁, b₁]
  let e₁ : ℕ ≃ (Fin 1 → ℕ) :=
    { toFun := fun k _ ↦ k
      invFun := fun m ↦ m 0
      left_inv := fun _ ↦ rfl
      right_inv := fun m ↦ funext fun i ↦ by fin_cases i; rfl }
  have hkappa_eq (k : ℕ) :
      openBoxDirichletEigenvalue a₁ b₁ (e₁ k) = (((k + 1 : ℕ) : ℝ) * Real.pi / (b - a)) ^ 2 := by
    rw [openBoxDirichletEigenvalue_def, Fin.sum_univ_one]
    rfl
  have hmono : Monotone (openBoxDirichletEigenvalue a₁ b₁ ∘ e₁) := fun m n hmn ↦ by
    simp only [Function.comp_apply, hkappa_eq]
    have hba : 0 < b - a := sub_pos.2 hab
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    refine div_le_div_of_nonneg_right ?_ hba.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 1) Real.pi_pos.le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [hdom, dirichletVariationalEigenvalue_openBox_succ_eq hab₁ hmono k,
    Function.comp_apply, hkappa_eq]

/-- **Exact variational Dirichlet spectrum on `(0, 1) ⊆ ℝ`.** For every `j ≥ 1`,
`dirichletVariationalEigenvalue (intervalDomain 0 1) j = π ^ 2 * j ^ 2`. -/
theorem dirichletVariationalEigenvalue_intervalDomain_zero_one_eq {j : ℕ} (hj : 1 ≤ j) :
    dirichletVariationalEigenvalue (intervalDomain 0 1) j = Real.pi ^ 2 * (j : ℝ) ^ 2 := by
  rw [dirichletVariationalEigenvalue_intervalDomain zero_lt_one hj, sub_zero, div_one]
  ring

/-- **Zero-dimensional vanishing.** On any open subset `Ω ⊆ ℝ^0`, every variational Dirichlet
eigenvalue vanishes identically. -/
theorem dirichletVariationalEigenvalue_fin_zero
    (Omega : Opens (EuclideanSpace ℝ (Fin 0))) (n : ℕ) :
    dirichletVariationalEigenvalue Omega n = 0 := by
  have hR0 (u : W1p0 volume Omega 2) : dirichletRayleighQuotient u = 0 := by
    have hgrad : W1p.gradient (u : W1p volume Omega 2) = 0 :=
      Lp.ext (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _)
    rw [dirichletRayleighQuotient_def, dirichletEnergy_def, hgrad]
    simp
  rw [dirichletVariationalEigenvalue_def]
  refine sSup_eq_zero_of_forall_eq_zero fun m hm ↦ hm.elim fun F hF ↦ hF.2 ▸ ?_
  obtain ⟨u, huE, hu0⟩ := hF.1.exists_ne 0
  exact le_antisymm ((subspaceRayleighInf_le huE hu0).trans_eq (hR0 u))
    (subspaceRayleighInf_nonneg _)

/-- **Sharpness of `[NeZero d]` in `exists_weyl_bounds_dirichletVariationalEigenvalue`.** In
dimension `d = 0`, the ambient domain `⊤ : Opens (EuclideanSpace ℝ (Fin 0))` is both bounded and
nonempty, yet no positive Weyl lower bound holds. -/
theorem not_exists_pos_weyl_lower_bound_fin_zero :
    IsBounded ((⊤ : Opens (EuclideanSpace ℝ (Fin 0))) : Set (EuclideanSpace ℝ (Fin 0))) ∧
    ((⊤ : Opens (EuclideanSpace ℝ (Fin 0))) : Set (EuclideanSpace ℝ (Fin 0))).Nonempty ∧
    ¬ ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ j : ℕ, 1 ≤ j →
        c₁ * (j : ℝ) ^ ((2 : ℝ) / ((0 : ℕ) : ℝ)) ≤
          dirichletVariationalEigenvalue (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) j := by
  refine ⟨isBounded_iff_forall_norm_le.2 ⟨0, fun x _ ↦ by
      rw [Subsingleton.elim x 0, norm_zero]⟩,
    ⟨0, trivial⟩, fun ⟨c₁, hc₁, hle⟩ ↦ ?_⟩
  have h1 := hle 1 le_rfl
  rw [dirichletVariationalEigenvalue_fin_zero] at h1
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
  linarith

/-- **Vanishing of variational eigenvalues on the whole space**: for every `d ≥ 1` and
`n ∈ ℕ`, `dirichletVariationalEigenvalue ⊤ (n + 1) = 0`. -/
theorem dirichletVariationalEigenvalue_top_eq_zero {d : ℕ} [NeZero d] (n : ℕ) :
    dirichletVariationalEigenvalue (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (n + 1) = 0 := by
  refine le_antisymm ?_ (dirichletVariationalEigenvalue_nonneg _ _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  let C : ℝ := 4 * (d : ℝ) * Real.pi ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ)))
  have hC_pos : 0 < C :=
    mul_pos (mul_pos (mul_pos (by positivity) hd_pos) (sq_pos_of_pos Real.pi_pos))
      (Real.rpow_pos_of_pos (by positivity) _)
  let L : ℝ := Real.sqrt (C / ε) + 1
  have hL_pos : 0 < L := by positivity
  have hL_sq : C / ε < L ^ 2 := by
    have h1 : Real.sqrt (C / ε) < L := lt_add_one _
    have h2 : (Real.sqrt (C / ε)) ^ 2 < L ^ 2 :=
      pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (div_pos hC_pos hε).le] at h2
  have hbound_eps : C / L ^ 2 ≤ ε := by
    rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
    have := (div_lt_iff₀ hε).1 hL_sq
    linarith
  let Q := openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ L)
  have hQ_ne : (Q : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    (nonempty_openBox_iff _ _).2 fun _ ↦ hL_pos
  have hanti := dirichletVariationalEigenvalue_anti_domain (Omega₁ := Q) (Omega₂ := ⊤)
    le_top hQ_ne (n + 1)
  have hcube := (dirichletVariationalEigenvalue_openBox_cube_bounds
    (a := fun _ : Fin d ↦ (0 : ℝ)) (b := fun _ ↦ L) hL_pos (fun _ ↦ sub_zero L) n).2
  have hrew : 4 * (d : ℝ) * (Real.pi / L) ^ 2 * ((n + 1 : ℝ) ^ (2 / (d : ℝ))) = C / L ^ 2 := by
    dsimp only [C]
    rw [div_pow]
    ring
  exact hanti.trans (hcube.trans (hrew ▸ hbound_eps))

/-- **Sharpness of boundedness on `EuclideanSpace ℝ (Fin 1)`**: on `Ω = ℝ¹` (`⊤`),
`λ₁(ℝ¹) = 0`, refuting any positive lower Courant–Hilbert bound `e₁ > 0`. -/
theorem not_exists_courantHilbert_lower_bound_top :
    dirichletVariationalEigenvalue (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) 1 = 0 ∧
    ¬ ∃ e₁ : ℝ, 0 < e₁ ∧ ∀ n : ℕ,
      e₁ * ((n + 1 : ℝ) ^ (2 / (1 : ℝ))) ≤
        dirichletVariationalEigenvalue (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) (n + 1) := by
  have hzero : dirichletVariationalEigenvalue (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) 1 = 0 :=
    dirichletVariationalEigenvalue_top_eq_zero 0
  refine ⟨hzero, fun ⟨e₁, he₁, hlow⟩ ↦ ?_⟩
  have h0 := hlow 0
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one, hzero] at h0
  linarith

end BenchmarksAndSharpness

end TauCeti.PDE

end
