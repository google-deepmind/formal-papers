/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.SemisimpleFlow
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# Semistable Linear Matrix Systems with Non-Defective Zero Eigenvalue

This module bridges the spectral condition of having all nonzero eigenvalues in the open left
half-plane together with a non-defective zero eigenvalue (`ker(A^2) = ker(A)`, equivalently equal
algebraic and geometric multiplicity of `0`) to the idempotent-projection convergence theory of
`PaperLib.Analysis.ODE.SemisimpleFlow`.

## Main declarations

* `Matrix.IsSemistableNondefectiveZero`, `Matrix.isSemistableNondefectiveZero_def`,
  `Matrix.isSemistableNondefectiveZero_iff`.
* `Matrix.ker_pow_two_eq_ker_iff_forall_mulVec`,
  `Matrix.ker_pow_two_eq_ker_iff_forall_complex_mulVec`,
  `Matrix.isCompl_ker_range_of_ker_pow_two_eq_ker`,
  `Matrix.exists_semisimpleProj_of_ker_pow_two_eq_ker`,
  `Matrix.ker_pow_two_eq_ker_iff_rootMultiplicity_charpoly`.
* `Matrix.isSemistableNondefectiveZero_iff_eigenvector`,
  `Matrix.isSemistableNondefectiveZero_iff_eigenvector_real`,
  `Matrix.IsSemistableNondefectiveZero.rootMultiplicity_zero_eq_finrank_ker`,
  `Matrix.IsSemistableNondefectiveZero.exists_exp_decay_to_ker`,
  `Matrix.IsSemistableNondefectiveZero.tendsto_atTop_ker`,
  `Matrix.IsSemistableNondefectiveZero.exists_exp_decay_affine`,
  `Matrix.isSemistableNondefectiveZero_of_idempotent_of_isHurwitzStable`.
* `Matrix.semisimpleWitnessMatrix_isSemistableNondefectiveZero`,
  `Matrix.not_isSemistableNondefectiveZero_nilpotentJordanTwo`,
  `Matrix.not_isSemistableNondefectiveZero_unstableDiagTwo`.

- Following Trentelman–Stoorvogel–Hautus, *Control Theory for Linear Systems*, Springer, 2012:
  - `Matrix.IsSemistableNondefectiveZero`,
    `Matrix.isSemistableNondefectiveZero_def`, `Matrix.isSemistableNondefectiveZero_iff`.
  -
    `Matrix.ker_pow_two_eq_ker_iff_forall_mulVec`,
    `Matrix.ker_pow_two_eq_ker_iff_forall_complex_mulVec`,
    `Matrix.isCompl_ker_range_of_ker_pow_two_eq_ker`,
    `Matrix.exists_semisimpleProj_of_ker_pow_two_eq_ker`,
    `Matrix.ker_pow_two_eq_ker_iff_rootMultiplicity_charpoly`,
    `Matrix.isSemistableNondefectiveZero_iff_eigenvector`,
    `Matrix.isSemistableNondefectiveZero_iff_eigenvector_real`,
    `Matrix.IsSemistableNondefectiveZero.rootMultiplicity_zero_eq_finrank_ker`.
  -
    `Matrix.IsSemistableNondefectiveZero.exists_exp_decay_to_ker`,
    `Matrix.IsSemistableNondefectiveZero.tendsto_atTop_ker`,
    `Matrix.IsSemistableNondefectiveZero.exists_exp_decay_affine`,
    `Matrix.isSemistableNondefectiveZero_of_idempotent_of_isHurwitzStable`.
  -
    `Matrix.semisimpleWitnessMatrix_isSemistableNondefectiveZero`,
    `Matrix.not_isSemistableNondefectiveZero_nilpotentJordanTwo`,
    `Matrix.not_isSemistableNondefectiveZero_unstableDiagTwo`.

## References

* Yi Huang, Ziyang Meng, *Distributed algorithms for the least square solution of linear
  equations*, arXiv:2105.09298 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial
open scoped Matrix Topology

namespace Matrix

section SpectralDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A` is **semistable with non-defective zero eigenvalue** if every
nonzero complex root of its characteristic polynomial lies in the open left half-plane and `0` is
non-defective (`LinearMap.ker (A.mulVecLin ^ 2) = LinearMap.ker A.mulVecLin`). -/
def IsSemistableNondefectiveZero (A : Matrix ι ι ℝ) : Prop :=
  (∀ z : ℂ, aeval z A.charpoly = 0 → z ≠ 0 → z.re < 0) ∧
    LinearMap.ker (A.mulVecLin ^ 2) = LinearMap.ker A.mulVecLin

/-- Definitional unfolding of `Matrix.IsSemistableNondefectiveZero`. -/
theorem isSemistableNondefectiveZero_def (A : Matrix ι ι ℝ) :
    IsSemistableNondefectiveZero A =
      ((∀ z : ℂ, aeval z A.charpoly = 0 → z ≠ 0 → z.re < 0) ∧
        LinearMap.ker (A.mulVecLin ^ 2) = LinearMap.ker A.mulVecLin) := by rfl

/-- Characterization of `Matrix.IsSemistableNondefectiveZero`. -/
theorem isSemistableNondefectiveZero_iff {A : Matrix ι ι ℝ} :
    IsSemistableNondefectiveZero A ↔
      (∀ z : ℂ, aeval z A.charpoly = 0 → z ≠ 0 → z.re < 0) ∧
        LinearMap.ker (A.mulVecLin ^ 2) = LinearMap.ker A.mulVecLin := by rfl

end SpectralDefinitions

section KernelAndProjection

variable {ι : Type*} [Fintype ι]

/-- Non-defectiveness of the zero eigenvalue (`ker(A^2) = ker(A)`) is equivalent to having no
nonzero generalized eigenvector of rank `2` over `ℝ`. -/
theorem ker_pow_two_eq_ker_iff_forall_mulVec (A : Matrix ι ι ℝ) :
    LinearMap.ker (A.mulVecLin ^ 2) = LinearMap.ker A.mulVecLin ↔
      ∀ v u : ι → ℝ, A *ᵥ u = 0 → A *ᵥ v = u → u = 0 := by
  constructor
  · intro hker v u hu hv
    have hv2 : v ∈ LinearMap.ker (A.mulVecLin ^ 2) := by
      rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
      change A *ᵥ (A *ᵥ v) = 0
      rw [hv, hu]
    rw [hker, LinearMap.mem_ker] at hv2
    exact hv.symm.trans hv2
  · intro hno
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp] at hv
      have hu0 : A *ᵥ (A *ᵥ v) = 0 := hv
      rw [LinearMap.mem_ker]
      exact hno v (A *ᵥ v) hu0 rfl
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp, hv, map_zero]

private lemma map_algebraMap_mulVec_re (A : Matrix ι ι ℝ) (w : ι → ℂ) :
    (fun i ↦ ((A.map (algebraMap ℝ ℂ) *ᵥ w) i).re) = A *ᵥ (fun i ↦ (w i).re) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma map_algebraMap_mulVec_im (A : Matrix ι ι ℝ) (w : ι → ℂ) :
    (fun i ↦ ((A.map (algebraMap ℝ ℂ) *ᵥ w) i).im) = A *ᵥ (fun i ↦ (w i).im) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Non-defectiveness of the zero eigenvalue (`ker(A^2) = ker(A)`) is equivalent to having no
nonzero generalized eigenvector of rank `2` over `ℂ`. -/
theorem ker_pow_two_eq_ker_iff_forall_complex_mulVec (A : Matrix ι ι ℝ) :
    LinearMap.ker (A.mulVecLin ^ 2) = LinearMap.ker A.mulVecLin ↔
      ∀ v u : ι → ℂ,
        (A.map (algebraMap ℝ ℂ)) *ᵥ u = 0 →
        (A.map (algebraMap ℝ ℂ)) *ᵥ v = u → u = 0 := by
  rw [ker_pow_two_eq_ker_iff_forall_mulVec]
  constructor
  · intro hreal v u hu hv
    have hu_re : A *ᵥ (fun i ↦ (u i).re) = 0 := by
      ext i
      have h := congrArg Complex.re (congrFun hu i)
      simpa only [Pi.zero_apply, Complex.zero_re, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Complex.coe_algebraMap, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.re_sum] using h
    have hu_im : A *ᵥ (fun i ↦ (u i).im) = 0 := by
      ext i
      have h := congrArg Complex.im (congrFun hu i)
      simpa only [Pi.zero_apply, Complex.zero_im, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Complex.coe_algebraMap, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.im_sum] using h
    have hv_re : A *ᵥ (fun i ↦ (v i).re) = fun i ↦ (u i).re := by
      have h := congrArg (fun f : ι → ℂ ↦ fun i ↦ (f i).re) hv
      simpa only [map_algebraMap_mulVec_re] using h
    have hv_im : A *ᵥ (fun i ↦ (v i).im) = fun i ↦ (u i).im := by
      have h := congrArg (fun f : ι → ℂ ↦ fun i ↦ (f i).im) hv
      simpa only [map_algebraMap_mulVec_im] using h
    have hre0 := hreal (fun i ↦ (v i).re) (fun i ↦ (u i).re) hu_re hv_re
    have him0 := hreal (fun i ↦ (v i).im) (fun i ↦ (u i).im) hu_im hv_im
    funext i
    apply Complex.ext
    · exact congrFun hre0 i
    · exact congrFun him0 i
  · intro hcplx v u hu hv
    let vC : ι → ℂ := fun i ↦ (v i : ℂ)
    let uC : ι → ℂ := fun i ↦ (u i : ℂ)
    have huC : (A.map (algebraMap ℝ ℂ)) *ᵥ uC = 0 := by
      ext i
      have h := congrFun hu i
      simpa [uC, Matrix.mulVec, dotProduct] using congrArg (algebraMap ℝ ℂ) h
    have hvC : (A.map (algebraMap ℝ ℂ)) *ᵥ vC = uC := by
      ext i
      have h := congrFun hv i
      simpa [vC, uC, Matrix.mulVec, dotProduct] using congrArg (algebraMap ℝ ℂ) h
    have h0 := hcplx vC uC huC hvC
    ext i
    have hi := congrArg Complex.re (congrFun h0 i)
    simpa [uC] using hi

/-- When `ker(A^2) = ker(A)`, the kernel and range of `A.mulVecLin` are complementary subspaces
of `ι → ℝ`. -/
theorem isCompl_ker_range_of_ker_pow_two_eq_ker {A : Matrix ι ι ℝ}
    (hker : LinearMap.ker (A.mulVecLin ^ 2) = LinearMap.ker A.mulVecLin) :
    IsCompl (LinearMap.ker A.mulVecLin) (LinearMap.range A.mulVecLin) := by
  have hdisj : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.range A.mulVecLin) := by
    rw [disjoint_iff_inf_le]
    rintro x ⟨hx_ker, w, rfl⟩
    have hw2 : w ∈ LinearMap.ker (A.mulVecLin ^ 2) := by
      rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
      exact LinearMap.mem_ker.1 hx_ker
    rw [hker, LinearMap.mem_ker] at hw2
    simp only [hw2, Submodule.mem_bot]
  have hdim :
      Module.finrank ℝ (ι → ℝ) ≤
        Module.finrank ℝ (LinearMap.ker A.mulVecLin) +
          Module.finrank ℝ (LinearMap.range A.mulVecLin) := by
    rw [add_comm, LinearMap.finrank_range_add_finrank_ker]
  exact (Submodule.isCompl_iff_disjoint _ _ hdim).2 hdisj

/-- Existence of a semisimple zero-eigenspace projection `P` is equivalent to
`ker(A^2) = ker(A)`. -/
theorem exists_semisimpleProj_of_ker_pow_two_eq_ker {A : Matrix ι ι ℝ} :
    LinearMap.ker (A.mulVecLin ^ 2) = LinearMap.ker A.mulVecLin ↔
      ∃ P : Matrix ι ι ℝ,
        IsIdempotentElem P ∧ A * P = 0 ∧ P * A = 0 ∧
          ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v := by
  classical
  constructor
  · intro hker
    have hcompl := isCompl_ker_range_of_ker_pow_two_eq_ker hker
    let fProj : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      (LinearMap.ker A.mulVecLin).projection (LinearMap.range A.mulVecLin) hcompl
    let P : Matrix ι ι ℝ := LinearMap.toMatrixAlgEquiv' fProj
    have hP_lin : P.mulVecLin = fProj := Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' fProj
    have hP_apply (v : ι → ℝ) : P *ᵥ v = fProj v := congrArg (fun f ↦ f v) hP_lin
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · rw [IsIdempotentElem]
      apply (Matrix.toLinAlgEquiv' (R := ℝ) (n := ι)).injective
      change (P * P).mulVecLin = P.mulVecLin
      rw [Matrix.mulVecLin_mul, hP_lin]
      exact (Submodule.isIdempotentElem_projection hcompl).eq
    · apply (Matrix.toLinAlgEquiv' (R := ℝ) (n := ι)).injective
      change (A * P).mulVecLin = (0 : Matrix ι ι ℝ).mulVecLin
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_zero, hP_lin]
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      exact LinearMap.mem_ker.1 (Submodule.projection_apply_mem hcompl v)
    · apply (Matrix.toLinAlgEquiv' (R := ℝ) (n := ι)).injective
      change (P * A).mulVecLin = (0 : Matrix ι ι ℝ).mulVecLin
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_zero, hP_lin]
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      exact Submodule.projection_apply_of_mem_right hcompl (LinearMap.mem_range_self _ v)
    · intro v hv
      rw [hP_apply]
      exact Submodule.projection_apply_of_mem_left hcompl (LinearMap.mem_ker.2 hv)
  · rintro ⟨P, _, _, hPA, hfix⟩
    rw [ker_pow_two_eq_ker_iff_forall_mulVec]
    intro v u hu hv
    have hu_fix : P *ᵥ u = u := hfix u hu
    have hu_zero : P *ᵥ u = 0 := by
      calc
        P *ᵥ u = P *ᵥ (A *ᵥ v) := by rw [hv]
        _ = (P * A) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hPA, Matrix.zero_mulVec]
    exact hu_fix.symm.trans hu_zero

/-- Non-defectiveness of the zero eigenvalue (`ker(A^2) = ker(A)`) is equivalent to equality of the
algebraic multiplicity (`A.charpoly.rootMultiplicity 0`) and geometric multiplicity
(`Module.finrank ℝ (LinearMap.ker A.mulVecLin)`). -/
theorem ker_pow_two_eq_ker_iff_rootMultiplicity_charpoly [DecidableEq ι] (A : Matrix ι ι ℝ) :
    LinearMap.ker (A.mulVecLin ^ 2) = LinearMap.ker A.mulVecLin ↔
      A.charpoly.rootMultiplicity 0 = Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
  constructor
  · intro hker
    obtain ⟨P, hP, hAP, hPA, hfix⟩ := exists_semisimpleProj_of_ker_pow_two_eq_ker.1 hker
    have hrange_ker : LinearMap.range P.mulVecLin = LinearMap.ker A.mulVecLin := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        rw [LinearMap.mem_ker]
        change A *ᵥ (P *ᵥ v) = 0
        rw [Matrix.mulVec_mulVec, hAP, Matrix.zero_mulVec]
      · intro v hv
        refine ⟨v, hfix v (LinearMap.mem_ker.1 hv)⟩
    rw [← hrange_ker]
    exact rootMultiplicity_zero_charpoly_of_idempotent hP hAP hPA hfix
  · intro hmult
    by_contra hne
    have hne' := hne
    rw [ker_pow_two_eq_ker_iff_forall_mulVec] at hne'
    push Not at hne'
    obtain ⟨v, u, hu, hv, hu_ne⟩ := hne'
    let S : Submodule ℝ (ι → ℝ) := LinearMap.ker A.mulVecLin ⊔ Submodule.span ℝ {v}
    have hv_not_ker : v ∉ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker]
      intro hv0
      exact hu_ne (hv.symm.trans hv0)
    have hS_inv : ∀ x ∈ S, A.mulVecLin x ∈ S := by
      intro x hx
      rcases Submodule.mem_sup.1 hx with ⟨k, hk, w, hw, rfl⟩
      rw [map_add, LinearMap.mem_ker.1 hk, zero_add]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [map_smul]
      refine Submodule.mem_sup_left (Submodule.smul_mem _ c ?_)
      rw [LinearMap.mem_ker]
      change A *ᵥ (A *ᵥ v) = 0
      rw [hv, hu]
    let g : Module.End ℝ S := A.mulVecLin.restrict hS_inv
    have hg2 : g ^ 2 = 0 := by
      refine LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
      rcases Submodule.mem_sup.1 hx with ⟨k, hk, w, hw, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      have hk0 : A *ᵥ k = 0 := LinearMap.mem_ker.1 hk
      change A *ᵥ (A *ᵥ (k + c • v)) = 0
      rw [Matrix.mulVec_add, hk0, zero_add, Matrix.mulVec_smul, hv,
        Matrix.mulVec_smul, hu, smul_zero]
    have hchar_g : g.charpoly = X ^ Module.finrank ℝ S :=
      IsNilpotent.charpoly_eq_X_pow_finrank ⟨2, hg2⟩
    have hdvd : g.charpoly ∣ A.mulVecLin.charpoly :=
      LinearMap.charpoly_restrict_dvd A.mulVecLin S hS_inv
    rw [hchar_g, Matrix.charpoly_mulVecLin] at hdvd
    have hpow_dvd : X ^ Module.finrank ℝ S ∣ A.charpoly := hdvd
    have hfin_eq : Module.finrank ℝ S = Module.finrank ℝ (LinearMap.ker A.mulVecLin) + 1 := by
      have hdisj : Disjoint (LinearMap.ker A.mulVecLin) (Submodule.span ℝ {v}) :=
        Submodule.disjoint_span_singleton.2 fun h ↦ absurd h hv_not_ker
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.ker A.mulVecLin) (Submodule.span ℝ {v})
      rw [disjoint_iff.1 hdisj, finrank_bot, add_zero, finrank_span_singleton] at hsup
      · exact hsup
      · intro hv0
        exact hv_not_ker (hv0 ▸ Submodule.zero_mem _)
    have hle : Module.finrank ℝ S ≤ A.charpoly.rootMultiplicity 0 := by
      have hsub : (X - C (0 : ℝ)) ^ Module.finrank ℝ S ∣ A.charpoly := by
        simpa [map_zero, sub_zero] using hpow_dvd
      exact (Polynomial.le_rootMultiplicity_iff (Matrix.charpoly_monic A).ne_zero).2 hsub
    omega

end KernelAndProjection

section EquivalenceAndConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Eigenvector characterization of `Matrix.IsSemistableNondefectiveZero` (complex form).**
A real square matrix satisfies `IsSemistableNondefectiveZero` if and only if every nonzero
complex eigenvector `(z, v)` with `z ≠ 0` has `z.re < 0` and there is no nonzero rank-2
generalized complex eigenvector for `0`. -/
theorem isSemistableNondefectiveZero_iff_eigenvector (A : Matrix ι ι ℝ) :
    IsSemistableNondefectiveZero A ↔
      (∀ (z : ℂ) (v : ι → ℂ), z ≠ 0 → v ≠ 0 →
        (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v → z.re < 0) ∧
      ∀ v u : ι → ℂ,
        (A.map (algebraMap ℝ ℂ)) *ᵥ u = 0 →
        (A.map (algebraMap ℝ ℂ)) *ᵥ v = u → u = 0 := by
  have hroot_iff (z : ℂ) :
      aeval z A.charpoly = 0 ↔
        ∃ v : ι → ℂ, v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
    have haeval : aeval z A.charpoly = (A.map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]
  rw [isSemistableNondefectiveZero_iff, ker_pow_two_eq_ker_iff_forall_complex_mulVec]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hspec z v hz0 hv hv_eig
    exact hspec z ((hroot_iff z).2 ⟨v, hv, hv_eig⟩) hz0
  · intro heig z hz hz0
    obtain ⟨v, hv, hv_eig⟩ := (hroot_iff z).1 hz
    exact heig z v hz0 hv hv_eig

/-- **Real generalized-eigenvector variant of
`Matrix.isSemistableNondefectiveZero_iff_eigenvector`.** -/
theorem isSemistableNondefectiveZero_iff_eigenvector_real (A : Matrix ι ι ℝ) :
    IsSemistableNondefectiveZero A ↔
      (∀ (z : ℂ) (v : ι → ℂ), z ≠ 0 → v ≠ 0 →
        (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v → z.re < 0) ∧
      ∀ v u : ι → ℝ, A *ᵥ u = 0 → A *ᵥ v = u → u = 0 := by
  rw [isSemistableNondefectiveZero_iff_eigenvector,
    ← ker_pow_two_eq_ker_iff_forall_complex_mulVec, ker_pow_two_eq_ker_iff_forall_mulVec]

/-- Under `IsSemistableNondefectiveZero`, the algebraic multiplicity of `0` equals the dimension
of `ker A`. -/
theorem IsSemistableNondefectiveZero.rootMultiplicity_zero_eq_finrank_ker {A : Matrix ι ι ℝ}
    (hA : IsSemistableNondefectiveZero A) :
    A.charpoly.rootMultiplicity 0 = Module.finrank ℝ (LinearMap.ker A.mulVecLin) :=
  (ker_pow_two_eq_ker_iff_rootMultiplicity_charpoly A).1 hA.2

/-- **Uniform exponential convergence to the kernel projection.** If `A` is semistable with
non-defective zero eigenvalue, there exist uniform `K > 0`, `α > 0`, and an invariant projection `P`
onto `ker A` along `range A` such that every global solution `x` of `x'(t) = A *ᵥ x(t)` decays
exponentially to `P *ᵥ x(0)`. -/
theorem IsSemistableNondefectiveZero.exists_exp_decay_to_ker {A : Matrix ι ι ℝ}
    (hA : IsSemistableNondefectiveZero A) :
    ∃ (K α : ℝ) (P : Matrix ι ι ℝ), 0 < K ∧ 0 < α ∧
      IsIdempotentElem P ∧ A * P = 0 ∧ P * A = 0 ∧
      (∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v) ∧
      ∀ x : ℝ → ι → ℝ, (∀ s : ℝ, HasDerivAt x (A *ᵥ x s) s) →
        ∀ t : ℝ, 0 ≤ t → ‖x t - P *ᵥ x 0‖ ≤ K * Real.exp (-α * t) * ‖x 0 - P *ᵥ x 0‖ := by
  obtain ⟨P, hP, hAP, hPA, hfix⟩ := exists_semisimpleProj_of_ker_pow_two_eq_ker.1 hA.2
  obtain ⟨K, α, hK, hα, hdecay⟩ := exists_exp_decay_sub_proj hP hAP hPA hfix hA.1
  exact ⟨K, α, P, hK, hα, hP, hAP, hPA, hfix, hdecay⟩

/-- **Trajectory convergence to an equilibrium in `ker A`.** For every global solution `x` of
`x'(t) = A *ᵥ x(t)` where `A` is semistable with non-defective zero eigenvalue, there exists
`xStar ∈ ker A` to which `x(t)` converges exponentially as `t → +∞`. -/
theorem IsSemistableNondefectiveZero.tendsto_atTop_ker {A : Matrix ι ι ℝ}
    (hA : IsSemistableNondefectiveZero A) {x : ℝ → ι → ℝ}
    (hx : ∀ s : ℝ, HasDerivAt x (A *ᵥ x s) s) :
    ∃ xStar : ι → ℝ, A *ᵥ xStar = 0 ∧
      (∃ K α : ℝ, 0 < K ∧ 0 < α ∧
        ∀ t : ℝ, 0 ≤ t → ‖x t - xStar‖ ≤ K * Real.exp (-α * t) * ‖x 0 - xStar‖) ∧
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨K, α, P, hK, hα, hP, hAP, hPA, hfix, hdecay⟩ := hA.exists_exp_decay_to_ker
  refine ⟨P *ᵥ x 0, ?_, ⟨K, α, hK, hα, hdecay x hx⟩, ?_⟩
  · rw [Matrix.mulVec_mulVec, hAP, Matrix.zero_mulVec]
  · exact tendsto_mulVec_proj_of_idempotent hP hAP hPA hfix hA.1 hx

/-- **Exponential convergence for affine constant-coefficient systems `x'(t) = A *ᵥ x(t) + c`.**
If `A` is semistable with non-defective zero eigenvalue and admits an equilibrium `xEq` with
`A *ᵥ xEq + c = 0`, then every global solution `x` of `x'(t) = A *ᵥ x(t) + c` converges
exponentially to an equilibrium `xStar` satisfying `A *ᵥ xStar + c = 0`. -/
theorem IsSemistableNondefectiveZero.exists_exp_decay_affine {A : Matrix ι ι ℝ}
    (hA : IsSemistableNondefectiveZero A) {c xEq : ι → ℝ} (heq : A *ᵥ xEq + c = 0)
    {x : ℝ → ι → ℝ} (hx : ∀ s : ℝ, HasDerivAt x (A *ᵥ x s + c) s) :
    ∃ xStar : ι → ℝ, A *ᵥ xStar + c = 0 ∧
      (∃ K α : ℝ, 0 < K ∧ 0 < α ∧
        ∀ t : ℝ, 0 ≤ t → ‖x t - xStar‖ ≤ K * Real.exp (-α * t) * ‖x 0 - xStar‖) ∧
      Tendsto x atTop (𝓝 xStar) := by
  let e : ℝ → ι → ℝ := fun s ↦ x s - xEq
  have he : ∀ s : ℝ, HasDerivAt e (A *ᵥ e s) s := fun s ↦ by
    refine ((hx s).sub_const xEq).congr_deriv ?_
    have hc : c = -(A *ᵥ xEq) := eq_neg_of_add_eq_zero_right heq
    rw [Matrix.mulVec_sub, hc, sub_eq_add_neg]
  obtain ⟨q, hq, ⟨K, α, hK, hα, hdecay⟩, htend⟩ := hA.tendsto_atTop_ker he
  refine ⟨xEq + q, ?_, ⟨K, α, hK, hα, ?_⟩, ?_⟩
  · rw [Matrix.mulVec_add, hq, add_zero, heq]
  · intro t ht
    have hsub1 : x t - (xEq + q) = e t - q := by simp [e, sub_sub]
    have hsub0 : x 0 - (xEq + q) = e 0 - q := by simp [e, sub_sub]
    rw [hsub1, hsub0]
    exact hdecay t ht
  · have hsum := tendsto_const_nhds (x := xEq).add htend
    simpa [e] using hsum

/-- If `P` is a semisimple zero-eigenspace projection for `A` and `A - P` is Hurwitz stable,
then `A` is semistable with non-defective zero eigenvalue. -/
theorem isSemistableNondefectiveZero_of_idempotent_of_isHurwitzStable {A P : Matrix ι ι ℝ}
    (hP : IsIdempotentElem P) (hAP : A * P = 0) (hPA : P * A = 0)
    (hfix : ∀ v : ι → ℝ, A *ᵥ v = 0 → P *ᵥ v = v) (hH : IsHurwitzStable (A - P)) :
    IsSemistableNondefectiveZero A := by
  have hker : LinearMap.ker (A.mulVecLin ^ 2) = LinearMap.ker A.mulVecLin :=
    exists_semisimpleProj_of_ker_pow_two_eq_ker.2 ⟨P, hP, hAP, hPA, hfix⟩
  refine ⟨fun z hz hz0 ↦ ?_, hker⟩
  have haeval : aeval z A.charpoly = (A.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨v, hv, hmv⟩ := hz
  have heigA : (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
    simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hmv
  have hPAc : (P.map (algebraMap ℝ ℂ)) * (A.map (algebraMap ℝ ℂ)) = 0 := by
    ext i j
    have h0 := congrFun (congrFun hPA i) j
    simpa [Matrix.mul_apply] using congrArg (algebraMap ℝ ℂ) h0
  have hPv : (P.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
    have h1 : z • ((P.map (algebraMap ℝ ℂ)) *ᵥ v) = 0 := by
      calc
        z • ((P.map (algebraMap ℝ ℂ)) *ᵥ v)
            = (P.map (algebraMap ℝ ℂ)) *ᵥ (z • v) := by rw [Matrix.mulVec_smul]
        _ = (P.map (algebraMap ℝ ℂ)) *ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v) := by rw [heigA]
        _ = ((P.map (algebraMap ℝ ℂ)) * (A.map (algebraMap ℝ ℂ))) *ᵥ v := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hPAc, Matrix.zero_mulVec]
    exact (smul_eq_zero.1 h1).resolve_left hz0
  have heigAP : ((A - P).map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
    have hmap : (A - P).map (algebraMap ℝ ℂ) =
        A.map (algebraMap ℝ ℂ) - P.map (algebraMap ℝ ℂ) := by
      ext i j; simp
    rw [hmap, Matrix.sub_mulVec, heigA, hPv, sub_zero]
  exact (isHurwitzStable_iff_forall_eigenvector (A - P)).1 hH z v hv heigAP

end EquivalenceAndConvergence

section Witnesses

/-- **Positive witness:** the non-diagonal `3 × 3` matrix `Matrix.semisimpleWitnessMatrix` is
semistable with non-defective zero eigenvalue. -/
theorem semisimpleWitnessMatrix_isSemistableNondefectiveZero :
    IsSemistableNondefectiveZero semisimpleWitnessMatrix := by
  obtain ⟨hP, hAP, hPA, hfix, _, _, hH, _, _⟩ := semisimpleWitness_properties
  exact isSemistableNondefectiveZero_of_idempotent_of_isHurwitzStable hP hAP hPA hfix hH

/-- **Sharpness witness 1:** `Matrix.nilpotentJordanTwo` (`[[0, 1], [0, 0]]`) satisfies the nonzero
eigenvalue condition vacuously, yet fails `IsSemistableNondefectiveZero` because `0` is defective.
-/
theorem not_isSemistableNondefectiveZero_nilpotentJordanTwo :
    (∀ z : ℂ, aeval z nilpotentJordanTwo.charpoly = 0 → z ≠ 0 → z.re < 0) ∧
      ¬ IsSemistableNondefectiveZero nilpotentJordanTwo := by
  have hchar : nilpotentJordanTwo.charpoly = X ^ 2 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    have h00 : nilpotentJordanTwo.charmatrix 0 0 = X := by simp [Matrix.charmatrix_apply_eq]
    have h11 : nilpotentJordanTwo.charmatrix 1 1 = X := by simp [Matrix.charmatrix_apply_eq]
    have h01 : nilpotentJordanTwo.charmatrix 0 1 = -1 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1)]
      simp
    have h10 : nilpotentJordanTwo.charmatrix 1 0 = 0 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
      simp
    rw [h00, h11, h01, h10]
    ring
  have hspec : ∀ z : ℂ, aeval z nilpotentJordanTwo.charpoly = 0 → z ≠ 0 → z.re < 0 := by
    intro z hz hz0
    rw [hchar, map_pow, aeval_X, pow_eq_zero_iff (by norm_num)] at hz
    exact absurd hz hz0
  refine ⟨hspec, fun h ↦ ?_⟩
  have hnot := nilpotentJordanTwo_not_exists_semisimpleProj.2
  exact hnot (exists_semisimpleProj_of_ker_pow_two_eq_ker.1 h.2)

/-- **Sharpness witness 2:** `Matrix.unstableDiagTwo` (`diag(0, 1)`) has non-defective zero
eigenvalue, yet fails `IsSemistableNondefectiveZero` because `1` is a positive eigenvalue. -/
theorem not_isSemistableNondefectiveZero_unstableDiagTwo :
    LinearMap.ker (unstableDiagTwo.mulVecLin ^ 2) = LinearMap.ker unstableDiagTwo.mulVecLin ∧
      ¬ IsSemistableNondefectiveZero unstableDiagTwo := by
  obtain ⟨hP, hAP, hPA, hfix, hnot_spec, _⟩ := unstableDiagTwo_not_isHurwitzStable_sub
  exact ⟨exists_semisimpleProj_of_ker_pow_two_eq_ker.2 ⟨unstableDiagTwoProj, hP, hAP, hPA, hfix⟩,
    fun h ↦ hnot_spec h.1⟩

end Witnesses

end Matrix
