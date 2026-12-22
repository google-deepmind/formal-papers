/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Solvability Criterion for Discrete-Time Lyapunov Equations

This module proves Barraud's spectral solvability criterion for the discrete-time Lyapunov (Stein)
equation $B - A^\top B A = C$ and its dual $B - A B A^\top = C$ over $\mathbb{R}$, on canonical
square `Matrix` carriers under standard Lean axioms:

1. **Spectrum of real transpose**: `(Aᵀ.map Complex.ofRealHom)` and `(A.map Complex.ofRealHom)` have
   identical complex spectra (`spectrum_transpose_map_ofRealHom`).
2. **Spectral bijectivity and linear equivalence**: whenever every pair of complex eigenvalues
   `μ₁, μ₂ ∈ spectrum ℂ (A.map Complex.ofRealHom)` satisfies `μ₁ * μ₂ ≠ 1`, both
   `steinLinearMap A` and `steinLinearMap Aᵀ` are bijective
   (`bijective_steinLinearMap_of_spectrum_mul_ne_one`,
   `bijective_steinLinearMap_transpose_of_spectrum_mul_ne_one`), yielding an explicit `ℝ`-linear
   automorphism `steinLinearEquivOfSpectrum` and unique solvability
   `existsUnique_steinLinearMap_transpose_of_spectrum_mul_ne_one`.
3. **Symmetry characterization and failure for non-symmetric right-hand sides**: for any bijective
   `steinLinearMap A`, `B.IsSymm ↔ (steinLinearMap A B).IsSymm`
   (`isSymm_iff_steinLinearMap_isSymm_of_bijective`); hence symmetric `C` admits a unique symmetric
   solution `B` (`existsUnique_isSymm_steinLinearMap_transpose_of_isSymm`), while non-symmetric `C`
   admits no symmetric solution (`not_exists_isSymm_steinLinearMap_of_not_isSymm`).
4. **Schur implication and non-Schur witnesses**: `Matrix.IsSchurStable` implies the spectral
   product condition (`IsSchurStable.forall_spectrum_mul_ne_one`), and explicit `Fin 2` matrices
   witness that non-Schur hyperbolic matrices can satisfy the criterion (`diag(2, 1/3)`), while
   reciprocal eigenvalues (`diag(2, 1/2)`) violate it and non-symmetric `C` fails symmetric
   solvability (`exists_steinLinearMap_spectral_witnesses`).

## Main definitions

- `Matrix.steinLinearEquivOfSpectrum`: `ℝ`-linear automorphism `Matrix n n ℝ ≃ₗ[ℝ] Matrix n n ℝ`
  induced by `steinLinearMap A` when `∀ μ₁ μ₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1`.

## Main results

- `Matrix.bijective_steinLinearMap_of_spectrum_mul_ne_one`,
  `Matrix.bijective_steinLinearMap_transpose_of_spectrum_mul_ne_one`,
  `Matrix.isUnit_steinLinearMap_of_spectrum_mul_ne_one`,
  `Matrix.steinLinearEquivOfSpectrum_apply`,
  `Matrix.steinLinearMap_steinLinearEquivOfSpectrum_symm`,
  `Matrix.existsUnique_steinLinearMap_transpose_of_spectrum_mul_ne_one`.
- `Matrix.isSymm_iff_steinLinearMap_isSymm_of_bijective`,
  `Matrix.existsUnique_isSymm_steinLinearMap_transpose_of_isSymm`,
  `Matrix.not_exists_isSymm_steinLinearMap_of_not_isSymm`.
- `Matrix.IsSchurStable.forall_spectrum_mul_ne_one`,
  `Matrix.exists_steinLinearMap_spectral_witnesses`.

## References

- P. Lancaster and L. Rodman, *Algebraic Riccati Equations*, Clarendon Press, Oxford, 1995,
  ISBN `978-0-19-853795-3`, Chapters 1–5 (discrete Lyapunov equations and Barraud's spectral
  criterion).
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411, ISBN `978-0-521-54823-6`.
* Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing Jiang, *Stochastic generalized Kolmogorov systems
  with small diffusion: II. Explicit approximations for periodic solutions in distribution*,
  arXiv:2407.09901 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

section SpectralSolvability

private lemma spectrum_transpose_map_ofRealHom {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    spectrum ℂ (Aᵀ.map Complex.ofRealHom) = spectrum ℂ (A.map Complex.ofRealHom) := by
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hT : μ • (1 : Matrix n n ℂ) - Aᵀ.map Complex.ofRealHom =
      (μ • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)ᵀ := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  rw [hT, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_transpose]

private lemma mem_spectrum_of_transpose_mul_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {X : Matrix n n ℂ} {μ : ℂ} {i₀ j₀ : n} (hij : X i₀ j₀ ≠ 0)
    (hAX : (A.map Complex.ofRealHom)ᵀ * X = μ • X) :
    μ ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
  rw [← spectrum_transpose_map_ofRealHom]
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun i ↦ X i j₀, ?_, ?_⟩
  · exact fun hv ↦ hij (congrFun hv i₀)
  · ext i
    have hAi := congrFun (congrFun hAX i) j₀
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using hAi

private lemma injective_steinLinearMap_of_spectrum_mul_ne_one
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hspec : ∀ μ₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ μ₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1) :
    Function.Injective (steinLinearMap A) := by
  rw [injective_iff_map_eq_zero]
  intro B hB
  by_contra hB_ne
  -- Step 1: Complexify `B` into the invariant subspace `V = {X | Aℂᵀ * X * Aℂ = X}`.
  let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
  let Bℂ : Matrix n n ℂ := B.map Complex.ofRealHom
  have hBℂ_ne : Bℂ ≠ 0 := fun h0 ↦ hB_ne <| by
    ext i j
    have hij := congrArg (fun M : Matrix n n ℂ ↦ M i j) h0
    simpa [Bℂ] using hij
  have hBℂ_eq : Aℂᵀ * Bℂ * Aℂ = Bℂ := by
    have hsub : B - Aᵀ * B * A = 0 := by simpa [steinLinearMap_apply] using hB
    have hmap : Bℂ - Aℂᵀ * Bℂ * Aℂ = 0 := by
      ext i j
      have hij := congrArg (fun M : Matrix n n ℝ ↦ Complex.ofReal (M i j)) hsub
      simpa [Aℂ, Bℂ, Matrix.mul_apply] using hij
    exact (sub_eq_zero.mp hmap).symm
  let V : Submodule ℂ (Matrix n n ℂ) :=
    { carrier := {X : Matrix n n ℂ | Aℂᵀ * X * Aℂ = X}
      zero_mem' := by simp
      add_mem' := fun {X Y} hX hY ↦ by
        simp only [Set.mem_ofPred_eq] at hX hY ⊢
        rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
      smul_mem' := fun c {X} hX ↦ by
        simp only [Set.mem_ofPred_eq] at hX ⊢
        rw [Matrix.mul_smul, Matrix.smul_mul, hX] }
  have : Nontrivial V := ⟨⟨⟨Bℂ, hBℂ_eq⟩, 0, fun h ↦ hBℂ_ne (congrArg Subtype.val h)⟩⟩
  -- Step 2: Find an eigenvector `X ∈ V` of left multiplication by `Aℂᵀ` with eigenvalue `μ₁`.
  let L : Module.End ℂ V :=
    { toFun := fun X ↦ ⟨Aℂᵀ * X.val, by
        change Aℂᵀ * (Aℂᵀ * X.val) * Aℂ = Aℂᵀ * X.val
        simpa only [Matrix.mul_assoc] using congrArg (fun M ↦ Aℂᵀ * M) X.property⟩
      map_add' := fun X Y ↦ by ext i j; simp [Matrix.mul_add]
      map_smul' := fun c X ↦ by ext i j; simp }
  obtain ⟨μ₁, hμ₁⟩ := Module.End.exists_eigenvalue L
  obtain ⟨⟨X, hXV⟩, hX_ev, hX_ne⟩ := hμ₁.exists_hasEigenvector
  have hX_mat_ne : X ≠ 0 := fun h0 ↦ hX_ne (Subtype.ext h0)
  have hAX : Aℂᵀ * X = μ₁ • X := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hX_ev)
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : n, X i₀ j₀ ≠ 0 := by
    by_contra! h0
    exact hX_mat_ne (Matrix.ext h0)
  have hμ₁_spec : μ₁ ∈ spectrum ℂ Aℂ := mem_spectrum_of_transpose_mul_eq_smul hij hAX
  -- Step 3: Deduce `μ₁ ≠ 0` and `Aℂᵀ * Xᵀ = μ₁⁻¹ • Xᵀ`, giving `μ₁⁻¹ ∈ spectrum ℂ Aℂ`.
  have hX_right : μ₁ • (X * Aℂ) = X := by
    have hXV' : Aℂᵀ * X * Aℂ = X := hXV
    rwa [hAX, Matrix.smul_mul] at hXV'
  have hμ₁_ne : μ₁ ≠ 0 := fun h0 ↦ hX_mat_ne (by simpa [h0] using hX_right.symm)
  have hAXt : Aℂᵀ * Xᵀ = μ₁⁻¹ • Xᵀ := by
    have ht : μ₁ • (Aℂᵀ * Xᵀ) = Xᵀ := by
      have ht0 := congrArg Matrix.transpose hX_right
      simpa [Matrix.transpose_smul, Matrix.transpose_mul] using ht0
    calc Aℂᵀ * Xᵀ = μ₁⁻¹ • (μ₁ • (Aℂᵀ * Xᵀ)) := by
          rw [smul_smul, inv_mul_cancel₀ hμ₁_ne, one_smul]
      _ = μ₁⁻¹ • Xᵀ := by rw [ht]
  have hijT : Xᵀ j₀ i₀ ≠ 0 := by simpa using hij
  have hμ₂_spec : μ₁⁻¹ ∈ spectrum ℂ Aℂ := mem_spectrum_of_transpose_mul_eq_smul hijT hAXt
  exact hspec μ₁ hμ₁_spec μ₁⁻¹ hμ₂_spec (mul_inv_cancel₀ hμ₁_ne)

section Decidable

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Barraud spectral solvability criterion**: if every pair of complex eigenvalues `μ₁, μ₂` of
`A.map Complex.ofRealHom` satisfies `μ₁ * μ₂ ≠ 1`, then the Stein discrete Lyapunov operator
`steinLinearMap A : B ↦ B - Aᵀ * B * A` is bijective on `Matrix n n ℝ`. -/
theorem bijective_steinLinearMap_of_spectrum_mul_ne_one {A : Matrix n n ℝ}
    (hspec : ∀ μ₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ μ₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1) :
    Function.Bijective (steinLinearMap A) :=
  have hinj := injective_steinLinearMap_of_spectrum_mul_ne_one hspec
  ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Dual form of Barraud's spectral solvability criterion: if every pair of complex eigenvalues
`μ₁, μ₂` of `A.map Complex.ofRealHom` satisfies `μ₁ * μ₂ ≠ 1`, then `steinLinearMap Aᵀ`
(which maps `B ↦ B - A * B * Aᵀ`) is bijective on `Matrix n n ℝ`. -/
theorem bijective_steinLinearMap_transpose_of_spectrum_mul_ne_one {A : Matrix n n ℝ}
    (hspec : ∀ μ₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ μ₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1) :
    Function.Bijective (steinLinearMap Aᵀ) := by
  refine bijective_steinLinearMap_of_spectrum_mul_ne_one ?_
  simpa only [spectrum_transpose_map_ofRealHom] using hspec

/-- Under the spectral condition `μ₁ * μ₂ ≠ 1`, `steinLinearMap A` is a unit in `Module.End ℝ
(Matrix n n ℝ)`. -/
theorem isUnit_steinLinearMap_of_spectrum_mul_ne_one {A : Matrix n n ℝ}
    (hspec : ∀ μ₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ μ₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1) :
    IsUnit (steinLinearMap A) :=
  (Module.End.isUnit_iff _).mpr (bijective_steinLinearMap_of_spectrum_mul_ne_one hspec)

/-- Explicit `ℝ`-linear equivalence `Matrix n n ℝ ≃ₗ[ℝ] Matrix n n ℝ` induced by `steinLinearMap A`
under the spectral condition `∀ μ₁ μ₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1`. -/
@[expose]
noncomputable def steinLinearEquivOfSpectrum {A : Matrix n n ℝ}
    (hspec : ∀ μ₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ μ₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1) :
    Matrix n n ℝ ≃ₗ[ℝ] Matrix n n ℝ :=
  LinearEquiv.ofBijective (steinLinearMap A)
    (bijective_steinLinearMap_of_spectrum_mul_ne_one hspec)

@[simp]
theorem steinLinearEquivOfSpectrum_apply {A : Matrix n n ℝ}
    (hspec : ∀ μ₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ μ₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1)
    (B : Matrix n n ℝ) :
    steinLinearEquivOfSpectrum hspec B = steinLinearMap A B := by
  simp [steinLinearEquivOfSpectrum]

/-- Applying `steinLinearMap A` to `(steinLinearEquivOfSpectrum hspec).symm C` yields `C`. -/
theorem steinLinearMap_steinLinearEquivOfSpectrum_symm {A : Matrix n n ℝ}
    (hspec : ∀ μ₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ μ₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1)
    (C : Matrix n n ℝ) :
    steinLinearMap A ((steinLinearEquivOfSpectrum hspec).symm C) = C :=
  (steinLinearEquivOfSpectrum hspec).apply_symm_apply C

/-- Unique solvability of the dual discrete Lyapunov equation `B - A * B * Aᵀ = C` (equivalently
`A * B * Aᵀ - B + C = 0`) for every `C : Matrix n n ℝ` under `μ₁ * μ₂ ≠ 1`. -/
theorem existsUnique_steinLinearMap_transpose_of_spectrum_mul_ne_one {A : Matrix n n ℝ}
    (hspec : ∀ μ₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ μ₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1)
    (C : Matrix n n ℝ) :
    ∃! B : Matrix n n ℝ, B - A * B * Aᵀ = C := by
  have hbij := bijective_steinLinearMap_transpose_of_spectrum_mul_ne_one hspec
  obtain ⟨B, hB⟩ := hbij.2 C
  refine ⟨B, ?_, fun B' hB' ↦ hbij.1 ?_⟩
  · simpa [steinLinearMap_apply] using hB
  · simpa [steinLinearMap_apply, hB] using hB'

/-- Every Schur-stable matrix automatically satisfies the spectral product condition `μ₁ * μ₂ ≠ 1`
because every complex eigenvalue has norm strictly less than `1`. -/
theorem IsSchurStable.forall_spectrum_mul_ne_one {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    ∀ μ₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ μ₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1 := by
  intro μ₁ hμ₁ μ₂ hμ₂ hmul
  have h1 := isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA μ₁ hμ₁
  have h2 := isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA μ₂ hμ₂
  have hprod : ‖μ₁ * μ₂‖ < 1 := by
    calc ‖μ₁ * μ₂‖ = ‖μ₁‖ * ‖μ₂‖ := norm_mul _ _
      _ < 1 * 1 := mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)
      _ = 1 := one_mul 1
  rw [hmul, norm_one] at hprod
  exact lt_irrefl (1 : ℝ) hprod

end Decidable

section Symmetry

variable {n : Type*} [Fintype n]

/-- Whenever `steinLinearMap A` is bijective, a matrix `B` is symmetric if and only if
`steinLinearMap A B` is symmetric. -/
theorem isSymm_iff_steinLinearMap_isSymm_of_bijective {A : Matrix n n ℝ}
    (hbij : Function.Bijective (steinLinearMap A)) (B : Matrix n n ℝ) :
    B.IsSymm ↔ (steinLinearMap A B).IsSymm := by
  refine ⟨isSymm_steinLinearMap A, fun hsymm ↦ ?_⟩
  apply hbij.1
  rw [steinLinearMap_apply, steinLinearMap_apply]
  have htr : (B - Aᵀ * B * A)ᵀ = B - Aᵀ * B * A := hsymm.eq
  simpa [transpose_sub, transpose_mul, Matrix.mul_assoc] using htr

/-- Under Barraud's spectral condition `μ₁ * μ₂ ≠ 1`, every symmetric matrix `C` admits a unique
symmetric solution `B` to `B - A * B * Aᵀ = C`. -/
theorem existsUnique_isSymm_steinLinearMap_transpose_of_isSymm [DecidableEq n]
    {A C : Matrix n n ℝ}
    (hspec : ∀ μ₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ μ₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ₁ * μ₂ ≠ 1)
    (hC : C.IsSymm) :
    ∃! B : Matrix n n ℝ, B.IsSymm ∧ B - A * B * Aᵀ = C := by
  have hbij := bijective_steinLinearMap_transpose_of_spectrum_mul_ne_one hspec
  obtain ⟨B, hB⟩ := hbij.2 C
  have hBsymm : B.IsSymm :=
    (isSymm_iff_steinLinearMap_isSymm_of_bijective hbij B).mpr (hB.symm ▸ hC)
  refine ⟨B, ⟨hBsymm, by simpa [steinLinearMap_apply] using hB⟩, fun B' hB' ↦ hbij.1 ?_⟩
  simpa [steinLinearMap_apply, hB] using hB'.2

/-- A non-symmetric right-hand side `C` cannot admit any symmetric solution `B` to
`steinLinearMap A B = C`. -/
theorem not_exists_isSymm_steinLinearMap_of_not_isSymm {A C : Matrix n n ℝ}
    (hC : ¬ C.IsSymm) :
    ¬ ∃ B : Matrix n n ℝ, B.IsSymm ∧ steinLinearMap A B = C := by
  rintro ⟨B, hB, rfl⟩
  exact hC (isSymm_steinLinearMap A hB)

end Symmetry

end SpectralSolvability

/-! ### Sharpness and non-Schur witnesses on `Fin 2` -/

section FinTwoWitnesses

private lemma spectrum_diagTwo_aux (a b : ℝ) :
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then b else 0
    spectrum ℂ (D.map Complex.ofRealHom) = {(a : ℂ), (b : ℂ)} := by
  dsimp only
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then b else 0).map
        Complex.ofRealHom).det = (μ - (a : ℂ)) * (μ - (b : ℂ)) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      Matrix.of_apply, Complex.ofRealHom_eq_coe, smul_eq_mul]
    norm_num
  rw [hdet, isUnit_iff_ne_zero, not_not, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Explicit `Fin 2` witnesses separating Barraud's spectral criterion from Schur stability and
documenting necessity of symmetry on the right-hand side:
1. `diag(2, 1/3)` is not Schur stable yet satisfies `μ₁ * μ₂ ≠ 1` and yields bijective
   `steinLinearMap`;
2. `diag(2, 1/2)` fails `μ₁ * μ₂ ≠ 1` and admits a nonzero kernel element for `steinLinearMap`;
3. for `A = 0` and non-symmetric `C = E₀₁`, no symmetric `B` solves `B - A * B * Aᵀ = C`. -/
theorem exists_steinLinearMap_spectral_witnesses :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 / 3 else 0
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 / 2 else 0
    let Cns : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    (¬ A₁.IsSchurStable ∧ Function.Bijective (steinLinearMap A₁)) ∧
      (∃ μ₁ ∈ spectrum ℂ (A₂.map Complex.ofRealHom),
        ∃ μ₂ ∈ spectrum ℂ (A₂.map Complex.ofRealHom), μ₁ * μ₂ = 1) ∧
      (∃ B : Matrix (Fin 2) (Fin 2) ℝ, B ≠ 0 ∧ steinLinearMap A₂ B = 0) ∧
      (¬ Cns.IsSymm ∧ ¬ ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm ∧ steinLinearMap 0 B = Cns) := by
  dsimp only
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 / 3 else 0
  let Cns : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro hA₁
    have h2 : (2 : ℂ) ∈ spectrum ℂ (A₁.map Complex.ofRealHom) := by
      rw [spectrum_diagTwo_aux 2 (1 / 3)]
      exact Set.mem_insert _ _
    have hlt := isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA₁ 2 h2
    norm_num at hlt
  · refine bijective_steinLinearMap_of_spectrum_mul_ne_one fun μ₁ hμ₁ μ₂ hμ₂ ↦ ?_
    rw [spectrum_diagTwo_aux 2 (1 / 3)] at hμ₁ hμ₂
    rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;> norm_num
  · refine ⟨2, ?_, (1 / 2 : ℝ), ?_, by norm_num⟩ <;> rw [spectrum_diagTwo_aux 2 (1 / 2)] <;> simp
  · refine ⟨Cns, fun h0 ↦ ?_, ?_⟩
    · have h1 := congrFun (congrFun h0 0) 1
      simp [Cns] at h1
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [steinLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two, Cns]
  · intro hsymm
    have h01 := congrFun (congrFun hsymm.eq 1) 0
    simp at h01
  · exact not_exists_isSymm_steinLinearMap_of_not_isSymm fun hsymm ↦ by
      have h01 := congrFun (congrFun hsymm.eq 1) 0
      simp at h01

end FinTwoWitnesses

end Matrix
