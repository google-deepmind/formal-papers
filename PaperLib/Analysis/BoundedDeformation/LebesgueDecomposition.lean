/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedDeformation.Basic
public import PaperLib.Analysis.BoundedDeformation.Operations
public import PaperLib.Analysis.CalculusOfVariations.MuElliptic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Riesz–Radon Equivalence, Lebesgue Strain Decomposition, and Symmetric-Matrix Functionals

Let `Ω ⊆ ℝⁿ` (`Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))`) be an open set. This module
bridges the variational test-tensor formulation (`TauCeti.MemBD`) and the matrix-valued Radon
strain-measure formulation (`MeasureTheory.MemBD`), proves the canonical Lebesgue–Radon–Nikodym
strain decomposition, and develops symmetric-matrix variational relaxation and Jensen optimality.

## Main declarations

* `TauCeti.SymmMat`, `TauCeti.symmPartToSymmMat`, `TauCeti.symmMatToCLM`,
  `TauCeti.symmMatToMatrix`, `TauCeti.matrixSymmToSymmMat`, `TauCeti.weakSymmGrad`,
  `TauCeti.integral_weakSymmGrad_eq_zero_of_memLD0`.
* `TauCeti.memBD_volume_iff_memBD`.
* `MeasureTheory.volumeΩ`, `MeasureTheory.symmDerivDensity`, `MeasureTheory.symmDerivSingular`,
  `MeasureTheory.symmDerivSingularVar`, `MeasureTheory.integrableOn_symmDerivDensity`,
  `MeasureTheory.locallyIntegrableOn_symmDerivDensity`,
  `MeasureTheory.mutuallySingular_symmDerivSingularVar`,
  `MeasureTheory.symmDeriv_eq_symmDerivSingular_add_withDensityᵥ`,
  `MeasureTheory.hasSymmDeriv_of_memLD`, `MeasureTheory.symmDerivSingular_eq_zero_of_memLD`,
  `MeasureTheory.symmDerivSingularVar_eq_zero_of_memLD`,
  `MeasureTheory.symmDerivDensity_ae_eq_of_memLD`.
* `TauCeti.dirichletSymmClass`, `TauCeti.symmMatFunctional`, `TauCeti.relaxedSymmMatFunctional`,
  `TauCeti.IsBDSymmMinimizer`, `TauCeti.generalizedSymmMinima`,
  `TauCeti.isBDSymmMinimizer_iff_mem_generalizedSymmMinima`,
  `TauCeti.symmMatFunctional_linear_le_of_mem_dirichletSymmClass`,
  `TauCeti.linear_mem_generalizedSymmMinima`, `TauCeti.isBDSymmMinimizer_linear`.
* `TauCeti.IsPosDefSymmHessianAt`, `TauCeti.HasZeroBDExcessAt`, `TauCeti.ae_hasZeroBDExcessAt`,
  `TauCeti.bmoOnSeminorm`, `TauCeti.MemBMOLoc`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported Distributions ENNReal InnerProductSpace
  Matrix Matrix.Norms.Frobenius NNReal Topology

namespace TauCeti

/-! ### Section 1: Canonical Symmetric-Matrix Hilbert Space `SymmMat n` and `weakSymmGrad` -/

section SymmMat

/-- The real Hilbert space of symmetric `n × n` matrices, realized as a submodule of
`EuclideanSpace ℝ (Fin n × Fin n)` with the Frobenius inner product. -/
def SymmMat (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n)) where
  carrier := {M | ∀ i j : Fin n, M (i, j) = M (j, i)}
  add_mem' hM hN i j := by simp [hM i j, hN i j]
  zero_mem' i j := by simp
  smul_mem' _ _ hM i j := by simp [hM i j]

@[simp, grind =]
theorem mem_symmMat_iff {n : ℕ} {M : EuclideanSpace ℝ (Fin n × Fin n)} :
    M ∈ SymmMat n ↔ ∀ i j : Fin n, M (i, j) = M (j, i) := Iff.rfl

/-- Continuous linear map projecting an operator `A` on `ℝⁿ` onto the symmetric matrix of its
symmetric part `TauCeti.PDE.symmPartOp A` in the standard orthonormal basis. -/
def symmPartToSymmMat (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] SymmMat n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ⟨WithLp.toLp 2 (fun p : Fin n × Fin n ↦
          ⟪TauCeti.PDE.symmPartOp A (EuclideanSpace.single p.2 1), EuclideanSpace.single p.1 1⟫_ℝ),
        fun i j ↦ by
          let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
          let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
          change ⟪TauCeti.PDE.symmPartOp A ej, ei⟫_ℝ = ⟪TauCeti.PDE.symmPartOp A ei, ej⟫_ℝ
          rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_symmPartOp, real_inner_comm]⟩
      map_add' := fun _ _ ↦ by ext ⟨_, _⟩; simp [TauCeti.PDE.symmPartOp_add, inner_add_left]
      map_smul' := fun _ _ ↦ by
        ext ⟨_, _⟩; simp [TauCeti.PDE.symmPartOp_smul, real_inner_smul_left] }

@[simp, grind =]
theorem symmPartToSymmMat_apply (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    (symmPartToSymmMat n A : EuclideanSpace ℝ (Fin n × Fin n)) (i, j) =
      ⟪TauCeti.PDE.symmPartOp A (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ := by rfl

/-- Continuous linear map embedding `S : SymmMat n` as a self-adjoint operator on `ℝⁿ`. -/
def symmMatToCLM (n : ℕ) :
    SymmMat n →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun S ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 fun i ↦
            ∑ j : Fin n, (S : EuclideanSpace ℝ (Fin n × Fin n)) (i, j) * v j
          map_add' := fun _ _ ↦ by ext; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by ext; simp [Finset.mul_sum, mul_left_comm] }
      map_add' := fun _ _ ↦ by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext; simp [Finset.mul_sum, mul_assoc] }

@[simp, grind =]
theorem symmMatToCLM_apply (n : ℕ) (S : SymmMat n) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    symmMatToCLM n S v i = ∑ j : Fin n, (S : EuclideanSpace ℝ (Fin n × Fin n)) (i, j) * v j := by
  rfl

@[simp]
private lemma inner_symmMatToCLM_single (n : ℕ) (S : SymmMat n) (i j : Fin n) :
    ⟪symmMatToCLM n S (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ =
      (S : EuclideanSpace ℝ (Fin n × Fin n)) (i, j) := by
  rw [EuclideanSpace.inner_single_right, one_mul, symmMatToCLM_apply, Finset.sum_eq_single j]
  · simp
  · intro _ _ hk; simp [hk]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Conversion of `S : SymmMat n` to a square `Matrix (Fin n) (Fin n) ℝ`. -/
def symmMatToMatrix (n : ℕ) (S : SymmMat n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (S : EuclideanSpace ℝ (Fin n × Fin n)) (i, j)

theorem symmMatToMatrix_def (n : ℕ) (S : SymmMat n) :
    symmMatToMatrix n S = Matrix.of fun i j ↦ (S : EuclideanSpace ℝ (Fin n × Fin n)) (i, j) := by
  rfl

@[simp, grind =]
theorem symmMatToMatrix_apply (n : ℕ) (S : SymmMat n) (i j : Fin n) :
    symmMatToMatrix n S i j = (S : EuclideanSpace ℝ (Fin n × Fin n)) (i, j) := by rfl

/-- Symmetrized conversion `(1 / 2) • (M + Mᵀ)` from `Matrix (Fin n) (Fin n) ℝ` to `SymmMat n`. -/
def matrixSymmToSymmMat (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : SymmMat n :=
  ⟨WithLp.toLp 2 (fun p : Fin n × Fin n ↦ (1 / 2 : ℝ) * (M p.1 p.2 + M p.2 p.1)),
    mem_symmMat_iff.2 fun i j ↦ by
      change (1 / 2 : ℝ) * (M i j + M j i) = (1 / 2 : ℝ) * (M j i + M i j); ring⟩

theorem matrixSymmToSymmMat_def (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixSymmToSymmMat n M =
      ⟨WithLp.toLp 2 (fun p : Fin n × Fin n ↦ (1 / 2 : ℝ) * (M p.1 p.2 + M p.2 p.1)),
        mem_symmMat_iff.2 fun i j ↦ by
          change (1 / 2 : ℝ) * (M i j + M j i) = (1 / 2 : ℝ) * (M j i + M i j); ring⟩ := by rfl

@[simp, grind =]
theorem matrixSymmToSymmMat_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (matrixSymmToSymmMat n M : EuclideanSpace ℝ (Fin n × Fin n)) (i, j) =
      (1 / 2 : ℝ) * (M i j + M j i) := by rfl

@[simp]
theorem adjoint_symmMatToCLM (n : ℕ) (S : SymmMat n) :
    (symmMatToCLM n S).adjoint = symmMatToCLM n S := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
  rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  simp only [b, EuclideanSpace.basisFun_apply, inner_symmMatToCLM_single]; rw [S.property j i]

@[simp]
theorem symmPartToSymmMat_symmMatToCLM (n : ℕ) (S : SymmMat n) :
    symmPartToSymmMat n (symmMatToCLM n S) = S := by
  ext ⟨i, j⟩; rw [symmPartToSymmMat_apply, symmPartOp_of_adjoint_eq (adjoint_symmMatToCLM n S),
    inner_symmMatToCLM_single]

@[simp]
theorem symmMatToCLM_symmPartToSymmMat (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    symmMatToCLM n (symmPartToSymmMat n A) = TauCeti.PDE.symmPartOp A := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  apply ContinuousLinearMap.ext; intro v; ext i; rw [symmMatToCLM_apply]
  conv_rhs => rw [(b.sum_repr v).symm]
  rw [map_sum]
  simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, symmPartToSymmMat_apply, b, EuclideanSpace.basisFun_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [EuclideanSpace.inner_single_right, mul_comm]

@[simp]
theorem hsNorm_symmMatToCLM (n : ℕ) (S : SymmMat n) : hsNorm (symmMatToCLM n S) = ‖S‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  change hsNorm (symmMatToCLM n S) = ‖(S : EuclideanSpace ℝ (Fin n × Fin n))‖
  rw [hsNorm_eq_sqrt_hsNormSq b, TauCeti.PDE.hsNormSq_eq_sum_inner_sq, EuclideanSpace.norm_eq,
    Finset.sum_comm, Fintype.sum_prod_type]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [b, EuclideanSpace.basisFun_apply, Real.norm_eq_abs, sq_abs]

theorem norm_symmPartToSymmMat (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ‖symmPartToSymmMat n A‖ = hsNorm (TauCeti.PDE.symmPartOp A) := by
  rw [← hsNorm_symmMatToCLM n (symmPartToSymmMat n A), symmMatToCLM_symmPartToSymmMat]

@[simp]
theorem norm_coe_symmPartToSymmMat (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ‖(symmPartToSymmMat n A : EuclideanSpace ℝ (Fin n × Fin n))‖ =
      hsNorm (TauCeti.PDE.symmPartOp A) :=
  norm_symmPartToSymmMat n A

@[simp]
theorem norm_symmMatToMatrix (n : ℕ) (S : SymmMat n) : ‖symmMatToMatrix n S‖ = ‖S‖ := by
  change ‖symmMatToMatrix n S‖ = ‖(S : EuclideanSpace ℝ (Fin n × Fin n))‖
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Real.rpow_two]; rfl

private def symmMatToMatrixCLM (n : ℕ) : SymmMat n →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := symmMatToMatrix n, map_add' := fun _ _ ↦ by ext; rfl,
      map_smul' := fun _ _ ↦ by ext; rfl }

end SymmMat

section WeakSymmGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}

/-- Canonical representative of the weak symmetric gradient `ε(u)` on `Ω` relative to `μ`, chosen
when `u` admits a weak symmetric gradient on `Ω` and `0` otherwise. -/
def weakSymmGrad (μ : Measure E) (Ω : Opens E) (u : E → E) : E → E →L[ℝ] E := by
  classical
  exact if h : ∃ G, HasWeakSymmGradOn μ Ω u G then h.choose else 0

theorem weakSymmGrad_def (μ : Measure E) (Ω : Opens E) (u : E → E) :
    weakSymmGrad μ Ω u =
      let _ := Classical.dec (∃ G, HasWeakSymmGradOn μ Ω u G)
      if h : ∃ G, HasWeakSymmGradOn μ Ω u G then h.choose else 0 := by rfl

theorem hasWeakSymmGradOn_weakSymmGrad_of_exists {u : E → E}
    (h : ∃ G, HasWeakSymmGradOn μ Ω u G) : HasWeakSymmGradOn μ Ω u (weakSymmGrad μ Ω u) := by
  classical simpa only [weakSymmGrad_def, dite_eq_left h] using h.choose_spec

/-- Every `u ∈ LD(Ω)` has `weakSymmGrad μ Ω u` as a weak symmetric gradient on `Ω`. -/
theorem hasWeakSymmGradOn_weakSymmGrad {u : E → E} (hu : MemLD μ Ω u) :
    HasWeakSymmGradOn μ Ω u (weakSymmGrad μ Ω u) :=
  let ⟨_, G, _, hG⟩ := memLD_iff.1 hu; hasWeakSymmGradOn_weakSymmGrad_of_exists ⟨G, hG⟩

/-- Any weak symmetric gradient `G` of `u` agrees a.e. on `Ω` with `weakSymmGrad μ Ω u`. -/
theorem weakSymmGrad_ae_eq [BorelSpace E] {u : E → E} {G : E → E →L[ℝ] E}
    (hG : HasWeakSymmGradOn μ Ω u G) : weakSymmGrad μ Ω u =ᵐ[μ.restrict Ω] G :=
  (hasWeakSymmGradOn_weakSymmGrad_of_exists ⟨G, hG⟩).ae_eq hG

/-- For `u ∈ LD(Ω)`, `weakSymmGrad μ Ω u` is integrable on `Ω`. -/
theorem integrableOn_weakSymmGrad [BorelSpace E] {u : E → E} (hu : MemLD μ Ω u) :
    IntegrableOn (weakSymmGrad μ Ω u) Ω μ :=
  let ⟨_, _, hG_int, hG⟩ := memLD_iff.1 hu; hG_int.congr (weakSymmGrad_ae_eq hG).symm

theorem weakSymmGrad_add_ae [BorelSpace E] {u v : E → E} (hu : MemLD μ Ω u) (hv : MemLD μ Ω v) :
    weakSymmGrad μ Ω (u + v) =ᵐ[μ.restrict Ω] weakSymmGrad μ Ω u + weakSymmGrad μ Ω v :=
  weakSymmGrad_ae_eq ((hasWeakSymmGradOn_weakSymmGrad hu).add (hasWeakSymmGradOn_weakSymmGrad hv))

theorem weakSymmGrad_sub_ae [BorelSpace E] {u v : E → E} (hu : MemLD μ Ω u) (hv : MemLD μ Ω v) :
    weakSymmGrad μ Ω (u - v) =ᵐ[μ.restrict Ω] weakSymmGrad μ Ω u - weakSymmGrad μ Ω v :=
  weakSymmGrad_ae_eq ((hasWeakSymmGradOn_weakSymmGrad hu).sub (hasWeakSymmGradOn_weakSymmGrad hv))

/-- Every compactly-supported closure field `ψ ∈ LD₀(Ω)` has zero-mean weak symmetric gradient on
`Ω`. -/
theorem integral_weakSymmGrad_eq_zero_of_memLD0 [BorelSpace E] {Ω : Opens E} {ψ : E → E}
    (hψ : MemLD0 volume Ω ψ) : ∫ x in Ω, weakSymmGrad volume Ω ψ x = 0 := by
  obtain ⟨G, hG, -, hG_int, happrox⟩ := memLD0_iff.1 hψ
  rw [integral_congr_ae (weakSymmGrad_ae_eq hG)]
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  obtain ⟨φ, hφ_cd, hφ_cpt, hφ_supp, hlt⟩ := happrox ε hε
  let symmCLM : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := LinearMap.toContinuousLinearMap
    { toFun := TauCeti.PDE.symmPartOp
      map_add' := TauCeti.PDE.symmPartOp_add
      map_smul' := TauCeti.PDE.symmPartOp_smul }
  have hfd_int : Integrable (fderiv ℝ φ) volume :=
    (hφ_cd.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hφ_cpt.fderiv ℝ)
  have hDφ_int : Integrable (fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ φ x)) volume :=
    symmCLM.integrable_comp hfd_int
  have hzero : ∫ x in Ω, TauCeti.PDE.symmPartOp (fderiv ℝ φ x) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (hφ_supp hm), TauCeti.PDE.symmPartOp_zero]]
    change ∫ x, symmCLM (fderiv ℝ φ x) = 0
    rw [symmCLM.integral_comp_comm hfd_int,
      integral_fderiv_eq_zero_of_hasCompactSupport hφ_cd hφ_cpt, map_zero]
  have hsub_int := hG_int.sub (hDφ_int.integrableOn (s := (Ω : Set E)))
  have hhs_int : IntegrableOn
      (fun x ↦ hsNorm (G x - TauCeti.PDE.symmPartOp (fderiv ℝ φ x))) Ω volume :=
    (hsub_int.norm.const_mul √(Module.finrank ℝ E : ℝ)).mono'
      (continuous_hsNorm.comp_aestronglyMeasurable hsub_int.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hsNorm_nonneg _)]
        exact hsNorm_le_sqrt_finrank_mul_opNorm _)
  have hnn : 0 ≤ ∫ x in Ω, ‖ψ x - φ x‖ := integral_nonneg fun x ↦ norm_nonneg (ψ x - φ x)
  calc ‖∫ x in Ω, G x‖
      = ‖∫ x in Ω, (G x - TauCeti.PDE.symmPartOp (fderiv ℝ φ x))‖ := by
        rw [integral_sub hG_int hDφ_int.integrableOn, hzero, sub_zero]
    _ ≤ ∫ x in Ω, ‖G x - TauCeti.PDE.symmPartOp (fderiv ℝ φ x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ω, hsNorm (G x - TauCeti.PDE.symmPartOp (fderiv ℝ φ x)) :=
        integral_mono hsub_int.norm hhs_int fun _ ↦ opNorm_le_hsNorm _
    _ ≤ ε := by linarith

end WeakSymmGrad

/-! ### Section 2: Standard Lean axioms Riesz–Radon Equivalence `TauCeti.memBD_volume_iff_memBD` -/

section RieszRadonEquivalence

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private def testFunctionToBCF : 𝓓(Ω, ℝ) →ₗ[ℝ] (Ω →ᵇ ℝ) where
  toFun φ := φ.toCompactlySupportedContinuousMap.toBoundedContinuousFunction
  map_add' _ _ := by
    ext; simp [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
      TestFunction.toCompactlySupportedContinuousMap_apply]
  map_smul' _ _ := by
    ext; simp [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
      TestFunction.toCompactlySupportedContinuousMap_apply]

private lemma testFunctionToBCF_injective : Function.Injective (testFunctionToBCF (Ω := Ω)) := by
  intro φ ψ h; ext x; by_cases hx : x ∈ Ω
  · simpa [testFunctionToBCF, TestFunction.toCompactlySupportedContinuousMap_apply] using
      congr_arg (fun g : Ω →ᵇ ℝ ↦ g ⟨x, hx⟩) h
  · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm),
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm)]

private lemma abs_testFunction_le_norm_bcf (φ : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    |φ x| ≤ ‖testFunctionToBCF φ‖ := by
  by_cases hx : x ∈ Ω
  · simpa [testFunctionToBCF, TestFunction.toCompactlySupportedContinuousMap_apply,
      Real.norm_eq_abs] using
      BoundedContinuousFunction.norm_coe_le_norm (testFunctionToBCF φ) ⟨x, hx⟩
  · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm), abs_zero]
    exact norm_nonneg _

private lemma isFiniteMeasure_rieszMeasure_of_bound [LocallyCompactSpace Ω]
    (P : C_c(Ω, ℝ) →ₚ[ℝ] ℝ) {M : ℝ}
    (hP : ∀ f : C_c(Ω, ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → P f ≤ M) :
    IsFiniteMeasure (_root_.RealRMK.rieszMeasure P) := by
  constructor
  have hreg : (_root_.RealRMK.rieszMeasure P).Regular := inferInstance
  refine (?_ : _root_.RealRMK.rieszMeasure P Set.univ ≤ ENNReal.ofReal M).trans_lt
    ENNReal.ofReal_lt_top
  rw [hreg.innerRegular.measure_eq_iSup isOpen_univ]
  refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hK ↦ ?_
  obtain ⟨f₀, hf1, hf2, _, hf3⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  exact (_root_.RealRMK.rieszMeasure_le_of_eq_one P (fun x ↦ (hf3 x).1) hK
    (fun _ hx ↦ hf1 hx)).trans (ENNReal.ofReal_le_ofReal
      (hP ⟨f₀, hasCompactSupport_def.mpr hf2⟩ (fun x ↦ (hf3 x).1) (fun x ↦ (hf3 x).2)))

private lemma exists_signedMeasure_of_bounded_testFunction_linear
    (T : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ φ : 𝓓(Ω, ℝ), ‖T φ‖ ≤ M * ‖testFunctionToBCF φ‖) :
    ∃ σ : SignedMeasure Ω, ∀ φ : 𝓓(Ω, ℝ),
      ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; σ] = T φ := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let S : Submodule ℝ (Ω →ᵇ ℝ) := LinearMap.range (testFunctionToBCF (Ω := Ω))
  let e : 𝓓(Ω, ℝ) ≃ₗ[ℝ] S := LinearEquiv.ofInjective _ testFunctionToBCF_injective
  let T₀ : S →L[ℝ] ℝ := LinearMap.mkContinuous (T.comp e.symm.toLinearMap) M fun y ↦ by
    have hy : testFunctionToBCF (e.symm y) = y.val := congr_arg Subtype.val (e.apply_symm_apply y)
    simpa [hy] using hT (e.symm y)
  have hT₀_norm : ‖T₀‖ ≤ M := T₀.opNorm_le_bound hM fun y ↦ by
    have hy : testFunctionToBCF (e.symm y) = y.val := congr_arg Subtype.val (e.apply_symm_apply y)
    simpa [T₀, hy] using hT (e.symm y)
  obtain ⟨G, hG_ext, hG_norm⟩ := exists_extension_norm_eq S T₀
  let ccToBCF : C_c(Ω, ℝ) →ₗ[ℝ] (Ω →ᵇ ℝ) :=
    { toFun := CompactlySupportedContinuousMap.toBoundedContinuousFunction
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  let Λ : C_c(Ω, ℝ) →ₗ[ℝ] ℝ := G.toLinearMap.comp ccToBCF
  have hΛ_bound : ∀ f : C_c(Ω, ℝ), |Λ f| ≤ M * ‖f.toBoundedContinuousFunction‖ := fun f ↦
    (Real.norm_eq_abs _).symm.trans_le ((G.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hG_norm.trans_le hT₀_norm) (norm_nonneg _)))
  have hΛ_ord : ∀ f : C_c(Ω, ℝ), BddAbove (Λ '' Icc 0 f) := fun f ↦ by
    refine ⟨M * ‖f.toBoundedContinuousFunction‖, ?_⟩; rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    refine (le_abs_self _).trans ((hΛ_bound g).trans (mul_le_mul_of_nonneg_left
      ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ ?_) hM))
    rw [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply, Real.norm_eq_abs,
      abs_of_nonneg (hg0 x)]
    exact (hgf x).trans ((le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using
        BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction x))
  have hunit : ∀ g : C_c(Ω, ℝ), (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) → |Λ g| ≤ M := fun g hg0 hg1 ↦
    (hΛ_bound g).trans ((mul_le_mul_of_nonneg_left
      ((BoundedContinuousFunction.norm_le zero_le_one).2 fun x ↦ by
        simp [Real.norm_eq_abs, abs_of_nonneg (hg0 x), hg1 x]) hM).trans_eq (mul_one M))
  let Ppos := TauCeti.RealRMK.posPart Λ hΛ_ord
  let Pneg := TauCeti.RealRMK.negPart Λ hΛ_ord
  have : IsFiniteMeasure (_root_.RealRMK.rieszMeasure Ppos) :=
    isFiniteMeasure_rieszMeasure_of_bound Ppos fun f hf0 hf1 ↦
      TauCeti.RealRMK.posPart_apply_le hΛ_ord hf0 fun g hg0 hgf ↦
        (le_abs_self _).trans (hunit g hg0 fun x ↦ (hgf x).trans (hf1 x))
  have : IsFiniteMeasure (_root_.RealRMK.rieszMeasure Pneg) :=
    isFiniteMeasure_rieszMeasure_of_bound Pneg fun f hf0 hf1 ↦
      TauCeti.RealRMK.negPart_apply_le hΛ_ord hf0 fun g hg0 hgf ↦
        (neg_le_abs _).trans (hunit g hg0 fun x ↦ (hgf x).trans (hf1 x))
  refine ⟨(_root_.RealRMK.rieszMeasure Ppos).toSignedMeasure -
    (_root_.RealRMK.rieszMeasure Pneg).toSignedMeasure, fun φ ↦ ?_⟩
  let f : C_c(Ω, ℝ) := φ.toCompactlySupportedContinuousMap
  have hf_eq : (fun x : Ω ↦ φ x) = ⇑f :=
    funext fun x ↦ (TestFunction.toCompactlySupportedContinuousMap_apply φ x).symm
  rw [hf_eq, VectorMeasure.integral_mul_toSignedMeasure_sub f.integrable f.integrable,
    TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart]
  exact (hG_ext (e φ)).trans (by simp [T₀])

private lemma inner_tensorDiv_smul_symmTensorProd_eq
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (φ : 𝓓(Ω, ℝ)) (j k : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪u x, tensorDiv (TestFunction.postcompCLM
        (ContinuousLinearMap.toSpanSingleton ℝ
          (symmTensorProd (EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single k (1 : ℝ)))) φ) x⟫_ℝ =
      (1 / 2 : ℝ) * (u x j * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single k (1 : ℝ)) +
        u x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j (1 : ℝ))) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  let ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  let S := symmTensorProd ej ek
  let Φ := TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ S) φ
  have hbj : b j = ej := EuclideanSpace.basisFun_apply (Fin n) ℝ j
  have hbk : b k = ek := EuclideanSpace.basisFun_apply (Fin n) ℝ k
  have hdiv : tensorDiv Φ x =
      (1 / 2 : ℝ) • (lineDeriv ℝ (⇑φ) x (b k) • b j + lineDeriv ℝ (⇑φ) x (b j) • b k) := by
    rw [tensorDiv_eq_sum b Φ x]
    have hcoe : (Φ : EuclideanSpace ℝ (Fin n) → _) =
        ⇑(ContinuousLinearMap.toSpanSingleton ℝ S) ∘ ⇑φ := rfl
    have hfd : ∀ m : Fin n, fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → _) x (b m) (b m) =
        lineDeriv ℝ (⇑φ) x (b m) • S (b m) := fun m ↦ by
      rw [hcoe, ((ContinuousLinearMap.toSpanSingleton ℝ S).hasFDerivAt.comp x
        (φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv,
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]; simp
    have hsum : ∀ a d : Fin n,
        ∑ m : Fin n, lineDeriv ℝ (⇑φ) x (b m) • (⟪b a, b m⟫_ℝ • b d) =
          lineDeriv ℝ (⇑φ) x (b a) • b d := fun a d ↦ by
      rw [Finset.sum_eq_single a]; · simp
      · intro m _ hm; simp [orthonormal_iff_ite.1 b.orthonormal, hm.symm]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    have hS : S = symmTensorProd (b j) (b k) := by rw [hbj, hbk]
    simp_rw [hfd, hS, symmTensorProd_apply, smul_comm (lineDeriv ℝ (⇑φ) x _) (1 / 2 : ℝ),
      ← Finset.smul_sum, smul_add, Finset.sum_add_distrib, hsum, ← smul_add]
  change ⟪u x, tensorDiv Φ x⟫_ℝ = _
  rw [hdiv, hbj, hbk, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]; dsimp only [ej, ek]
  rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp only [one_mul, RCLike.conj_to_real]; ring

private lemma integral_inner_tensorDiv_smul_symmTensorProd
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (φ : 𝓓(Ω, ℝ)) (j k : Fin n) :
    ∫ x, ⟪u x, tensorDiv (TestFunction.postcompCLM
        (ContinuousLinearMap.toSpanSingleton ℝ
          (symmTensorProd (EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single k (1 : ℝ)))) φ) x⟫_ℝ =
      (1 / 2 : ℝ) * ∫ x in Ω,
        (u x j * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single k (1 : ℝ)) +
          u x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j (1 : ℝ))) := by
  simp_rw [inner_tensorDiv_smul_symmTensorProd_eq]
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
  simp [TauCeti.lineDeriv_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)]

private lemma matrix_single_sum {α : Type*} [AddCommMonoid α] (f : Fin n → Fin n → ℝ → α)
    (hf0 : ∀ a b, f a b 0 = 0) (j k : Fin n) (c : ℝ) :
    (∑ a : Fin n, ∑ b : Fin n, f a b (Matrix.single j k c a b)) = f j k c := by
  rw [Finset.sum_eq_single j, Finset.sum_eq_single k]
  · rw [Matrix.single_apply_same]
  · intro b _ hb; rw [Matrix.single_apply_of_col_ne j j hb.symm, hf0]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by
      rw [Matrix.single_apply_of_row_ne ha.symm k b, hf0]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private def vectorMeasureOfEntries (σ : Fin n → Fin n → SignedMeasure Ω) :
    VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ) :=
  ∑ j : Fin n, ∑ k : Fin n, VectorMeasure.mapRangeL (VectorMeasure.singleMatrixCLM j k) (σ j k)

private lemma matrixEntry_finsetSum {ι : Type} (t : Finset ι)
    (f : ι → VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ)) (j k : Fin n) :
    (∑ i ∈ t, f i).matrixEntry j k = ∑ i ∈ t, (f i).matrixEntry j k := by
  classical induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, VectorMeasure.matrixEntry_add, ih]

private lemma matrixEntry_vectorMeasureOfEntries (σ : Fin n → Fin n → SignedMeasure Ω)
    (j k : Fin n) : (vectorMeasureOfEntries σ).matrixEntry j k = σ j k := by
  simp only [vectorMeasureOfEntries, matrixEntry_finsetSum]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single k]
  · ext s; simp [Matrix.single_apply_same]
  · intro b _ hb; ext s; simp [Matrix.single_apply_of_col_ne j j hb]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ ?_
    ext s; simp [Matrix.single_apply_of_row_ne ha b k]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma memBD_of_memBD_volume {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : TauCeti.MemBD volume Ω u) : MeasureTheory.MemBD Ω u := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨hu_int, hu_td⟩ := memBD_iff.1 hu
  set M : ℝ := (totalDeformationOn volume Ω u).toReal
  have hentry : ∀ j k : Fin n, ∃ σ : SignedMeasure Ω, ∀ φ : 𝓓(Ω, ℝ),
      ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; σ] =
        -((1 / 2 : ℝ) * ∫ x in Ω, (u x j * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single k 1) +
          u x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1))) := fun j k ↦ by
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    let ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
    let S := symmTensorProd ej ek
    let L : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
      TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ S)
    have hS_norm : hsNorm S ≤ 1 := by
      rw [hsNorm_eq_sqrt_hsNormSq b, hsNormSq_symmTensorProd]
      have hsq := (sq_le_one_iff_abs_le_one _).2
        ((abs_real_inner_le_norm ej ek).trans_eq (by simp [ej, ek]))
      have hej : ‖ej‖ = 1 := by simp [ej]
      have hek : ‖ek‖ = 1 := by simp [ek]
      exact Real.sqrt_le_one.2 (by rw [hej, hek]; linarith)
    have hint : ∀ φ : 𝓓(Ω, ℝ), Integrable (fun x ↦ ⟪u x, tensorDiv (L φ) x⟫_ℝ) volume := fun φ ↦ by
      have hsupp : Function.support (fun x ↦ ⟪u x, tensorDiv (L φ) x⟫_ℝ) ⊆ Ω := fun x hx ↦
        by_contra fun hnot ↦ hx (by
          dsimp only [L, S, ej, ek]; rw [inner_tensorDiv_smul_symmTensorProd_eq]
          simp [TauCeti.lineDeriv_of_notMem_tsupport fun hm ↦ hnot (φ.tsupport_subset hm)])
      exact (integrableOn_iff_integrable_of_support_subset hsupp).1
        ((((MeasureTheory.integrableOn_coord_mul_lineDeriv hu_int φ j ek).add
          (MeasureTheory.integrableOn_coord_mul_lineDeriv hu_int φ k ej)).const_mul _).congr
          (Eventually.of_forall fun x ↦ (inner_tensorDiv_smul_symmTensorProd_eq u φ j k x).symm))
    let T : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun φ ↦ -∫ x, ⟪u x, tensorDiv (L φ) x⟫_ℝ
        map_add' := fun φ ψ ↦ by
          have hadd : ∀ x, ⟪u x, tensorDiv (L (φ + ψ)) x⟫_ℝ =
              ⟪u x, tensorDiv (L φ) x⟫_ℝ + ⟪u x, tensorDiv (L ψ) x⟫_ℝ := fun x ↦ by
            rw [map_add, tensorDiv_add, inner_add_right]
          simp_rw [hadd]; rw [integral_add (hint φ) (hint ψ), neg_add]
        map_smul' := fun c φ ↦ by
          have hsmul : (fun x ↦ ⟪u x, tensorDiv (L (c • φ)) x⟫_ℝ) =
              fun x ↦ c * ⟪u x, tensorDiv (L φ) x⟫_ℝ := by
            ext x; rw [map_smul, tensorDiv_smul, real_inner_smul_right]
          simp only [hsmul, integral_const_mul, RingHom.id_apply, smul_eq_mul]; ring }
    have hunit_T : ∀ ψ : 𝓓(Ω, ℝ), (∀ x, |ψ x| ≤ 1) → ‖T ψ‖ ≤ M := fun ψ hψ1 ↦ by
      have hΦs : ∀ x, ContinuousLinearMap.adjoint (L ψ x) = L ψ x := fun x ↦ by
        change ContinuousLinearMap.adjoint (ψ x • S) = ψ x • S
        rw [map_smul, adjoint_symmTensorProd]
      have hΦn : ∀ x, hsNorm (L ψ x) ≤ 1 := fun x ↦ by
        change hsNorm (ψ x • S) ≤ 1; rw [hsNorm_smul]
        exact (mul_le_mul (hψ1 x) hS_norm (hsNorm_nonneg _) zero_le_one).trans_eq (mul_one 1)
      have hle := ofReal_abs_integral_le_totalDeformationOn (μ := volume) (u := u) (L ψ) hΦs hΦn
      have hTψ : ‖T ψ‖ = |∫ x, ⟪u x, tensorDiv (L ψ) x⟫_ℝ| := by simp [T, Real.norm_eq_abs]
      rw [← hTψ] at hle; exact (ENNReal.ofReal_le_iff_le_toReal hu_td.ne).1 hle
    obtain ⟨σ, hσ⟩ := exists_signedMeasure_of_bounded_testFunction_linear T ENNReal.toReal_nonneg
      fun φ ↦ by
        set R := ‖testFunctionToBCF φ‖
        rcases eq_or_lt_of_le (norm_nonneg (testFunctionToBCF φ)) with hR0 | hRpos
        · simp [testFunctionToBCF_injective
            ((norm_eq_zero.1 hR0.symm).trans (map_zero testFunctionToBCF).symm), R, hR0.symm]
        · have hbound := hunit_T (R⁻¹ • φ) fun x ↦ by
            change |R⁻¹ * φ x| ≤ 1
            rw [abs_mul, abs_of_pos (inv_pos.2 hRpos), inv_mul_le_iff₀ hRpos, mul_one]
            exact abs_testFunction_le_norm_bcf φ x
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hRpos),
            inv_mul_le_iff₀ hRpos] at hbound
          rwa [mul_comm]
    exact ⟨σ, fun φ ↦ (hσ φ).trans (congr_arg Neg.neg
      (integral_inner_tensorDiv_smul_symmTensorProd u φ j k))⟩
  choose σ hσ using hentry
  refine (MeasureTheory.hasSymmDeriv_of_forall_testFunction hu_int (Eu := vectorMeasureOfEntries σ)
    fun φ j k ↦ ?_).memBD
  rw [matrixEntry_vectorMeasureOfEntries, hσ j k φ, neg_neg]

private lemma memBD_volume_of_memBD {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MeasureTheory.MemBD Ω u) : TauCeti.MemBD volume Ω u := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hld : ∀ (φ : 𝓓(Ω, ℝ)) x v, lineDeriv ℝ (⇑φ) x v = fderiv ℝ (⇑φ) x v := fun φ x _ ↦
    (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  have hu_int := hu.integrableOn
  obtain ⟨-, -, htest⟩ := MeasureTheory.hasSymmDeriv_iff_testFunction.1 hu.hasSymmDeriv
  let Eu := MeasureTheory.symmDeriv Ω u
  set B : ℝ := ∑ j : Fin n, ∑ k : Fin n,
    ‖ContinuousLinearMap.mul ℝ ℝ‖ * (Eu.matrixEntry j k).variation.real Set.univ
  refine memBD_iff.2 ⟨hu_int, ((totalDeformationOn_le_iff (c := ENNReal.ofReal B)).2
    fun Φ hΦs hΦn ↦ ?_).trans_lt ENNReal.ofReal_lt_top⟩
  let entryCLM (j k : Fin n) :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (innerSL ℝ (b j)).comp (ContinuousLinearMap.apply ℝ _ (b k))
  let φ (j k : Fin n) : 𝓓(Ω, ℝ) := TestFunction.postcompCLM (entryCLM j k) Φ
  have hφ_symm : ∀ j k : Fin n, φ k j = φ j k := fun j k ↦ by
    ext x; change ⟪b k, Φ x (b j)⟫_ℝ = ⟪b j, Φ x (b k)⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_left, hΦs x, real_inner_comm]
  have hφ_le : ∀ j k : Fin n, ∀ x : Ω, ‖φ j k x.val‖ ≤ 1 := fun j k x ↦ by
    change |⟪b j, Φ x.val (b k)⟫_ℝ| ≤ 1
    calc |⟪b j, Φ x.val (b k)⟫_ℝ| ≤ ‖b j‖ * ‖Φ x.val (b k)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖b j‖ * (‖Φ x.val‖ * ‖b k‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖Φ x.val‖ := by simp [b.orthonormal.1]
      _ ≤ hsNorm (Φ x.val) := opNorm_le_hsNorm _
      _ ≤ 1 := hΦn x.val
  let g (j k : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
    (1 / 2 : ℝ) * (u x j * lineDeriv ℝ (⇑(φ j k)) x (EuclideanSpace.single k 1) +
      u x k * lineDeriv ℝ (⇑(φ j k)) x (EuclideanSpace.single j 1))
  have hg_int : ∀ j k : Fin n, IntegrableOn (g j k) Ω volume := fun j k ↦
    (((MeasureTheory.integrableOn_coord_mul_lineDeriv hu_int (φ j k) j _).add
      (MeasureTheory.integrableOn_coord_mul_lineDeriv hu_int (φ j k) k _)).const_mul _).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hpt : ∀ x, ⟪u x, tensorDiv Φ x⟫_ℝ = ∑ j : Fin n, ∑ k : Fin n, g j k x := fun x ↦ by
    rw [tensorDiv_eq_sum b Φ x, ← b.sum_inner_mul_inner (u x)]
    have hfd : ∀ j k : Fin n,
        ⟪fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → _) x (b k) (b k), b j⟫_ℝ =
          lineDeriv ℝ (⇑(φ j k)) x (EuclideanSpace.single k 1) := fun j k ↦ by
      have hcoe : (⇑(φ j k) : EuclideanSpace ℝ (Fin n) → ℝ) = ⇑(entryCLM j k) ∘ ⇑Φ := rfl
      rw [hld (φ j k), hcoe, ((entryCLM j k).hasFDerivAt.comp x
        (Φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv]
      simp [entryCLM, b, EuclideanSpace.basisFun_apply, real_inner_comm]
    have h1 : ∑ j : Fin n, ⟪u x, b j⟫_ℝ *
          ⟪b j, ∑ k : Fin n, fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → _) x (b k) (b k)⟫_ℝ =
        ∑ j : Fin n, ∑ k : Fin n,
          u x j * lineDeriv ℝ (⇑(φ j k)) x (EuclideanSpace.single k 1) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [inner_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [real_inner_comm _ (b j), hfd j k]
          simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    have h2 : ∑ j : Fin n, ∑ k : Fin n,
          u x j * lineDeriv ℝ (⇑(φ j k)) x (EuclideanSpace.single k 1) =
        ∑ j : Fin n, ∑ k : Fin n,
          u x k * lineDeriv ℝ (⇑(φ j k)) x (EuclideanSpace.single j 1) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hφ_symm k j]
    have hhalf : ∀ a c : ℝ, a = c → a = (1 / 2 : ℝ) * (a + c) := fun a c hac ↦ by rw [hac]; ring
    rw [h1, hhalf _ _ h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_add_distrib, Finset.mul_sum]
  have hset : ∫ x, ⟪u x, tensorDiv Φ x⟫_ℝ = ∫ x in Ω, ⟪u x, tensorDiv Φ x⟫_ℝ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (Φ.tsupport_subset (tsupport_tensorDiv_subset Φ hm))]).symm
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hset]; simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    hg_int j k]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦ hg_int j k]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  dsimp only [g]; rw [integral_const_mul, htest (φ j k) j k]
  have hvm := VectorMeasure.norm_integral_le_of_norm_le_const (μ := Eu.matrixEntry j k)
    (B := ContinuousLinearMap.mul ℝ ℝ) (Eventually.of_forall (hφ_le j k))
  rw [one_mul, Real.norm_eq_abs] at hvm; exact (neg_le_abs _).trans hvm

/-- **Riesz–Radon equivalence for `BD(Ω)`. (under standard Lean axioms)** A vector field `u : ℝⁿ →
  ℝⁿ` belongs to the
variational test-tensor space `TauCeti.MemBD volume Ω u` if and only if it belongs to the
Radon strain-measure space `MeasureTheory.MemBD Ω u`. -/
theorem memBD_volume_iff_memBD {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    TauCeti.MemBD volume Ω u ↔ MeasureTheory.MemBD Ω u :=
  ⟨memBD_of_memBD_volume, memBD_volume_of_memBD⟩

end RieszRadonEquivalence

end TauCeti

/-! ### Section 3: Canonical Radon–Nikodym / Lebesgue Decomposition of `symmDeriv Ω u` -/

namespace MeasureTheory

section LebesgueDecomposition

variable {n : ℕ}

/-- Restriction of `n`-dimensional Lebesgue measure to an open subset `Ω ⊆ ℝⁿ`, realized on the
subtype `Ω` via `Measure.comap Subtype.val volume`. -/
def volumeΩ (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Measure Ω :=
  Measure.comap Subtype.val volume

@[grind =]
theorem volumeΩ_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    volumeΩ Ω = Measure.comap Subtype.val volume := by rfl

private lemma measurableEmbedding_opens_coe (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) :=
  MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet

@[simp]
theorem map_subtype_val_volumeΩ (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    (volumeΩ Ω).map Subtype.val = volume.restrict Ω :=
  map_comap_subtypeVal Ω.isOpen.measurableSet volume

/-- `volumeΩ Ω` is `σ`-finite, enabling Radon–Nikodym and Lebesgue decomposition on `Ω`. -/
instance instSigmaFiniteVolumeΩ (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    SigmaFinite (volumeΩ Ω) :=
  ⟨⟨{ set := fun k ↦ Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k + 1 : ℝ)
      set_mem := fun _ ↦ trivial
      finite := fun k ↦ by
        rw [volumeΩ_def, (measurableEmbedding_opens_coe Ω).comap_apply]
        exact (measure_mono (Set.image_preimage_subset _ _)).trans_lt measure_ball_lt_top
      spanning := Set.eq_univ_iff_forall.2 fun x ↦ Set.mem_iUnion.2
        ⟨⌊‖x.val‖⌋₊, by simpa [Metric.mem_ball] using Nat.lt_floor_add_one ‖x.val‖⟩ }⟩⟩

private lemma symmDeriv_matrixEntry_comm (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    (symmDeriv Ω u).matrixEntry j k = (symmDeriv Ω u).matrixEntry k j := by
  ext s; rw [VectorMeasure.matrixEntry_apply, VectorMeasure.matrixEntry_apply]
  exact congr_fun (congr_fun (symmDeriv_isSymm Ω u s) k) j

private def projMatrixCLM (j k : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A j k

/-- The canonical absolutely continuous Radon–Nikodym strain density `E^{ac} u : ℝⁿ → SymmMat n` of
`symmDeriv Ω u` with respect to Lebesgue measure on `Ω` (extended by `0` outside `Ω`). -/
def symmDerivDensity (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → TauCeti.SymmMat n := by
  classical
  exact fun x ↦ if hx : x ∈ Ω then
    TauCeti.matrixSymmToSymmMat n
      (Matrix.of fun j k ↦ ((symmDeriv Ω u).matrixEntry j k).rnDeriv (volumeΩ Ω) ⟨x, hx⟩)
  else 0

theorem symmDerivDensity_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    symmDerivDensity Ω u x =
      let _ := Classical.propDecidable (x ∈ Ω)
      if hx : x ∈ Ω then
        TauCeti.matrixSymmToSymmMat n
          (Matrix.of fun j k ↦ ((symmDeriv Ω u).matrixEntry j k).rnDeriv (volumeΩ Ω) ⟨x, hx⟩)
      else 0 := by rfl

@[simp]
theorem symmDerivDensity_of_notMem (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Ω) : symmDerivDensity Ω u x = 0 := by
  classical simp [symmDerivDensity_def, hx]

theorem symmMatToMatrix_symmDerivDensity_coe (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : Ω) (j k : Fin n) :
    TauCeti.symmMatToMatrix n (symmDerivDensity Ω u x.val) j k =
      ((symmDeriv Ω u).matrixEntry j k).rnDeriv (volumeΩ Ω) x := by
  have hmem : x.val ∈ Ω := x.property
  classical rw [symmDerivDensity_def]; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hmem), TauCeti.symmMatToMatrix_apply,
    TauCeti.matrixSymmToSymmMat_apply, Matrix.of_apply, Matrix.of_apply,
    symmDeriv_matrixEntry_comm Ω u k j]; ring

/-- The canonical singular symmetric-matrix strain measure `(Eu)^s` of `symmDeriv Ω u` on `Ω` with
respect to `volumeΩ Ω`. -/
def symmDerivSingular (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ) :=
  (∑ j : Fin n, ∑ k : Fin n,
    VectorMeasure.mapRangeL (VectorMeasure.singleMatrixCLM j k)
      (((symmDeriv Ω u).matrixEntry j k).singularPart (volumeΩ Ω))).matrixSymmPart

theorem symmDerivSingular_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    symmDerivSingular Ω u =
      (∑ j : Fin n, ∑ k : Fin n,
        VectorMeasure.mapRangeL (VectorMeasure.singleMatrixCLM j k)
          (((symmDeriv Ω u).matrixEntry j k).singularPart (volumeΩ Ω))).matrixSymmPart := by rfl

@[simp]
theorem matrixEntry_symmDerivSingular (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    (symmDerivSingular Ω u).matrixEntry j k =
      ((symmDeriv Ω u).matrixEntry j k).singularPart (volumeΩ Ω) := by
  have hraw : symmDerivSingular Ω u = (TauCeti.vectorMeasureOfEntries
      (fun a b ↦ ((symmDeriv Ω u).matrixEntry a b).singularPart (volumeΩ Ω))).matrixSymmPart := rfl
  rw [hraw, VectorMeasure.matrixEntry_matrixSymmPart, TauCeti.matrixEntry_vectorMeasureOfEntries,
    TauCeti.matrixEntry_vectorMeasureOfEntries, symmDeriv_matrixEntry_comm Ω u k j]
  ext s; simp; ring

/-- Ambient Frobenius total variation measure `|(Eu)^s|` pushed forward from `Ω` to `ℝⁿ`. -/
def symmDerivSingularVar (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (symmDerivSingular Ω u).variation.map Subtype.val

theorem symmDerivSingularVar_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    symmDerivSingularVar Ω u = (symmDerivSingular Ω u).variation.map Subtype.val := by rfl

private lemma integrable_opens_comap_iff_integrableOn {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → E} :
    Integrable (fun x : Ω ↦ f x.val) (volumeΩ Ω) ↔ IntegrableOn f Ω volume := by
  rw [IntegrableOn, ← map_subtype_val_volumeΩ Ω,
    (measurableEmbedding_opens_coe Ω).integrable_map_iff]; rfl

private lemma integrable_symmDerivDensity_volumeΩ (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : Ω ↦ symmDerivDensity Ω u x.val) (volumeΩ Ω) := by
  let M : Ω → Matrix (Fin n) (Fin n) ℝ := fun x ↦ ∑ j : Fin n, ∑ k : Fin n,
    VectorMeasure.singleMatrixCLM j k (((symmDeriv Ω u).matrixEntry j k).rnDeriv (volumeΩ Ω) x)
  have hM_int : Integrable M (volumeΩ Ω) :=
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      (VectorMeasure.singleMatrixCLM j k).integrable_comp (SignedMeasure.integrable_rnDeriv _ _)
  have hM_eq : ∀ x : Ω, M x =
      Matrix.of fun j k ↦ ((symmDeriv Ω u).matrixEntry j k).rnDeriv (volumeΩ Ω) x := fun x ↦ by
    ext j k; simp only [M, Matrix.sum_apply, VectorMeasure.singleMatrixCLM_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single j, Finset.sum_eq_single k]
    · exact Matrix.single_apply_same j k _
    · intro k' _ hk'; exact Matrix.single_apply_of_col_ne j j hk' _
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
    · intro j' _ hj'; exact Finset.sum_eq_zero fun k' _ ↦ Matrix.single_apply_of_row_ne hj' k' k _
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] TauCeti.SymmMat n := LinearMap.toContinuousLinearMap
    { toFun := TauCeti.matrixSymmToSymmMat n
      map_add' := fun _ _ ↦ by ext ⟨_, _⟩; simp; ring
      map_smul' := fun _ _ ↦ by ext ⟨_, _⟩; simp; ring }
  have hfun : (fun x : Ω ↦ symmDerivDensity Ω u x.val) = fun x : Ω ↦ L (M x) := by
    funext x; classical simp [symmDerivDensity_def, x.property, L, hM_eq x]
  exact hfun ▸ L.integrable_comp hM_int

/-- The Radon–Nikodym strain density `symmDerivDensity Ω u` is integrable on `Ω`. -/
theorem integrableOn_symmDerivDensity (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (symmDerivDensity Ω u) Ω volume :=
  integrable_opens_comap_iff_integrableOn.1 (integrable_symmDerivDensity_volumeΩ Ω u)

/-- Because `symmDerivDensity Ω u` vanishes outside `Ω`, it is globally integrable on `ℝⁿ`. -/
theorem integrable_symmDerivDensity (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Integrable (symmDerivDensity Ω u) volume :=
  (integrableOn_iff_integrable_of_support_subset fun _ hx ↦
    by_contra fun hnot ↦ hx (symmDerivDensity_of_notMem Ω u hnot)).1
    (integrableOn_symmDerivDensity Ω u)

/-- The Radon–Nikodym strain density `symmDerivDensity Ω u` is locally integrable on `Ω`. -/
theorem locallyIntegrableOn_symmDerivDensity (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    LocallyIntegrableOn (symmDerivDensity Ω u) Ω volume :=
  (integrableOn_symmDerivDensity Ω u).locallyIntegrableOn

/-- `symmDerivSingularVar Ω u` is a finite Borel measure on `ℝⁿ` (hence locally finite). -/
instance instIsFiniteMeasureSymmDerivSingularVar (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsFiniteMeasure (symmDerivSingularVar Ω u) := by
  rw [symmDerivSingularVar_def]; infer_instance

/-- The pushed-forward singular strain variation `symmDerivSingularVar Ω u` is mutually singular
with respect to Lebesgue measure on `ℝⁿ`. -/
theorem mutuallySingular_symmDerivSingularVar (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    symmDerivSingularVar Ω u ⟂ₘ volume := by
  have hraw_eq : symmDerivSingular Ω u = TauCeti.vectorMeasureOfEntries
      (fun j k ↦ ((symmDeriv Ω u).matrixEntry j k).singularPart (volumeΩ Ω)) :=
    VectorMeasure.ext_matrixEntry fun j k ↦ by
      rw [matrixEntry_symmDerivSingular, TauCeti.matrixEntry_vectorMeasureOfEntries]
  have hvar_le : (symmDerivSingular Ω u).variation ≤ ∑ j : Fin n, ∑ k : Fin n,
      (((symmDeriv Ω u).matrixEntry j k).singularPart (volumeΩ Ω)).variation := by
    rw [hraw_eq]
    refine (VectorMeasure.variation_finsetSum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      (VectorMeasure.variation_finsetSum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun s _ ↦ ?_
    rw [VectorMeasure.mapRangeL_apply, VectorMeasure.singleMatrixCLM_apply]
    set c := (((symmDeriv Ω u).matrixEntry j k).singularPart (volumeΩ Ω)) s
    have h1 : ‖(Matrix.single j k c : Matrix (Fin n) (Fin n) ℝ)‖ = ‖c‖ := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        TauCeti.matrix_single_sum (fun _ _ r ↦ ‖r‖ ^ (2 : ℝ)) (fun _ _ ↦ by simp) j k c,
        Real.rpow_two, Real.sqrt_sq (norm_nonneg c)]
    exact (ofReal_norm _).symm.trans_le ((ENNReal.ofReal_le_ofReal h1.le).trans
      ((ofReal_norm _).trans_le (VectorMeasure.eNorm_measure_le_variation _ s)))
  have hfin_sing : ∀ (t : Finset (Fin n)) (m : Fin n → Measure Ω),
      (∀ i ∈ t, m i ⟂ₘ volumeΩ Ω) → (∑ i ∈ t, m i) ⟂ₘ volumeΩ Ω := by
    intro t m hm; induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (hm a (Finset.mem_insert_self a t)).add_left
        (ih fun x hx ↦ hm x (Finset.mem_insert_of_mem hx))
  have hsum_sing := hfin_sing Finset.univ _ fun j _ ↦ hfin_sing Finset.univ _ fun k _ ↦ by
    have hs := SignedMeasure.mutuallySingular_singularPart
      ((symmDeriv Ω u).matrixEntry j k) (volumeΩ Ω)
    rwa [SignedMeasure.mutuallySingular_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hs
  obtain ⟨S, hS_meas, hS_var, hS_vol⟩ := hsum_sing.mono hvar_le le_rfl
  have hincl := measurableEmbedding_opens_coe Ω
  have hN_meas : MeasurableSet (Subtype.val '' Sᶜ) := hincl.measurableSet_image.2 hS_meas.compl
  refine ⟨(Subtype.val '' Sᶜ)ᶜ, hN_meas.compl, ?_, ?_⟩
  · rw [symmDerivSingularVar_def, Measure.map_apply hincl.measurable hN_meas.compl,
      Set.preimage_compl, Set.preimage_image_eq _ hincl.injective, compl_compl]; exact hS_var
  · rw [compl_compl, ← hincl.comap_apply volume Sᶜ]; exact hS_vol

/-- **Lebesgue–Radon–Nikodym decomposition of `symmDeriv Ω u`.** The symmetric distributional
derivative splits into its mutually singular part `symmDerivSingular Ω u` plus the Lebesgue density
measure generated by `symmDerivDensity Ω u`. -/
theorem symmDeriv_eq_symmDerivSingular_add_withDensityᵥ (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    symmDeriv Ω u =
      symmDerivSingular Ω u +
        show VectorMeasure Ω (Matrix (Fin n) (Fin n) ℝ) from
          (volumeΩ Ω).withDensityᵥ
            (fun x : Ω ↦ TauCeti.symmMatToMatrix n (symmDerivDensity Ω u x.val)) := by
  have hint : Integrable (fun x : Ω ↦ TauCeti.symmMatToMatrix n (symmDerivDensity Ω u x.val))
      (volumeΩ Ω) :=
    ((TauCeti.symmMatToMatrixCLM n).integrable_comp
      (integrable_symmDerivDensity_volumeΩ Ω u)).congr (Eventually.of_forall fun _ ↦ rfl)
  refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
  rw [VectorMeasure.matrixEntry_add, matrixEntry_symmDerivSingular,
    VectorMeasure.matrixEntry_withDensityᵥ hint j k]
  simp_rw [symmMatToMatrix_symmDerivDensity_coe]
  exact (((symmDeriv Ω u).matrixEntry j k).singularPart_add_withDensity_rnDeriv_eq (volumeΩ Ω)).symm

private lemma integrable_ldMatrixDensity {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : TauCeti.MemLD volume Ω u) :
    Integrable (fun x : Ω ↦ TauCeti.symmMatToMatrix n
      (TauCeti.symmPartToSymmMat n (TauCeti.weakSymmGrad volume Ω u x.val))) (volumeΩ Ω) :=
  (integrable_opens_comap_iff_integrableOn
    (f := fun x ↦ TauCeti.symmMatToMatrix n
      (TauCeti.symmPartToSymmMat n (TauCeti.weakSymmGrad volume Ω u x)))).2
    ((((TauCeti.symmMatToMatrixCLM n).comp (TauCeti.symmPartToSymmMat n)).integrable_comp
      (TauCeti.integrableOn_weakSymmGrad hu)).congr (Eventually.of_forall fun _ ↦ rfl))

/-- **Consistency of `HasSymmDeriv` on `LD(Ω)`.** Every `u ∈ LD(Ω)` has symmetric distributional
derivative given by the density measure of `symmPartToSymmMat n (weakSymmGrad volume Ω u)`. -/
theorem hasSymmDeriv_of_memLD {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : TauCeti.MemLD volume Ω u) :
    HasSymmDeriv Ω u ((volumeΩ Ω).withDensityᵥ (fun x : Ω ↦
      TauCeti.symmMatToMatrix n
        (TauCeti.symmPartToSymmMat n (TauCeti.weakSymmGrad volume Ω u x.val)))) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let G := TauCeti.weakSymmGrad volume Ω u
  have hG_weak := TauCeti.hasWeakSymmGradOn_iff.1 (TauCeti.hasWeakSymmGradOn_weakSymmGrad hu)
  let H : Ω → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ TauCeti.symmMatToMatrix n (TauCeti.symmPartToSymmMat n (G x.val))
  have hH_int : Integrable H (volumeΩ Ω) := integrable_ldMatrixDensity hu
  refine hasSymmDeriv_of_forall_testFunction hu.integrableOn fun φ j k ↦ ?_
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  let ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  let S := TauCeti.symmTensorProd ej ek
  let Φ := TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ S) φ
  have hΦs : ∀ x, ContinuousLinearMap.adjoint (Φ x) = Φ x := fun x ↦ by
    change ContinuousLinearMap.adjoint (φ x • S) = φ x • S
    rw [map_smul, TauCeti.adjoint_symmTensorProd]
  have hH_jk : Integrable (fun x : Ω ↦ H x j k) (volumeΩ Ω) :=
    ((projMatrixCLM j k).integrable_comp hH_int).congr (Eventually.of_forall fun _ ↦ rfl)
  have hrhs : ∫ x, TauCeti.hsInner (stdOrthonormalBasis ℝ _) (G x) (Φ x) ∂volume =
      ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ;
        (((volumeΩ Ω).withDensityᵥ H : VectorMeasure Ω _)).matrixEntry j k] := by
    rw [VectorMeasure.matrixEntry_withDensityᵥ hH_int j k,
      VectorMeasure.integral_mul_withDensityᵥ hH_jk, volumeΩ_def]
    have hcomap : ∫ x : Ω, φ x * H x j k ∂Measure.comap Subtype.val volume =
        ∫ x in Ω, φ x * TauCeti.symmMatToMatrix n (TauCeti.symmPartToSymmMat n (G x)) j k :=
      integral_subtype_comap Ω.isOpen.measurableSet
        (fun x ↦ φ x * TauCeti.symmMatToMatrix n (TauCeti.symmPartToSymmMat n (G x)) j k)
    rw [hcomap, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)]]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change TauCeti.hsInner _ (G x) (φ x • S) = φ x * ⟪TauCeti.PDE.symmPartOp (G x) ek, ej⟫_ℝ
    rw [TauCeti.hsInner_eq_hsInner (stdOrthonormalBasis ℝ _) b, TauCeti.hsInner_smul_right,
      TauCeti.hsInner_symmTensorProd, TauCeti.PDE.inner_symmPartOp, real_inner_comm ej (G x ek),
      real_inner_comm (G x ej) ek]; ring
  rw [(TauCeti.integral_inner_tensorDiv_smul_symmTensorProd u φ j k).symm,
    hG_weak.2.2.2 Φ hΦs, hrhs]

/-- On `LD(Ω)`, the singular part `symmDerivSingular Ω u` vanishes identically. -/
theorem symmDerivSingular_eq_zero_of_memLD {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : TauCeti.MemLD volume Ω u) :
    symmDerivSingular Ω u = 0 := by
  let H : Ω → Matrix (Fin n) (Fin n) ℝ := fun x ↦
    TauCeti.symmMatToMatrix n (TauCeti.symmPartToSymmMat n (TauCeti.weakSymmGrad volume Ω u x.val))
  have hH_int : Integrable H (volumeΩ Ω) := integrable_ldMatrixDensity hu
  have hEu : symmDeriv Ω u = (volumeΩ Ω).withDensityᵥ H := symmDeriv_eq (hasSymmDeriv_of_memLD hu)
  refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
  rw [matrixEntry_symmDerivSingular, VectorMeasure.matrixEntry_zero]
  refine (SignedMeasure.eq_singularPart 0 (fun x ↦ H x j k)
    VectorMeasure.MutuallySingular.zero_left ?_).symm
  rw [zero_add, hEu, VectorMeasure.matrixEntry_withDensityᵥ hH_int j k]

/-- On `LD(Ω)`, the singular variation measure `symmDerivSingularVar Ω u` vanishes identically. -/
theorem symmDerivSingularVar_eq_zero_of_memLD {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : TauCeti.MemLD volume Ω u) :
    symmDerivSingularVar Ω u = 0 := by
  rw [symmDerivSingularVar_def, symmDerivSingular_eq_zero_of_memLD hu,
    VectorMeasure.variation_zero, Measure.map_zero]

/-- On `LD(Ω)`, `symmDerivDensity Ω u` agrees a.e. on `Ω` with
`fun x ↦ symmPartToSymmMat n (weakSymmGrad volume Ω u x)`. -/
theorem symmDerivDensity_ae_eq_of_memLD {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : TauCeti.MemLD volume Ω u) :
    symmDerivDensity Ω u =ᵐ[volume.restrict Ω]
      fun x ↦ TauCeti.symmPartToSymmMat n (TauCeti.weakSymmGrad volume Ω u x) := by
  let H : Ω → Matrix (Fin n) (Fin n) ℝ := fun x ↦
    TauCeti.symmMatToMatrix n (TauCeti.symmPartToSymmMat n (TauCeti.weakSymmGrad volume Ω u x.val))
  have hH_int : Integrable H (volumeΩ Ω) := integrable_ldMatrixDensity hu
  have hEu : symmDeriv Ω u = (volumeΩ Ω).withDensityᵥ H := symmDeriv_eq (hasSymmDeriv_of_memLD hu)
  have hentry : ∀ j k : Fin n,
      (fun x : Ω ↦ H x j k) =ᵐ[volumeΩ Ω] ((symmDeriv Ω u).matrixEntry j k).rnDeriv (volumeΩ Ω) :=
    fun j k ↦ by
      have hH_jk := ((projMatrixCLM j k).integrable_comp hH_int).congr
        (Eventually.of_forall fun _ ↦ rfl)
      refine SignedMeasure.eq_rnDeriv 0 (fun x ↦ H x j k) hH_jk
        VectorMeasure.MutuallySingular.zero_left ?_
      rw [zero_add, hEu, VectorMeasure.matrixEntry_withDensityᵥ hH_int j k]
  have hall : ∀ᵐ x : Ω ∂volumeΩ Ω,
      ∀ j k : Fin n, H x j k = ((symmDeriv Ω u).matrixEntry j k).rnDeriv (volumeΩ Ω) x := by
    rw [Filter.eventually_all]; intro j; rw [Filter.eventually_all]; exact fun k ↦ hentry j k
  rw [← map_subtype_val_volumeΩ Ω, Filter.EventuallyEq]
  refine (measurableEmbedding_opens_coe Ω).ae_map_iff.2 ?_
  filter_upwards [hall] with x hx; ext ⟨j, k⟩
  rw [← TauCeti.symmMatToMatrix_apply, symmMatToMatrix_symmDerivDensity_coe, ← hx j k]; rfl

end LebesgueDecomposition

end MeasureTheory

/-! ### Section 4: `SymmMat` Variational Functionals, Jensen Linear Minimality, and Local Spaces -/

namespace TauCeti

section SymmMatVariational

variable {n : ℕ}

section Defs

variable (f : SymmMat n → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
  (u₀ v u w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- The symmetric Dirichlet competitor class `u₀ + LD₀(Ω)` on an open subset `Ω ⊆ ℝⁿ`. -/
def dirichletSymmClass : Set (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  {w | MemLD0 volume Ω (w - u₀)}

theorem dirichletSymmClass_def : dirichletSymmClass Ω u₀ = {w | MemLD0 volume Ω (w - u₀)} := by rfl

theorem self_mem_dirichletSymmClass : u₀ ∈ dirichletSymmClass Ω u₀ := by
  simpa only [dirichletSymmClass_def, Set.mem_ofPred_eq, sub_self] using
    (MemLD0.zero (μ := volume) (Ω := Ω))

/-- Autonomous variational integral `∫ x in Ω, f (ε(w)(x))` for `f : SymmMat n → ℝ`. -/
def symmMatFunctional : ℝ := ∫ x in Ω, f (symmPartToSymmMat n (weakSymmGrad volume Ω w x))

theorem symmMatFunctional_def :
    symmMatFunctional f Ω w = ∫ x in Ω, f (symmPartToSymmMat n (weakSymmGrad volume Ω w x)) := by
  rfl

/-- Lebesgue–Serrin `L¹(Ω)`-relaxation of `symmMatFunctional f Ω` over `dirichletSymmClass Ω u₀`. -/
def relaxedSymmMatFunctional : ℝ≥0∞ :=
  ⨅ (uSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (_ : ∀ k, uSeq k ∈ dirichletSymmClass Ω u₀)
    (_ : Tendsto (fun k ↦ ∫⁻ x in Ω, ‖uSeq k x - v x‖ₑ) atTop (𝓝 0)),
    liminf (fun k ↦ ENNReal.ofReal (symmMatFunctional f Ω (uSeq k))) atTop

theorem relaxedSymmMatFunctional_def :
    relaxedSymmMatFunctional f Ω u₀ v =
      ⨅ (uSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (_ : ∀ k, uSeq k ∈ dirichletSymmClass Ω u₀)
        (_ : Tendsto (fun k ↦ ∫⁻ x in Ω, ‖uSeq k x - v x‖ₑ) atTop (𝓝 0)),
        liminf (fun k ↦ ENNReal.ofReal (symmMatFunctional f Ω (uSeq k))) atTop := by rfl

theorem iInf_dirichletSymmClass_le_relaxedSymmMatFunctional :
    (⨅ w ∈ dirichletSymmClass Ω u₀, ENNReal.ofReal (symmMatFunctional f Ω w)) ≤
      relaxedSymmMatFunctional f Ω u₀ v := by
  rw [relaxedSymmMatFunctional_def]
  exact le_iInf fun uSeq ↦ le_iInf fun hseq ↦ le_iInf fun _ ↦
    le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun k ↦ iInf₂_le (uSeq k) (hseq k))

/-- `BD`-minimizer predicate for `relaxedSymmMatFunctional f Ω u₀`. -/
def IsBDSymmMinimizer : Prop :=
  MemBD volume Ω u ∧
    ∀ v, MemBD volume Ω v → relaxedSymmMatFunctional f Ω u₀ u ≤ relaxedSymmMatFunctional f Ω u₀ v

theorem isBDSymmMinimizer_def :
    IsBDSymmMinimizer f Ω u₀ u = (MemBD volume Ω u ∧
      ∀ v, MemBD volume Ω v →
        relaxedSymmMatFunctional f Ω u₀ u ≤ relaxedSymmMatFunctional f Ω u₀ v) := by rfl

/-- Generalized minima `GM(𝔉)` of `symmMatFunctional f Ω` over `dirichletSymmClass Ω u₀`: fields in
`BD(Ω)` arising as strong `L¹(Ω)` limits of minimizing sequences in `u₀ + LD₀(Ω)`. -/
def generalizedSymmMinima : Set (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  {u | MemBD volume Ω u ∧
    ∃ uSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ k, uSeq k ∈ dirichletSymmClass Ω u₀) ∧
      Tendsto (fun k ↦ ∫⁻ x in Ω, ‖uSeq k x - u x‖ₑ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ENNReal.ofReal (symmMatFunctional f Ω (uSeq k))) atTop
        (𝓝 (⨅ w ∈ dirichletSymmClass Ω u₀, ENNReal.ofReal (symmMatFunctional f Ω w)))}

theorem generalizedSymmMinima_def :
    generalizedSymmMinima f Ω u₀ = {u | MemBD volume Ω u ∧
      ∃ uSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        (∀ k, uSeq k ∈ dirichletSymmClass Ω u₀) ∧
        Tendsto (fun k ↦ ∫⁻ x in Ω, ‖uSeq k x - u x‖ₑ) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ENNReal.ofReal (symmMatFunctional f Ω (uSeq k))) atTop
          (𝓝 (⨅ w ∈ dirichletSymmClass Ω u₀, ENNReal.ofReal (symmMatFunctional f Ω w)))} := by rfl

end Defs

variable {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {u₀ v u w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

@[simp, grind =]
theorem mem_dirichletSymmClass_iff : w ∈ dirichletSymmClass Ω u₀ ↔ MemLD0 volume Ω (w - u₀) :=
  Iff.rfl

theorem memLD_of_mem_dirichletSymmClass (hu₀ : MemLD volume Ω u₀)
    (hw : w ∈ dirichletSymmClass Ω u₀) : MemLD volume Ω w := by
  have hsum : w = (w - u₀) + u₀ := by ext x; simp
  exact hsum ▸ hw.memLD.add hu₀

theorem relaxedSymmMatFunctional_le_of_mem_dirichletSymmClass {f : SymmMat n → ℝ}
    (hw : w ∈ dirichletSymmClass Ω u₀) :
    relaxedSymmMatFunctional f Ω u₀ w ≤ ENNReal.ofReal (symmMatFunctional f Ω w) := by
  rw [relaxedSymmMatFunctional_def]
  exact iInf_le_of_le (fun _ ↦ w) (iInf_le_of_le (fun _ ↦ hw) (iInf_le_of_le (by simp) (by simp)))

@[simp, grind =]
theorem isBDSymmMinimizer_iff {f : SymmMat n → ℝ} :
    IsBDSymmMinimizer f Ω u₀ u ↔ MemBD volume Ω u ∧
      ∀ v, MemBD volume Ω v →
        relaxedSymmMatFunctional f Ω u₀ u ≤ relaxedSymmMatFunctional f Ω u₀ v := Iff.rfl

@[simp, grind =]
theorem mem_generalizedSymmMinima_iff {f : SymmMat n → ℝ} :
    u ∈ generalizedSymmMinima f Ω u₀ ↔ MemBD volume Ω u ∧
      ∃ uSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        (∀ k, uSeq k ∈ dirichletSymmClass Ω u₀) ∧
        Tendsto (fun k ↦ ∫⁻ x in Ω, ‖uSeq k x - u x‖ₑ) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ENNReal.ofReal (symmMatFunctional f Ω (uSeq k))) atTop
          (𝓝 (⨅ w ∈ dirichletSymmClass Ω u₀, ENNReal.ofReal (symmMatFunctional f Ω w))) := Iff.rfl

private lemma tendsto_ofReal_inv_nat_add_one :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

/-- **Equivalence of `BD`-minimizers and generalized minima.** Whenever `u₀ ∈ LD(Ω)`, a field `u`
minimizes the relaxed functional `relaxedSymmMatFunctional f Ω u₀` over `BD(Ω)` if and only if
`u ∈ generalizedSymmMinima f Ω u₀`. -/
theorem isBDSymmMinimizer_iff_mem_generalizedSymmMinima (f : SymmMat n → ℝ)
    (hu₀ : MemLD volume Ω u₀) :
    IsBDSymmMinimizer f Ω u₀ u ↔ u ∈ generalizedSymmMinima f Ω u₀ := by
  set I := ⨅ w ∈ dirichletSymmClass Ω u₀, ENNReal.ofReal (symmMatFunctional f Ω w)
  have hI_eq : (⨅ v ∈ {v | MemBD volume Ω v}, relaxedSymmMatFunctional f Ω u₀ v) = I :=
    le_antisymm (le_iInf fun w ↦ le_iInf fun hw ↦
      (iInf₂_le w (memLD_of_mem_dirichletSymmClass hu₀ hw).memBD).trans
        (relaxedSymmMatFunctional_le_of_mem_dirichletSymmClass hw))
      (le_iInf fun v ↦ le_iInf fun _ ↦ iInf_dirichletSymmClass_le_relaxedSymmMatFunctional f Ω u₀ v)
  have hI_ne_top : I ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le u₀ (self_mem_dirichletSymmClass Ω u₀))
  rw [isBDSymmMinimizer_iff, mem_generalizedSymmMinima_iff]
  constructor
  · intro ⟨huBD, hmin⟩
    have hleI : relaxedSymmMatFunctional f Ω u₀ u ≤ I := by
      rw [← hI_eq]; exact le_iInf fun v ↦ le_iInf fun hv ↦ hmin v hv
    have hpick : ∀ k : ℕ, ∃ w, w ∈ dirichletSymmClass Ω u₀ ∧
        (∫⁻ x in Ω, ‖w x - u x‖ₑ) < ENNReal.ofReal ((k + 1 : ℝ)⁻¹) ∧
        ENNReal.ofReal (symmMatFunctional f Ω w) < I + ENNReal.ofReal ((k + 1 : ℝ)⁻¹) := fun k ↦ by
      have hε : (0 : ℝ≥0∞) < ENNReal.ofReal ((k + 1 : ℝ)⁻¹) := ENNReal.ofReal_pos.2 (by positivity)
      have hlt := hleI.trans_lt (ENNReal.lt_add_right hI_ne_top hε.ne')
      rw [relaxedSymmMatFunctional_def] at hlt
      obtain ⟨uSeq, hlt⟩ := iInf_lt_iff.1 hlt; obtain ⟨hseq_mem, hlt⟩ := iInf_lt_iff.1 hlt
      obtain ⟨hseq_tend, hseq_liminf⟩ := iInf_lt_iff.1 hlt
      obtain ⟨m, hm_val, hm_dist⟩ :=
        ((frequently_lt_of_liminf_lt (by isBoundedDefault) hseq_liminf).and_eventually
          (hseq_tend.eventually (Iio_mem_nhds hε))).exists
      exact ⟨uSeq m, hseq_mem m, hm_dist, hm_val⟩
    choose w hw_mem hw_dist hw_val using hpick
    exact ⟨huBD, w, hw_mem,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_ofReal_inv_nat_add_one
        (fun _ ↦ zero_le) (fun k ↦ (hw_dist k).le),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using tendsto_const_nhds.add tendsto_ofReal_inv_nat_add_one)
        (fun k ↦ iInf₂_le (w k) (hw_mem k)) (fun k ↦ (hw_val k).le)⟩
  · intro ⟨huBD, uSeq, hseq_mem, hseq_L1, hseq_val⟩
    refine ⟨huBD, fun v _ ↦ (?_ : relaxedSymmMatFunctional f Ω u₀ u ≤ I).trans
      (iInf_dirichletSymmClass_le_relaxedSymmMatFunctional f Ω u₀ v)⟩
    rw [relaxedSymmMatFunctional_def]
    exact iInf_le_of_le uSeq
      (iInf_le_of_le hseq_mem (iInf_le_of_le hseq_L1 hseq_val.liminf_eq.le))

private lemma memLD_linear_of_isBounded
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (A₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    HasWeakSymmGradOn volume Ω (fun x ↦ A₀ x) (fun _ ↦ TauCeti.PDE.symmPartOp A₀) ∧
      MemLD volume Ω (fun x ↦ A₀ x) := by
  have hweak : HasWeakSymmGradOn volume Ω (fun x ↦ A₀ x) (fun _ ↦ TauCeti.PDE.symmPartOp A₀) := by
    have h1 := hasWeakSymmGradOn_of_contDiffOn (μ := volume) (Ω := Ω)
      (A₀.contDiff.contDiffOn (n := 1))
    rwa [show (fun x ↦ TauCeti.PDE.symmPartOp (fderiv ℝ (A₀ : _ → _) x)) =
      fun _ ↦ TauCeti.PDE.symmPartOp A₀ from funext fun x ↦ by rw [A₀.fderiv]] at h1
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  exact ⟨hweak, memLD_iff.2 ⟨(A₀.continuous.continuousOn.integrableOn_compact
    (isCompact_closedBall 0 R)).mono_set hR, _, integrableOn_const (hs := hΩ.measure_lt_top.ne),
    hweak⟩⟩

private lemma integrableOn_comp_symmPartToSymmMat_weakSymmGrad
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {f : SymmMat n → ℝ} {c₁ c₂ : ℝ} (hconv : ConvexOn ℝ Set.univ f) (hlg : HasLinearGrowth f c₁ c₂)
    (hw : MemLD volume Ω w) :
    IntegrableOn (fun x ↦ f (symmPartToSymmMat n (weakSymmGrad volume Ω w x))) Ω volume := by
  have hS := (symmPartToSymmMat n).integrable_comp (integrableOn_weakSymmGrad hw)
  refine (((integrableOn_const (C := (1 : ℝ)) (hs := hΩ.measure_lt_top.ne)).add
      hS.norm).const_mul c₂).mono'
    ((hlg.continuous_of_convexOn hconv).comp_aestronglyMeasurable hS.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hlg.nonneg _)]; exact hlg.upper_bound _

/-- **Jensen optimality of linear maps on `dirichletSymmClass`.** On any bounded open set
`Ω ⊆ ℝⁿ`, for every continuous linear map `A₀` and every globally convex linear-growth integrand
`f : SymmMat n → ℝ`, the linear field `x ↦ A₀ x` minimizes `symmMatFunctional f Ω` over its own
Dirichlet class `(fun x ↦ A₀ x) + LD₀(Ω)`. -/
theorem symmMatFunctional_linear_le_of_mem_dirichletSymmClass
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (A₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {f : SymmMat n → ℝ} {c₁ c₂ : ℝ} (hconv : ConvexOn ℝ Set.univ f) (hlg : HasLinearGrowth f c₁ c₂)
    (hw : w ∈ dirichletSymmClass Ω (fun x ↦ A₀ x)) :
    symmMatFunctional f Ω (fun x ↦ A₀ x) ≤ symmMatFunctional f Ω w := by
  rcases eq_or_ne (volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) 0 with hvol0 | hvol0
  · simp [symmMatFunctional_def, Measure.restrict_eq_zero.2 hvol0]
  obtain ⟨hA₀_weak, hA₀_LD⟩ := memLD_linear_of_isBounded hΩ A₀
  have hw_LD := memLD_of_mem_dirichletSymmClass hA₀_LD hw
  set ψ := w - fun x ↦ A₀ x
  have hψ_LD0 : MemLD0 volume Ω ψ := hw
  have hA₀_ae := weakSymmGrad_ae_eq hA₀_weak
  have hS_A₀ : symmPartToSymmMat n (TauCeti.PDE.symmPartOp A₀) = symmPartToSymmMat n A₀ := by
    ext ⟨i, j⟩
    rw [symmPartToSymmMat_apply, symmPartOp_of_adjoint_eq (adjoint_symmPartOp A₀),
      symmPartToSymmMat_apply]
  have hw_split_ae :
      (fun x ↦ symmPartToSymmMat n (weakSymmGrad volume Ω w x)) =ᵐ[volume.restrict Ω]
        fun x ↦ symmPartToSymmMat n (weakSymmGrad volume Ω ψ x) + symmPartToSymmMat n A₀ := by
    have hsum : w = ψ + fun x ↦ A₀ x := by ext x; simp [ψ]
    filter_upwards [hsum ▸ weakSymmGrad_add_ae hψ_LD0.memLD hA₀_LD, hA₀_ae] with x hx₁ hx₂
    rw [hx₁, Pi.add_apply, map_add, hx₂, hS_A₀]
  have hψ_S_int := (symmPartToSymmMat n).integrable_comp (integrableOn_weakSymmGrad hψ_LD0.memLD)
  have hψ_zero : ∫ x in Ω, symmPartToSymmMat n (weakSymmGrad volume Ω ψ x) = 0 := by
    rw [(symmPartToSymmMat n).integral_comp_comm (integrableOn_weakSymmGrad hψ_LD0.memLD),
      integral_weakSymmGrad_eq_zero_of_memLD0 hψ_LD0, map_zero]
  have hpos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    ENNReal.toReal_pos hvol0 hΩ.measure_lt_top.ne
  have havg_eq : (⨍ x in Ω, symmPartToSymmMat n (weakSymmGrad volume Ω w x)) =
      symmPartToSymmMat n A₀ := by
    rw [setAverage_congr_fun Ω.isOpen.measurableSet (ae_imp_of_ae_restrict hw_split_ae),
      setAverage_eq, integral_add hψ_S_int (integrableOn_const (hs := hΩ.measure_lt_top.ne)),
      hψ_zero, zero_add, setIntegral_const, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  have hjensen := hconv.map_set_average_le (hlg.continuous_of_convexOn hconv).continuousOn
    isClosed_univ hvol0 hΩ.measure_lt_top.ne (Eventually.of_forall fun _ ↦ mem_univ _)
    ((symmPartToSymmMat n).integrable_comp (integrableOn_weakSymmGrad hw_LD))
    (integrableOn_comp_symmPartToSymmMat_weakSymmGrad hΩ hconv hlg hw_LD)
  rw [havg_eq, setAverage_eq, smul_eq_mul] at hjensen
  have hlhs : symmMatFunctional f Ω (fun x ↦ A₀ x) =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * f (symmPartToSymmMat n A₀) := by
    rw [symmMatFunctional_def, integral_congr_ae (hA₀_ae.mono fun _ hx ↦ by rw [hx, hS_A₀]),
      setIntegral_const, smul_eq_mul]
  exact hlhs ▸ (le_inv_mul_iff₀ hpos).1 hjensen

/-- Every continuous linear map `x ↦ A₀ x` belongs to `generalizedSymmMinima` on any bounded open
subset `Ω ⊆ ℝⁿ` for any globally convex linear-growth integrand `f : SymmMat n → ℝ`. -/
theorem linear_mem_generalizedSymmMinima
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (A₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {f : SymmMat n → ℝ} {c₁ c₂ : ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hlg : HasLinearGrowth f c₁ c₂) :
    (fun x ↦ A₀ x) ∈ generalizedSymmMinima f Ω (fun x ↦ A₀ x) := by
  set u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ A₀ x
  have hinf : (⨅ w ∈ dirichletSymmClass Ω u₀, ENNReal.ofReal (symmMatFunctional f Ω w)) =
      ENNReal.ofReal (symmMatFunctional f Ω u₀) :=
    le_antisymm (iInf₂_le u₀ (self_mem_dirichletSymmClass Ω u₀))
      (le_iInf₂ fun w hw ↦ ENNReal.ofReal_le_ofReal
        (symmMatFunctional_linear_le_of_mem_dirichletSymmClass hΩ A₀ hconv hlg hw))
  exact mem_generalizedSymmMinima_iff.2 ⟨(memLD_linear_of_isBounded hΩ A₀).2.memBD, fun _ ↦ u₀,
    fun _ ↦ self_mem_dirichletSymmClass Ω u₀, by simp, by rw [hinf]; exact tendsto_const_nhds⟩

/-- Every continuous linear map `x ↦ A₀ x` is a `BD`-minimizer of `relaxedSymmMatFunctional f Ω`
with its own boundary datum on any bounded open subset `Ω ⊆ ℝⁿ`. -/
theorem isBDSymmMinimizer_linear
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (A₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {f : SymmMat n → ℝ} {c₁ c₂ : ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hlg : HasLinearGrowth f c₁ c₂) :
    IsBDSymmMinimizer f Ω (fun x ↦ A₀ x) (fun x ↦ A₀ x) :=
  (isBDSymmMinimizer_iff_mem_generalizedSymmMinima f (memLD_linear_of_isBounded hΩ A₀).2).2
    (linear_mem_generalizedSymmMinima hΩ A₀ hconv hlg)

end SymmMatVariational

section ExcessAndLocalSpaces

/-- Positive-definiteness of the second Fréchet derivative of `f : SymmMat n → ℝ` at `z`. -/
def IsPosDefSymmHessianAt {n : ℕ} (f : SymmMat n → ℝ) (z : SymmMat n) : Prop :=
  ∀ A : SymmMat n, A ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z A A

theorem isPosDefSymmHessianAt_def {n : ℕ} (f : SymmMat n → ℝ) (z : SymmMat n) :
    IsPosDefSymmHessianAt f z = (∀ A : SymmMat n, A ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z A A) := by
  rfl

@[simp, grind =]
theorem isPosDefSymmHessianAt_iff {n : ℕ} {f : SymmMat n → ℝ} {z : SymmMat n} :
    IsPosDefSymmHessianAt f z ↔ ∀ A : SymmMat n, A ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z A A := Iff.rfl

/-- Every `μ`-elliptic integrand on `SymmMat n` has positive-definite Hessian at every point. -/
theorem IsMuElliptic.isPosDefSymmHessianAt {n : ℕ} {f : SymmMat n → ℝ} {μ : ℝ}
    (hf : IsMuElliptic f μ) (z : SymmMat n) : IsPosDefSymmHessianAt f z :=
  let ⟨_, _, hwith⟩ := hf; fun _ hA ↦ hwith.hessian_pos_of_ne_zero z hA

/-- Canonical `ℝ≥0∞`-valued zero-excess condition at `(x, z)` for `u` on `Ω` in terms of its
Lebesgue strain decomposition `(symmDerivDensity Ω u, symmDerivSingularVar Ω u)`. -/
def HasZeroBDExcessAt {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (z : SymmMat n) : Prop :=
  Tendsto (fun R : ℝ ↦
    (⨍⁻ y in Metric.ball x R, ENNReal.ofReal ‖MeasureTheory.symmDerivDensity Ω u y - z‖ ∂volume) +
      MeasureTheory.symmDerivSingularVar Ω u (Metric.ball x R) / volume (Metric.ball x R))
    (𝓝[>] 0) (𝓝 0)

theorem hasZeroBDExcessAt_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (z : SymmMat n) :
    HasZeroBDExcessAt Ω u x z = Tendsto (fun R : ℝ ↦
      (⨍⁻ y in Metric.ball x R, ENNReal.ofReal ‖MeasureTheory.symmDerivDensity Ω u y - z‖ ∂volume) +
        MeasureTheory.symmDerivSingularVar Ω u (Metric.ball x R) / volume (Metric.ball x R))
      (𝓝[>] 0) (𝓝 0) := by rfl

@[simp, grind =]
theorem hasZeroBDExcessAt_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {z : SymmMat n} :
    HasZeroBDExcessAt Ω u x z ↔ Tendsto (fun R : ℝ ↦
      (⨍⁻ y in Metric.ball x R, ENNReal.ofReal ‖MeasureTheory.symmDerivDensity Ω u y - z‖ ∂volume) +
        MeasureTheory.symmDerivSingularVar Ω u (Metric.ball x R) / volume (Metric.ball x R))
      (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- **Vitali–Lebesgue differentiation for `HasZeroBDExcessAt`. (under standard Lean axioms)** For
  every open set
`Ω ⊆ ℝⁿ` (`1 ≤ n`) and every `u : ℝⁿ → ℝⁿ`, `HasZeroBDExcessAt Ω u x (symmDerivDensity Ω u x)`
holds for Lebesgue-almost every `x ∈ Ω`. -/
theorem ae_hasZeroBDExcessAt {n : ℕ} (hn : 1 ≤ n) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ x ∂volume.restrict Ω, HasZeroBDExcessAt Ω u x (MeasureTheory.symmDerivDensity Ω u x) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h⟩
  let g := MeasureTheory.symmDerivDensity Ω u
  let νs := MeasureTheory.symmDerivSingularVar Ω u
  have hg_int := MeasureTheory.integrable_symmDerivDensity Ω u
  refine ae_restrict_of_ae ?_
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
      hg_int.locallyIntegrable,
    (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure (EuclideanSpace ℝ (Fin n)))
      1).ae_eventually_measure_zero_of_singular
        (MeasureTheory.mutuallySingular_symmDerivSingularVar Ω u)] with x hx_ac hx_s
  rw [hasZeroBDExcessAt_iff]
  have h1 : Tendsto (fun R : ℝ ↦ ⨍⁻ y in Metric.ball x R, ENNReal.ofReal ‖g y - g x‖ ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
    have hreal : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (⨍ y in Metric.closedBall x R, ‖g y - g x‖))
        (𝓝[>] 0) (𝓝 0) := by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hx_ac
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hreal
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
    have hae_eq :=
      (volume : Measure (EuclideanSpace ℝ (Fin n))).addHaar_closedBall_ae_eq_ball_of_ne_zero x R
        hR.ne'
    have hint_norm : IntegrableOn (fun y ↦ ‖g y - g x‖) (Metric.ball x R) volume :=
      (hg_int.integrableOn.sub (integrableOn_const (hs := measure_ball_lt_top.ne))).norm
    have hball_pos : volume (Metric.ball x R) ≠ 0 := (Metric.measure_ball_pos volume x hR).ne'
    have hball_lt : volume (Metric.ball x R) < ∞ := measure_ball_lt_top
    rw [setAverage_congr hae_eq, setLAverage_eq, setAverage_eq, smul_eq_mul, Measure.real_def,
      ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal hint_norm (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hball_pos hball_lt.ne),
      ENNReal.ofReal_toReal hball_lt.ne, div_eq_mul_inv, mul_comm]
  have h2 : Tendsto (fun R : ℝ ↦ νs (Metric.ball x R) / volume (Metric.ball x R))
      (𝓝[>] 0) (𝓝 0) := by
    have hclosed := hx_s.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt volume
      (fun _ ↦ x) id tendsto_id (eventually_mem_nhdsWithin.mono fun R hR ↦
        Metric.mem_closedBall_self (by simpa using hR.le)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hclosed
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
    rw [(measure_congr ((volume : Measure (EuclideanSpace ℝ (Fin n)))
      |>.addHaar_closedBall_ae_eq_ball_of_ne_zero x R hR.ne')).symm]
    exact ENNReal.div_le_div_right (measure_mono Metric.ball_subset_closedBall) _
  simpa only [add_zero] using h1.add h2

section LocalBMO

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `BMO` seminorm of `u` on a subset `K ⊆ E`: the supremum of mean oscillations over all open
balls `B(c, r) ⊆ K`. -/
def bmoOnSeminorm (μ : Measure E) (K : Set E) (u : E → F) : ℝ≥0∞ :=
  ⨆ (c : E) (r : ℝ) (_ : Metric.ball c r ⊆ K),
    ⨍⁻ y in Metric.ball c r, ‖u y - ⨍ z in Metric.ball c r, u z ∂μ‖ₑ ∂μ

theorem bmoOnSeminorm_def (μ : Measure E) (K : Set E) (u : E → F) :
    bmoOnSeminorm μ K u = ⨆ (c : E) (r : ℝ) (_ : Metric.ball c r ⊆ K),
      ⨍⁻ y in Metric.ball c r, ‖u y - ⨍ z in Metric.ball c r, u z ∂μ‖ₑ ∂μ := by rfl

/-- The local `BMO` seminorm on `K` is bounded above by the global `TauCeti.bmoSeminorm`. -/
theorem bmoOnSeminorm_le_bmoSeminorm (μ : Measure E) (K : Set E) (u : E → F) :
    bmoOnSeminorm μ K u ≤ bmoSeminorm u μ := by
  rw [bmoOnSeminorm_def]
  exact iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun _ ↦
    setLAverage_enorm_sub_setAverage_le_bmoSeminorm u μ c r

/-- Membership in `BMO_loc(Ω; F)`: `u` is locally integrable on `Ω` and has finite `BMO` seminorm
on every compact subset `K ⊆ Ω`. -/
def MemBMOLoc (μ : Measure E) (Ω : Opens E) (u : E → F) : Prop :=
  LocallyIntegrableOn u Ω μ ∧ ∀ K : Set E, IsCompact K → K ⊆ Ω → bmoOnSeminorm μ K u < ∞

theorem memBMOLoc_def (μ : Measure E) (Ω : Opens E) (u : E → F) :
    MemBMOLoc μ Ω u = (LocallyIntegrableOn u Ω μ ∧
      ∀ K : Set E, IsCompact K → K ⊆ Ω → bmoOnSeminorm μ K u < ∞) := by rfl

@[simp, grind =]
theorem memBMOLoc_iff (μ : Measure E) (Ω : Opens E) (u : E → F) :
    MemBMOLoc μ Ω u ↔ LocallyIntegrableOn u Ω μ ∧
      ∀ K : Set E, IsCompact K → K ⊆ Ω → bmoOnSeminorm μ K u < ∞ := Iff.rfl

/-- Every global `BMO` function belongs to `BMO_loc(Ω)`. -/
theorem memBMOLoc_of_memBMO {μ : Measure E} {Ω : Opens E} {u : E → F} (hu : MemBMO u μ) :
    MemBMOLoc μ Ω u :=
  ⟨hu.locallyIntegrable.locallyIntegrableOn Ω, fun K _ _ ↦
    (bmoOnSeminorm_le_bmoSeminorm μ K u).trans_lt hu.bmoSeminorm_lt_top⟩

end LocalBMO

end ExcessAndLocalSpaces

end TauCeti

end
