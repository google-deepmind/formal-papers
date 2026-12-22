module

public import PaperLib.InformationTheory.Entropy.Kaniadakis
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Kaniadakis Entropy, Conditional Entropy, and Spectral Comparison Bounds

This module defines the quantum Kaniadakis $\alpha$-entropy `Matrix.kaniadakisEntropy`, the
conditional quantum Kaniadakis $\alpha$-entropy `Matrix.condKaniadakisEntropy`, and the quantum
Kaniadakis $\alpha$-mutual information `Matrix.kaniadakisMutualInfo` on finite-dimensional matrix
algebras over `RCLike 𝕜`, and develops their algebraic, spectral, invariance, classical-limit, and
hyperbolic-sine Jensen comparison properties.

## Main declarations

- `Matrix.kaniadakisEntropy`, `Matrix.kaniadakisEntropy_def`,
  `Matrix.kaniadakisEntropy_zero_param`, `Matrix.kaniadakisEntropy_of_ne_zero`,
  `Matrix.kaniadakisEntropy_neg_param`, `Matrix.kaniadakisEntropy_zero`,
  `Matrix.kaniadakisEntropy_one`, `Matrix.IsHermitian.kaniadakisEntropy_eq_sum`,
  `Matrix.kaniadakisEntropy_conj_of_conjTranspose_mul_self`,
  `Matrix.kaniadakisEntropy_submatrix_equiv`, `Matrix.kaniadakisEntropy_inv_card_smul_one`,
  `Matrix.PosSemidef.kaniadakisEntropy_nonneg`,
  `Matrix.PosSemidef.tendsto_kaniadakisEntropy_nhdsNE_zero`,
  `Matrix.PosSemidef.tendsto_kaniadakisEntropy_nhds_zero`,
  `Matrix.PosSemidef.tendsto_kaniadakisEntropy_nhdsGT_zero`.
- `Matrix.condKaniadakisEntropy`, `Matrix.condKaniadakisEntropy_def`,
  `Matrix.condKaniadakisEntropy_zero_param`, `Matrix.condKaniadakisEntropy_neg_param`,
  `Matrix.kaniadakisMutualInfo`, `Matrix.kaniadakisMutualInfo_def`,
  `Matrix.kaniadakisMutualInfo_neg_param`,
  `Matrix.kaniadakisMutualInfo_eq_sub_condKaniadakisEntropy`.
- `Matrix.exists_condKaniadakisEntropy_pos_fin_two`,
  `Matrix.exists_condKaniadakisEntropy_neg_fin_two`,
  `Matrix.exists_isHermitian_not_tendsto_kaniadakisEntropy_nhdsGT_zero`.
- `Matrix.IsDensityMatrix.condKaniadakisEntropy_nonneg_of_eigenvalues_le`,
  `Matrix.IsDensityMatrix.exists_eigenvalue_gt_inv_card_of_condKaniadakisEntropy_neg`,
  `Matrix.IsDensityMatrix.condKaniadakisEntropy_nonneg_of_zero_nonneg`,
  `Matrix.IsDensityMatrix.condKaniadakisEntropy_pos_of_zero_pos`,
  `Matrix.IsDensityMatrix.condKaniadakisEntropy_zero_neg_of_neg`.

## Formalization Notes

None.

## References

* Narayan S Iyer, Shraddha Sharma, *Quantum-Kaniadakis entropy as a measure of quantum
  correlations through implicit bounds*, arXiv:2510.07241 (2025) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Topology
open Filter

namespace Matrix

section QuantumEntropy

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Quantum Kaniadakis $\alpha$-entropy $S_\alpha^{\mathcal{K}}(\rho)$ of a finite square matrix
`ρ : Matrix m m 𝕜`, equal to `ρ.vonNeumannEntropy` at $\alpha = 0$ and
$(2\alpha)^{-1} \mathrm{Re}\,\mathrm{Tr}\bigl(\kappa_\alpha(\rho)\bigr)$ for $\alpha \neq 0$,
where $\kappa_\alpha = \mathrm{InformationTheory.kaniadakisKernel}(\alpha, \cdot)$ is evaluated via
the Hermitian continuous functional calculus. -/
def kaniadakisEntropy (α : ℝ) (ρ : Matrix m m 𝕜) : ℝ :=
  if α = 0 then ρ.vonNeumannEntropy
  else (2 * α)⁻¹ * RCLike.re (cfc (InformationTheory.kaniadakisKernel α) ρ).trace

/-- Definitional unfolding of `Matrix.kaniadakisEntropy`. -/
theorem kaniadakisEntropy_def (α : ℝ) (ρ : Matrix m m 𝕜) :
    ρ.kaniadakisEntropy α =
      if α = 0 then ρ.vonNeumannEntropy
      else (2 * α)⁻¹ * RCLike.re (cfc (InformationTheory.kaniadakisKernel α) ρ).trace := by rfl

/-- At parameter $\alpha = 0$, `ρ.kaniadakisEntropy 0` reduces to `ρ.vonNeumannEntropy`. -/
@[simp, grind =]
theorem kaniadakisEntropy_zero_param (ρ : Matrix m m 𝕜) :
    ρ.kaniadakisEntropy 0 = ρ.vonNeumannEntropy := by
  simp [kaniadakisEntropy_def]

/-- For nonzero $\alpha$, `ρ.kaniadakisEntropy α` equals
$(2\alpha)^{-1} \mathrm{Re}\,\mathrm{Tr}\bigl(\mathrm{cfc}(\mathrm{kaniadakisKernel}\,\alpha,
\rho)\bigr)$. -/
theorem kaniadakisEntropy_of_ne_zero {α : ℝ} (hα : α ≠ 0) (ρ : Matrix m m 𝕜) :
    ρ.kaniadakisEntropy α =
      (2 * α)⁻¹ * RCLike.re (cfc (InformationTheory.kaniadakisKernel α) ρ).trace := by
  simp [kaniadakisEntropy_def, hα]

/-- Parameter-reflection symmetry: `ρ.kaniadakisEntropy (-α) = ρ.kaniadakisEntropy α` for every
$\alpha \in \mathbb{R}$. -/
@[simp]
theorem kaniadakisEntropy_neg_param (α : ℝ) (ρ : Matrix m m 𝕜) :
    ρ.kaniadakisEntropy (-α) = ρ.kaniadakisEntropy α := by
  by_cases hα : α = 0
  · subst hα; simp
  · have hfun : InformationTheory.kaniadakisKernel (-α) =
        fun x ↦ -InformationTheory.kaniadakisKernel α x := by
      ext x; exact InformationTheory.kaniadakisKernel_neg_param α x
    rw [kaniadakisEntropy_of_ne_zero (neg_ne_zero.mpr hα), kaniadakisEntropy_of_ne_zero hα,
      hfun, cfc_neg, trace_neg, map_neg, show 2 * (-α) = -(2 * α) by ring, inv_neg, neg_mul_neg]

/-- Quantum Kaniadakis entropy of the zero matrix vanishes for every $\alpha \in \mathbb{R}$. -/
@[simp]
theorem kaniadakisEntropy_zero (α : ℝ) : (0 : Matrix m m 𝕜).kaniadakisEntropy α = 0 := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [kaniadakisEntropy_of_ne_zero hα, cfc_apply_zero (R := ℝ),
      InformationTheory.kaniadakisKernel_zero, Algebra.algebraMap_eq_smul_one, zero_smul,
      trace_zero, map_zero, mul_zero]

/-- Quantum Kaniadakis entropy of the identity matrix vanishes for every $\alpha \in \mathbb{R}$.
-/
@[simp]
theorem kaniadakisEntropy_one (α : ℝ) : (1 : Matrix m m 𝕜).kaniadakisEntropy α = 0 := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [kaniadakisEntropy_of_ne_zero hα, cfc_apply_one (R := ℝ),
      InformationTheory.kaniadakisKernel_one, Algebra.algebraMap_eq_smul_one, zero_smul,
      trace_zero, map_zero, mul_zero]

/-- Spectral sum formula for `Matrix.kaniadakisEntropy` on a Hermitian matrix for $\alpha \neq 0$:
$S_\alpha^{\mathcal{K}}(\rho) = (2\alpha)^{-1} \sum_i (\lambda_i^{1 - \alpha} -
\lambda_i^{1 + \alpha}) \mathbf{1}_{\lambda_i > 0}$. -/
theorem IsHermitian.kaniadakisEntropy_eq_sum {ρ : Matrix m m 𝕜} (hρ : ρ.IsHermitian)
    {α : ℝ} (hα : α ≠ 0) :
    ρ.kaniadakisEntropy α =
      (2 * α)⁻¹ * ∑ i, InformationTheory.kaniadakisKernel α (hρ.eigenvalues i) := by
  rw [kaniadakisEntropy_of_ne_zero hα, hρ.trace_cfc, map_sum]
  simp only [RCLike.ofReal_re]

/-- Isometric conjugation invariance: for any isometry $W \in M_{n, m}(\mathbb{K})$ with
$W^* W = I_m$, $(W \rho W^*).\mathrm{kaniadakisEntropy}\ \alpha = \rho.\mathrm{kaniadakisEntropy}\
\alpha$. -/
theorem kaniadakisEntropy_conj_of_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) (α : ℝ) (ρ : Matrix m m 𝕜) :
    (W * ρ * Wᴴ).kaniadakisEntropy α = ρ.kaniadakisEntropy α := by
  by_cases hα : α = 0
  · subst hα
    simp only [kaniadakisEntropy_zero_param]
    exact vonNeumannEntropy_conj_of_conjTranspose_mul_self hW ρ
  · rw [kaniadakisEntropy_of_ne_zero hα, kaniadakisEntropy_of_ne_zero hα,
      cfc_conj_of_conjTranspose_mul_self hW (InformationTheory.kaniadakisKernel_zero α) ρ,
      trace_conj_of_conjTranspose_mul_self hW]

/-- Closed-form evaluation of `Matrix.kaniadakisEntropy` on the maximally mixed state
`(|m|⁻¹ : 𝕜) • 1` for nonempty `m` and $\alpha \neq 0$. -/
theorem kaniadakisEntropy_inv_card_smul_one [Nonempty m] {α : ℝ} (hα : α ≠ 0) :
    ((Fintype.card m : 𝕜)⁻¹ • (1 : Matrix m m 𝕜)).kaniadakisEntropy α =
      (2 * α)⁻¹ * (Fintype.card m : ℝ) *
        InformationTheory.kaniadakisKernel α (Fintype.card m : ℝ)⁻¹ := by
  have hcard : 0 < Fintype.card m := Fintype.card_pos
  have hsmul : ((Fintype.card m : 𝕜)⁻¹ • (1 : Matrix m m 𝕜)) =
      algebraMap ℝ (Matrix m m 𝕜) (Fintype.card m : ℝ)⁻¹ := by
    rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.ofReal_inv, RCLike.ofReal_natCast]
  rw [kaniadakisEntropy_of_ne_zero hα, hsmul, cfc_algebraMap, Algebra.algebraMap_eq_smul_one,
    trace_smul, trace_one, RCLike.smul_re, RCLike.natCast_re,
    mul_comm (InformationTheory.kaniadakisKernel α (Fintype.card m : ℝ)⁻¹) (Fintype.card m : ℝ),
    mul_assoc]

/-- Nonnegativity of `Matrix.kaniadakisEntropy` for positive semidefinite matrices of trace at
most $1$ and parameter $\alpha \ge 0$. -/
theorem PosSemidef.kaniadakisEntropy_nonneg {α : ℝ} (hα : 0 ≤ α) {ρ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (htr : RCLike.re ρ.trace ≤ 1) :
    0 ≤ ρ.kaniadakisEntropy α := by
  by_cases hα0 : α = 0
  · subst hα0
    rw [kaniadakisEntropy_zero_param]
    exact hρ.vonNeumannEntropy_nonneg htr
  · have hsum : ∑ i, hρ.1.eigenvalues i ≤ 1 := by
      simpa [hρ.1.trace_eq_sum_eigenvalues] using htr
    rw [hρ.1.kaniadakisEntropy_eq_sum hα0]
    refine mul_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le hα)) ?_
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact InformationTheory.kaniadakisKernel_nonneg_of_le_one hα
      ((Finset.single_le_sum (fun j _ ↦ hρ.eigenvalues_nonneg j) (Finset.mem_univ i)).trans hsum)

private lemma tendsto_inv_two_mul_kaniadakisKernel_nhdsNE_zero {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun α : ℝ ↦ (2 * α)⁻¹ * InformationTheory.kaniadakisKernel α x)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (Real.negMulLog x)) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.negMulLog_zero]
  · have h1 : HasDerivAt (fun α : ℝ ↦ x ^ ((1 : ℝ) - α))
        (Real.log x * (-1) * x ^ ((1 : ℝ) - 0)) 0 :=
      ((hasDerivAt_id 0).const_sub (1 : ℝ)).const_rpow hx_pos
    have h2 : HasDerivAt (fun α : ℝ ↦ x ^ ((1 : ℝ) + α))
        (Real.log x * 1 * x ^ ((1 : ℝ) + 0)) 0 :=
      ((hasDerivAt_id 0).const_add (1 : ℝ)).const_rpow hx_pos
    have hslope := (h1.sub h2).tendsto_slope
    have hmul := (tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul hslope
    have hlim : (2 : ℝ)⁻¹ *
        (Real.log x * (-1) * x ^ ((1 : ℝ) - 0) - Real.log x * 1 * x ^ ((1 : ℝ) + 0)) =
        Real.negMulLog x := by
      simp only [sub_zero, add_zero, Real.rpow_one, Real.negMulLog]
      ring
    rw [hlim] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
    simp only [slope_def_field, Pi.sub_apply, sub_zero, add_zero, Real.rpow_one,
      InformationTheory.kaniadakisKernel_of_pos α hx_pos]
    ring

/-- **Two-sided punctured classical (von Neumann) limit as $\alpha \to 0$**: for any positive
semidefinite matrix `ρ : Matrix m m 𝕜`, `ρ.kaniadakisEntropy α` converges to `ρ.vonNeumannEntropy`
along `nhdsWithin 0 ({0}ᶜ)`. -/
theorem PosSemidef.tendsto_kaniadakisEntropy_nhdsNE_zero {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    Tendsto (fun α ↦ ρ.kaniadakisEntropy α)
      (nhdsWithin 0 ({0}ᶜ)) (nhds ρ.vonNeumannEntropy) := by
  rw [hρ.1.vonNeumannEntropy_eq_sum_negMulLog]
  have hsum : Tendsto
      (fun α : ℝ ↦ ∑ i, (2 * α)⁻¹ * InformationTheory.kaniadakisKernel α (hρ.1.eigenvalues i))
      (nhdsWithin 0 ({0}ᶜ)) (nhds (∑ i, Real.negMulLog (hρ.1.eigenvalues i))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_inv_two_mul_kaniadakisKernel_nhdsNE_zero (hρ.eigenvalues_nonneg i)
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
  rw [hρ.1.kaniadakisEntropy_eq_sum hα, Finset.mul_sum]

/-- **Two-sided continuity at $\alpha = 0$**: for any positive semidefinite matrix
`ρ : Matrix m m 𝕜`, `ρ.kaniadakisEntropy α` converges to `ρ.vonNeumannEntropy` as `α → 0` along
the full neighborhood filter `nhds 0`. -/
theorem PosSemidef.tendsto_kaniadakisEntropy_nhds_zero {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    Tendsto (fun α ↦ ρ.kaniadakisEntropy α) (nhds 0) (nhds ρ.vonNeumannEntropy) := by
  have hcwa : ContinuousWithinAt (fun α ↦ ρ.kaniadakisEntropy α) ({0}ᶜ) 0 := by
    simpa [ContinuousWithinAt, kaniadakisEntropy_zero_param] using
      hρ.tendsto_kaniadakisEntropy_nhdsNE_zero
  simpa [ContinuousAt, kaniadakisEntropy_zero_param] using
    continuousWithinAt_compl_self.mp hcwa

/-- **Right-hand classical (von Neumann) limit as $\alpha \to 0^+$**: for any positive semidefinite
matrix `ρ : Matrix m m 𝕜`, `ρ.kaniadakisEntropy α` converges to `ρ.vonNeumannEntropy` along
`nhdsWithin 0 (Set.Ioi 0)`. -/
theorem PosSemidef.tendsto_kaniadakisEntropy_nhdsGT_zero {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    Tendsto (fun α ↦ ρ.kaniadakisEntropy α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ.vonNeumannEntropy) :=
  hρ.tendsto_kaniadakisEntropy_nhdsNE_zero.mono_left
    (nhdsWithin_mono 0 (s := Set.Ioi 0) (t := ({0} : Set ℝ)ᶜ) fun _ hα ↦ ne_of_gt hα)

end QuantumEntropy

section SubmatrixEquiv

private lemma submatrix_equiv_eq_conj_kaniadakis {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] (e : n ≃ m) (ρ : Matrix m m 𝕜) :
    ρ.submatrix e e =
      let W : Matrix n m 𝕜 := (1 : Matrix m m 𝕜).submatrix e id; W * ρ * Wᴴ := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply]

private lemma conjTranspose_mul_self_submatrix_equiv_kaniadakis {𝕜 m n : Type*} [RCLike 𝕜]
    [DecidableEq m] [Fintype n] (e : n ≃ m) :
    let W : Matrix n m 𝕜 := (1 : Matrix m m 𝕜).submatrix e id; Wᴴ * W = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
  rw [Fintype.sum_eq_single (e.symm i)]
  · simp
  · intro k hk
    have hki : e k ≠ i := fun h ↦ hk (e.injective (by simpa using h))
    simp [hki]

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` preserves
`Matrix.kaniadakisEntropy`. -/
@[simp, grind =]
theorem kaniadakisEntropy_submatrix_equiv {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : n ≃ m) (α : ℝ) (ρ : Matrix m m 𝕜) :
    (ρ.submatrix e e).kaniadakisEntropy α = ρ.kaniadakisEntropy α := by
  rw [submatrix_equiv_eq_conj_kaniadakis e ρ]
  exact kaniadakisEntropy_conj_of_conjTranspose_mul_self
    (conjTranspose_mul_self_submatrix_equiv_kaniadakis e) α ρ

end SubmatrixEquiv

section Bipartite

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Conditional quantum Kaniadakis $\alpha$-entropy
$S_\alpha^{\mathcal{K}}(A \mid B)_\rho \coloneqq S_\alpha^{\mathcal{K}}(\rho_{AB}) -
S_\alpha^{\mathcal{K}}(\rho_B)$, where $\rho_B = \mathrm{Tr}_1(\rho_{AB})$. -/
def condKaniadakisEntropy (α : ℝ) (ρ : Matrix (m × n) (m × n) 𝕜) : ℝ :=
  ρ.kaniadakisEntropy α - (Matrix.partialTraceLeft ρ).kaniadakisEntropy α

/-- Definitional unfolding of `Matrix.condKaniadakisEntropy`. -/
theorem condKaniadakisEntropy_def (α : ℝ) (ρ : Matrix (m × n) (m × n) 𝕜) :
    Matrix.condKaniadakisEntropy α ρ =
      ρ.kaniadakisEntropy α - (Matrix.partialTraceLeft ρ).kaniadakisEntropy α := by rfl

/-- At parameter $\alpha = 0$, `Matrix.condKaniadakisEntropy 0 ρ` reduces to the conditional von
Neumann entropy `ρ.vonNeumannEntropy - (Matrix.partialTraceLeft ρ).vonNeumannEntropy`. -/
@[simp, grind =]
theorem condKaniadakisEntropy_zero_param (ρ : Matrix (m × n) (m × n) 𝕜) :
    Matrix.condKaniadakisEntropy 0 ρ =
      ρ.vonNeumannEntropy - (Matrix.partialTraceLeft ρ).vonNeumannEntropy := by
  simp [condKaniadakisEntropy_def]

/-- Parameter-reflection symmetry for conditional quantum Kaniadakis entropy:
`Matrix.condKaniadakisEntropy (-α) ρ = Matrix.condKaniadakisEntropy α ρ`. -/
@[simp]
theorem condKaniadakisEntropy_neg_param (α : ℝ) (ρ : Matrix (m × n) (m × n) 𝕜) :
    Matrix.condKaniadakisEntropy (-α) ρ = Matrix.condKaniadakisEntropy α ρ := by
  simp [condKaniadakisEntropy_def]

/-- Quantum Kaniadakis $\alpha$-mutual information
$I_\alpha^{\mathcal{K}}(A : B)_\rho \coloneqq S_\alpha^{\mathcal{K}}(\rho_A) +
S_\alpha^{\mathcal{K}}(\rho_B) - S_\alpha^{\mathcal{K}}(\rho_{AB})$, where
$\rho_A = \mathrm{Tr}_2(\rho_{AB})$ and $\rho_B = \mathrm{Tr}_1(\rho_{AB})$. -/
def kaniadakisMutualInfo (α : ℝ) (ρ : Matrix (m × n) (m × n) 𝕜) : ℝ :=
  (Matrix.partialTraceRight ρ).kaniadakisEntropy α +
    (Matrix.partialTraceLeft ρ).kaniadakisEntropy α - ρ.kaniadakisEntropy α

/-- Definitional unfolding of `Matrix.kaniadakisMutualInfo`. -/
theorem kaniadakisMutualInfo_def (α : ℝ) (ρ : Matrix (m × n) (m × n) 𝕜) :
    Matrix.kaniadakisMutualInfo α ρ =
      (Matrix.partialTraceRight ρ).kaniadakisEntropy α +
        (Matrix.partialTraceLeft ρ).kaniadakisEntropy α - ρ.kaniadakisEntropy α := by rfl

/-- Parameter-reflection symmetry for quantum Kaniadakis mutual information:
`Matrix.kaniadakisMutualInfo (-α) ρ = Matrix.kaniadakisMutualInfo α ρ`. -/
@[simp]
theorem kaniadakisMutualInfo_neg_param (α : ℝ) (ρ : Matrix (m × n) (m × n) 𝕜) :
    Matrix.kaniadakisMutualInfo (-α) ρ = Matrix.kaniadakisMutualInfo α ρ := by
  simp [kaniadakisMutualInfo_def]

/-- Relation between quantum Kaniadakis mutual information and conditional Kaniadakis entropy:
$I_\alpha^{\mathcal{K}}(A : B)_\rho = S_\alpha^{\mathcal{K}}(\rho_A) -
S_\alpha^{\mathcal{K}}(A \mid B)_\rho$. -/
theorem kaniadakisMutualInfo_eq_sub_condKaniadakisEntropy (α : ℝ)
    (ρ : Matrix (m × n) (m × n) 𝕜) :
    Matrix.kaniadakisMutualInfo α ρ =
      (Matrix.partialTraceRight ρ).kaniadakisEntropy α - Matrix.condKaniadakisEntropy α ρ := by
  rw [kaniadakisMutualInfo_def, condKaniadakisEntropy_def]
  ring

end Bipartite

section Witnesses

/-- **Positive conditional Kaniadakis entropy witness on `Fin 2 × Fin 2`**: for every
$\alpha \in (0, 1)$, the maximally mixed two-qubit state $\frac{1}{4} I_4$ is a density matrix
with strictly positive conditional Kaniadakis $\alpha$-entropy. -/
theorem exists_condKaniadakisEntropy_pos_fin_two {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ 0 < Matrix.condKaniadakisEntropy α ρ := by
  let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (4 : ℂ)⁻¹ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  have hρ_eq : ρ = ((Fintype.card (Fin 2 × Fin 2) : ℝ)⁻¹ •
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := by
    rw [Fintype.card_prod, Fintype.card_fin, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    norm_num [ρ]
  have hρ_dm : ρ.IsDensityMatrix := hρ_eq ▸ isDensityMatrix_inv_card_smul_one
  have hL : Matrix.partialTraceLeft ρ = (2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ] <;> norm_num
  have hSρ : ρ.kaniadakisEntropy α =
      (2 * α)⁻¹ * 4 * InformationTheory.kaniadakisKernel α (4⁻¹) := by
    simpa [ρ] using (kaniadakisEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2 × Fin 2) hα.1.ne')
  have hSL : (Matrix.partialTraceLeft ρ).kaniadakisEntropy α =
      (2 * α)⁻¹ * 2 * InformationTheory.kaniadakisKernel α (2⁻¹) := by
    simpa [hL] using (kaniadakisEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2) hα.1.ne')
  let t : ℝ := (2 : ℝ) ^ α
  have ht : 1 < t := Real.one_lt_rpow one_lt_two hα.1
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have ht_inv : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have h2m : (2⁻¹ : ℝ) ^ (1 - α) = 2⁻¹ * t := by
    rw [show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      show (-1 : ℝ) * (1 - α) = -1 + α by ring, Real.rpow_add zero_lt_two,
      show (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ by norm_num]
  have h2p : (2⁻¹ : ℝ) ^ (1 + α) = 2⁻¹ * t⁻¹ := by
    rw [show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      show (-1 : ℝ) * (1 + α) = -1 + -α by ring, Real.rpow_add zero_lt_two,
      show (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ by norm_num, Real.rpow_neg zero_le_two]
  have h4m : (4⁻¹ : ℝ) ^ (1 - α) = 4⁻¹ * t ^ 2 := by
    rw [show (4⁻¹ : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      show (-2 : ℝ) * (1 - α) = -2 + α * 2 by ring, Real.rpow_add zero_lt_two,
      show (2 : ℝ) ^ (-2 : ℝ) = 4⁻¹ by norm_num, Real.rpow_mul zero_le_two,
      Real.rpow_two]
  have h4p : (4⁻¹ : ℝ) ^ (1 + α) = 4⁻¹ * (t⁻¹) ^ 2 := by
    rw [show (4⁻¹ : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      show (-2 : ℝ) * (1 + α) = -2 + (-α) * 2 by ring, Real.rpow_add zero_lt_two,
      show (2 : ℝ) ^ (-2 : ℝ) = 4⁻¹ by norm_num, Real.rpow_mul zero_le_two,
      Real.rpow_neg zero_le_two, Real.rpow_two]
  have hdiff : Matrix.condKaniadakisEntropy α ρ =
      (2 * α)⁻¹ * ((t - t⁻¹) * (t + t⁻¹ - 1)) := by
    rw [condKaniadakisEntropy_def, hSρ, hSL,
      InformationTheory.kaniadakisKernel_of_pos α (by norm_num),
      InformationTheory.kaniadakisKernel_of_pos α (by norm_num), h4m, h4p, h2m, h2p]
    ring
  refine ⟨ρ, hρ_dm, ?_⟩
  rw [hdiff]
  exact mul_pos (inv_pos.mpr (mul_pos two_pos hα.1))
    (mul_pos (sub_pos.mpr (ht_inv.trans ht)) (by linarith [inv_pos.mpr ht_pos]))

/-- **Negative conditional Kaniadakis entropy witness on `Fin 2 × Fin 2`**: for every
$\alpha \in (0, 1)$, the maximally entangled Bell projector
$\frac{1}{2} \sum_{i, j \in \{0, 1\}} |i i\rangle\langle j j|$ is a density matrix with strictly
negative conditional Kaniadakis $\alpha$-entropy. -/
theorem exists_condKaniadakisEntropy_neg_fin_two {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ Matrix.condKaniadakisEntropy α ρ < 0 := by
  let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i.1 = i.2 ∧ j.1 = j.2 then (2 : ℂ)⁻¹ else 0
  have hρ_herm : ρ.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ]
  have hρ_psd : ρ.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨hρ_herm, fun x ↦ ?_⟩
    let s : ℂ := x (0, 0) + x (1, 1)
    have hquad : star x ⬝ᵥ (ρ *ᵥ x) = (2 : ℂ)⁻¹ * (star s * s) := by
      simp [dotProduct, mulVec, Fintype.sum_prod_type, ρ, s]
      ring
    rw [hquad]
    have hhalf : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
      rw [← RCLike.ofReal_ofNat (K := ℂ) 2, ← RCLike.ofReal_inv, RCLike.ofReal_nonneg]
      norm_num
    exact mul_nonneg hhalf (star_mul_self_nonneg s)
  have hρ_tr : ρ.trace = 1 := by
    simp [Matrix.trace, Fintype.sum_prod_type, ρ]
  have hρ_sq : ρ * ρ = ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ, Matrix.mul_apply, Fintype.sum_prod_type]
  have hSρ : ρ.kaniadakisEntropy α = 0 := by
    rw [hρ_herm.kaniadakisEntropy_eq_sum hα.1.ne', mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let v : EuclideanSpace ℂ (Fin 2 × Fin 2) := hρ_herm.eigenvectorBasis i
    have hv0 : v ≠ 0 := hρ_herm.eigenvectorBasis.orthonormal.ne_zero i
    have hv1 : ρ.toEuclideanLin v = (hρ_herm.eigenvalues i : ℂ) • v :=
      hρ_herm.toEuclideanLin_eigenvectorBasis i
    have hv2 : ρ.toEuclideanLin (ρ.toEuclideanLin v) =
        ((hρ_herm.eigenvalues i : ℂ) ^ 2) • v := by
      rw [hv1, map_smul, hv1, smul_smul, sq]
    have hv_sq : ρ.toEuclideanLin (ρ.toEuclideanLin v) = (hρ_herm.eigenvalues i : ℂ) • v := by
      have hmul : (ρ * ρ).toEuclideanLin v = ρ.toEuclideanLin (ρ.toEuclideanLin v) := by
        simp [toLpLin_apply, Matrix.mulVec_mulVec]
      rw [← hmul, hρ_sq, hv1]
    have hdiff_eig :
        ((hρ_herm.eigenvalues i : ℂ) ^ 2 - (hρ_herm.eigenvalues i : ℂ)) • v = 0 := by
      rw [sub_smul, ← hv2, ← hv_sq, sub_self]
    have hscalar_c : (hρ_herm.eigenvalues i : ℂ) ^ 2 - (hρ_herm.eigenvalues i : ℂ) = 0 :=
      (smul_eq_zero.mp hdiff_eig).resolve_right hv0
    have hscalar : hρ_herm.eigenvalues i ^ 2 - hρ_herm.eigenvalues i = 0 := by
      exact_mod_cast hscalar_c
    have heig01 : hρ_herm.eigenvalues i = 0 ∨ hρ_herm.eigenvalues i = 1 := by
      have hfac : hρ_herm.eigenvalues i * (hρ_herm.eigenvalues i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases heig01 with h0 | h1
    · simp [h0]
    · simp [h1]
  have hL : Matrix.partialTraceLeft ρ = (2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ]
  have hSL : (Matrix.partialTraceLeft ρ).kaniadakisEntropy α =
      (2 * α)⁻¹ * 2 * InformationTheory.kaniadakisKernel α (2⁻¹) := by
    simpa [hL] using (kaniadakisEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2) hα.1.ne')
  have hSL_pos : 0 < (Matrix.partialTraceLeft ρ).kaniadakisEntropy α := by
    rw [hSL]
    exact mul_pos (mul_pos (inv_pos.mpr (mul_pos two_pos hα.1)) two_pos)
      (InformationTheory.kaniadakisKernel_pos_of_Ioo hα.1 (by norm_num) (by norm_num))
  refine ⟨ρ, isDensityMatrix_iff.mpr ⟨hρ_psd, hρ_tr⟩, ?_⟩
  rw [condKaniadakisEntropy_def, hSρ, zero_sub]
  exact neg_lt_zero.mpr hSL_pos

/-- **Sharpness of `PosSemidef` in the classical limit**: for an indefinite Hermitian matrix with
negative eigenvalue `-2`, `kaniadakisKernel` vanishes on `(-∞, 0]` whereas Mathlib's totalized
`Real.log` satisfies `Real.log (-2) = Real.log 2 ≠ 0`, so the right limit at `0` (and hence the
two-sided limit) is `0` rather than `vonNeumannEntropy`. -/
theorem exists_isHermitian_not_tendsto_kaniadakisEntropy_nhdsGT_zero :
    ∃ ρ : Matrix (Fin 1) (Fin 1) ℝ, ρ.IsHermitian ∧
      ¬Tendsto (fun α ↦ ρ.kaniadakisEntropy α)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ.vonNeumannEntropy) := by
  let ρ : Matrix (Fin 1) (Fin 1) ℝ := (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hρ_eq : ρ = algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (-2) := by
    rw [Algebra.algebraMap_eq_smul_one]
  have hρ : ρ.IsHermitian := isHermitian_one.smul (IsSelfAdjoint.all (-2 : ℝ))
  have hzero : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), ρ.kaniadakisEntropy α = 0 := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [kaniadakisEntropy_of_ne_zero hα.ne', hρ_eq, cfc_algebraMap,
      InformationTheory.kaniadakisKernel_of_nonpos α (by norm_num), map_zero, trace_zero,
      map_zero, mul_zero]
  refine ⟨ρ, hρ, fun htend ↦ ?_⟩
  have hlim0 : Tendsto (fun α ↦ ρ.kaniadakisEntropy α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm hzero)
  have heq : ρ.vonNeumannEntropy = 0 := tendsto_nhds_unique htend hlim0
  have hvN : ρ.vonNeumannEntropy = 2 * Real.log 2 := by
    rw [vonNeumannEntropy_def, hρ_eq, cfc_algebraMap, Algebra.algebraMap_eq_smul_one,
      trace_smul, trace_one, smul_eq_mul, Fintype.card_fin, Nat.cast_one, mul_one,
      RCLike.re_to_real]
    simp [Real.negMulLog]
  have hpos : 0 < (2 : ℝ) * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  linarith

end Witnesses

section MaximallyMixedMarginal

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma vonNeumannEntropy_inv_card_coe_smul_one [Nonempty n] :
    ((Fintype.card n : 𝕜)⁻¹ • (1 : Matrix n n 𝕜)).vonNeumannEntropy =
      Real.log (Fintype.card n) := by
  have hsmul : ((Fintype.card n : 𝕜)⁻¹ • (1 : Matrix n n 𝕜)) =
      (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.ofReal_inv, RCLike.ofReal_natCast]
  rw [hsmul, vonNeumannEntropy_inv_card_smul_one]

/-- **Spectral positivity criterion under a maximally mixed conditioning marginal**: if a
bipartite density matrix `ρ : Matrix (m × n) (m × n) 𝕜` satisfies
$\mathrm{Tr}_1(\rho) = |n|^{-1} I_n$ and every eigenvalue of `ρ` is at most $|n|^{-1}$, then
$S_\alpha^{\mathcal{K}}(A \mid B)_\rho \ge 0$ for every $\alpha \ge 0$. -/
theorem IsDensityMatrix.condKaniadakisEntropy_nonneg_of_eigenvalues_le
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsDensityMatrix)
    (hB : Matrix.partialTraceLeft ρ = (Fintype.card n : 𝕜)⁻¹ • 1) {α : ℝ} (hα : 0 ≤ α)
    (heig : ∀ i, hρ.isHermitian.eigenvalues i ≤ (Fintype.card n : ℝ)⁻¹) :
    0 ≤ Matrix.condKaniadakisEntropy α ρ := by
  have hmn : Nonempty (m × n) := hρ.nonempty
  have hn : Nonempty n := ⟨hmn.some.2⟩
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < (Fintype.card n : ℝ)⁻¹ := inv_pos.mpr hcard_pos
  have hsum_eig : ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
    simpa [hρ.isHermitian.trace_eq_sum_eigenvalues] using hρ.re_trace
  rcases hα.eq_or_lt with rfl | hα_pos
  · rw [condKaniadakisEntropy_zero_param, hB, vonNeumannEntropy_inv_card_coe_smul_one,
      sub_nonneg, hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]
    have hterm : ∀ i,
        hρ.isHermitian.eigenvalues i * Real.log (Fintype.card n) ≤
          Real.negMulLog (hρ.isHermitian.eigenvalues i) := fun i ↦ by
      rcases (hρ.posSemidef.eigenvalues_nonneg i).eq_or_lt with hi0 | hi_pos
      · simp [← hi0]
      · have hlog : Real.log (hρ.isHermitian.eigenvalues i) ≤ -Real.log (Fintype.card n) := by
          simpa [Real.log_inv] using Real.log_le_log hi_pos (heig i)
        rw [Real.negMulLog]
        nlinarith
    calc
      Real.log (Fintype.card n)
        = (∑ i, hρ.isHermitian.eigenvalues i) * Real.log (Fintype.card n) := by
            rw [hsum_eig, one_mul]
      _ = ∑ i, hρ.isHermitian.eigenvalues i * Real.log (Fintype.card n) := Finset.sum_mul ..
      _ ≤ ∑ i, Real.negMulLog (hρ.isHermitian.eigenvalues i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
  · rw [condKaniadakisEntropy_def, hB, kaniadakisEntropy_inv_card_smul_one hα_pos.ne',
      hρ.isHermitian.kaniadakisEntropy_eq_sum hα_pos.ne', mul_assoc, ← mul_sub]
    refine mul_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le hα_pos.le)) (sub_nonneg.mpr ?_)
    let c : ℝ := (Fintype.card n : ℝ)⁻¹
    calc
      (Fintype.card n : ℝ) * InformationTheory.kaniadakisKernel α c
        = (InformationTheory.kaniadakisKernel α c / c) * ∑ i, hρ.isHermitian.eigenvalues i := by
            rw [hsum_eig, mul_one, div_inv_eq_mul, mul_comm]
      _ = ∑ i, (InformationTheory.kaniadakisKernel α c / c) * hρ.isHermitian.eigenvalues i :=
          Finset.mul_sum ..
      _ ≤ ∑ i, InformationTheory.kaniadakisKernel α (hρ.isHermitian.eigenvalues i) :=
          Finset.sum_le_sum fun i _ ↦
            InformationTheory.kaniadakisKernel_ge_mul_of_mem_Icc hα_pos.le hc_pos
              ⟨hρ.posSemidef.eigenvalues_nonneg i, heig i⟩

/-- **Eigenvalue threshold necessary for negative conditional Kaniadakis entropy**: if a bipartite
density matrix `ρ` with $\mathrm{Tr}_1(\rho) = |n|^{-1} I_n$ satisfies
$S_\alpha^{\mathcal{K}}(A \mid B)_\rho < 0$ for some $\alpha \ge 0$, then `ρ` has at least one
eigenvalue strictly exceeding $|n|^{-1}$. -/
theorem IsDensityMatrix.exists_eigenvalue_gt_inv_card_of_condKaniadakisEntropy_neg
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsDensityMatrix)
    (hB : Matrix.partialTraceLeft ρ = (Fintype.card n : 𝕜)⁻¹ • 1) {α : ℝ} (hα : 0 ≤ α)
    (hneg : Matrix.condKaniadakisEntropy α ρ < 0) :
    ∃ i, (Fintype.card n : ℝ)⁻¹ < hρ.isHermitian.eigenvalues i := by
  by_contra! hle
  linarith [hρ.condKaniadakisEntropy_nonneg_of_eigenvalues_le hB hα hle]

private lemma convexOn_sinh_Ici : ConvexOn ℝ (Set.Ici (0 : ℝ)) Real.sinh := by
  refine (StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
    Real.continuous_sinh.continuousOn ?_).convexOn
  rw [interior_Ici]
  have hcosh_mono : StrictMonoOn Real.cosh (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) Real.continuous_cosh.continuousOn ?_
    rw [interior_Ioi]
    intro x hx
    rw [(Real.hasDerivAt_cosh x).deriv]
    exact Real.sinh_pos_iff.mpr hx
  refine hcosh_mono.congr ?_
  intro x _
  exact ((Real.hasDerivAt_sinh x).deriv).symm

private lemma inv_mul_sinh_sub_le_condKaniadakisEntropy {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) (hB : Matrix.partialTraceLeft ρ = (Fintype.card n : 𝕜)⁻¹ • 1)
    {α : ℝ} (hα : 0 < α) :
    α⁻¹ * (Real.sinh (α * ρ.vonNeumannEntropy) -
        Real.sinh (α * (Matrix.partialTraceLeft ρ).vonNeumannEntropy)) ≤
      Matrix.condKaniadakisEntropy α ρ := by
  classical
  have hmn : Nonempty (m × n) := hρ.nonempty
  have hn : Nonempty n := ⟨hmn.some.2⟩
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < (Fintype.card n : ℝ)⁻¹ := inv_pos.mpr hcard_pos
  let eig : m × n → ℝ := hρ.isHermitian.eigenvalues
  have heig_nonneg : ∀ i, 0 ≤ eig i := fun i ↦ hρ.posSemidef.eigenvalues_nonneg i
  have hsum_eig : ∑ i, eig i = 1 := by
    simpa [eig, hρ.isHermitian.trace_eq_sum_eigenvalues] using hρ.re_trace
  have heig_le_one : ∀ i, eig i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ heig_nonneg j) (Finset.mem_univ i)).trans_eq hsum_eig
  let s : Finset (m × n) := Finset.univ.filter (fun i ↦ 0 < eig i)
  have hzero_of_notMem : ∀ i, i ∉ s → eig i = 0 := fun i hi ↦ by
    have hnot : ¬0 < eig i := by simpa [s] using hi
    exact le_antisymm (not_lt.mp hnot) (heig_nonneg i)
  have hsum_s : ∑ i ∈ s, eig i = 1 := by
    rw [← hsum_eig]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ hzero_of_notMem i hi
  let z : m × n → ℝ := fun i ↦ -α * Real.log (eig i)
  have hz_mem : ∀ i ∈ s, z i ∈ Set.Ici (0 : ℝ) := fun i hi ↦ by
    have hi_pos : 0 < eig i := (Finset.mem_filter.mp hi).2
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hα.le)
      (Real.log_nonpos hi_pos.le (heig_le_one i))
  have hwsum : ∑ i ∈ s, eig i * z i = α * ρ.vonNeumannEntropy := by
    have hvN_s : ∑ i ∈ s, Real.negMulLog (eig i) = ρ.vonNeumannEntropy := by
      rw [hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by
        simp [eig, hzero_of_notMem i hi]
    rw [← hvN_s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [z, Real.negMulLog]
    ring
  have hjensen : Real.sinh (α * ρ.vonNeumannEntropy) ≤ ∑ i ∈ s, eig i * Real.sinh (z i) := by
    have hj := convexOn_sinh_Ici.map_sum_le (fun i _ ↦ heig_nonneg i) hsum_s hz_mem
    simp only [smul_eq_mul] at hj
    rwa [hwsum] at hj
  have hSρ : ρ.kaniadakisEntropy α = α⁻¹ * ∑ i ∈ s, eig i * Real.sinh (z i) := by
    have hsum_ker : ∑ i, InformationTheory.kaniadakisKernel α (eig i) =
        2 * ∑ i ∈ s, eig i * Real.sinh (z i) := by
      have hsub : ∑ i ∈ s, InformationTheory.kaniadakisKernel α (eig i) =
          ∑ i, InformationTheory.kaniadakisKernel α (eig i) :=
        Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by
          simp [hzero_of_notMem i hi]
      rw [← hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_pos : 0 < eig i := (Finset.mem_filter.mp hi).2
      rw [InformationTheory.kaniadakisKernel_eq_two_mul_sinh α hi_pos, mul_assoc]
    rw [hρ.isHermitian.kaniadakisEntropy_eq_sum hα.ne', hsum_ker]
    field_simp [hα.ne']
  have hSB : (Matrix.partialTraceLeft ρ).kaniadakisEntropy α =
      α⁻¹ * Real.sinh (α * (Matrix.partialTraceLeft ρ).vonNeumannEntropy) := by
    rw [hB, kaniadakisEntropy_inv_card_smul_one hα.ne',
      vonNeumannEntropy_inv_card_coe_smul_one,
      InformationTheory.kaniadakisKernel_eq_two_mul_sinh α hc_pos, Real.log_inv,
      show -α * -Real.log (Fintype.card n) = α * Real.log (Fintype.card n) by ring]
    field_simp [hα.ne', hcard_pos.ne']
  rw [condKaniadakisEntropy_def, hSρ, hSB, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hjensen _) (inv_nonneg.mpr hα.le)

/-- **Nonnegativity comparison with conditional von Neumann entropy**: if a bipartite density
matrix `ρ` satisfies $\mathrm{Tr}_1(\rho) = |n|^{-1} I_n$ and $S_0^{\mathcal{K}}(A \mid B)_\rho
\ge 0$, then $S_\alpha^{\mathcal{K}}(A \mid B)_\rho \ge 0$ for every $\alpha \ge 0$. -/
theorem IsDensityMatrix.condKaniadakisEntropy_nonneg_of_zero_nonneg
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsDensityMatrix)
    (hB : Matrix.partialTraceLeft ρ = (Fintype.card n : 𝕜)⁻¹ • 1) {α : ℝ} (hα : 0 ≤ α)
    (h0 : 0 ≤ Matrix.condKaniadakisEntropy 0 ρ) :
    0 ≤ Matrix.condKaniadakisEntropy α ρ := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · exact h0
  · have hvN : (Matrix.partialTraceLeft ρ).vonNeumannEntropy ≤ ρ.vonNeumannEntropy :=
      sub_nonneg.mp (by simpa [condKaniadakisEntropy_zero_param] using h0)
    have hsinh : 0 ≤ Real.sinh (α * ρ.vonNeumannEntropy) -
        Real.sinh (α * (Matrix.partialTraceLeft ρ).vonNeumannEntropy) :=
      sub_nonneg.mpr (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hvN hα_pos.le))
    exact (mul_nonneg (inv_nonneg.mpr hα_pos.le) hsinh).trans
      (inv_mul_sinh_sub_le_condKaniadakisEntropy hρ hB hα_pos)

/-- **Strict positivity comparison with conditional von Neumann entropy**: if a bipartite density
matrix `ρ` satisfies $\mathrm{Tr}_1(\rho) = |n|^{-1} I_n$ and $S_0^{\mathcal{K}}(A \mid B)_\rho
> 0$, then $S_\alpha^{\mathcal{K}}(A \mid B)_\rho > 0$ for every $\alpha \ge 0$. -/
theorem IsDensityMatrix.condKaniadakisEntropy_pos_of_zero_pos
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsDensityMatrix)
    (hB : Matrix.partialTraceLeft ρ = (Fintype.card n : 𝕜)⁻¹ • 1) {α : ℝ} (hα : 0 ≤ α)
    (h0 : 0 < Matrix.condKaniadakisEntropy 0 ρ) :
    0 < Matrix.condKaniadakisEntropy α ρ := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · exact h0
  · have hvN : (Matrix.partialTraceLeft ρ).vonNeumannEntropy < ρ.vonNeumannEntropy :=
      sub_pos.mp (by simpa [condKaniadakisEntropy_zero_param] using h0)
    have hsinh : 0 < Real.sinh (α * ρ.vonNeumannEntropy) -
        Real.sinh (α * (Matrix.partialTraceLeft ρ).vonNeumannEntropy) :=
      sub_pos.mpr (Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hvN hα_pos))
    exact (mul_pos (inv_pos.mpr hα_pos) hsinh).trans_le
      (inv_mul_sinh_sub_le_condKaniadakisEntropy hρ hB hα_pos)

/-- **Negativity comparison with conditional von Neumann entropy**: if a bipartite density matrix
`ρ` with $\mathrm{Tr}_1(\rho) = |n|^{-1} I_n$ satisfies
$S_\alpha^{\mathcal{K}}(A \mid B)_\rho < 0$ for some $\alpha \ge 0$, then its conditional von
Neumann entropy is also strictly negative: $S_0^{\mathcal{K}}(A \mid B)_\rho < 0$. -/
theorem IsDensityMatrix.condKaniadakisEntropy_zero_neg_of_neg
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsDensityMatrix)
    (hB : Matrix.partialTraceLeft ρ = (Fintype.card n : 𝕜)⁻¹ • 1) {α : ℝ} (hα : 0 ≤ α)
    (hneg : Matrix.condKaniadakisEntropy α ρ < 0) :
    Matrix.condKaniadakisEntropy 0 ρ < 0 := by
  by_contra! h0
  linarith [hρ.condKaniadakisEntropy_nonneg_of_zero_nonneg hB hα h0]

end MaximallyMixedMarginal

end Matrix
