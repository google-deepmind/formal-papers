module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Entropic Singularity of Von Neumann Entropy Under Full-Rank Perturbations

When a rank-deficient density matrix `ρ` (`ρ.IsDensityMatrix` and `¬ ρ.PosDef`) is perturbed
along the line segment `ρ_t = (1 - t) • ρ + t • σ` toward a positive definite density matrix `σ`,
the von Neumann entropy exhibits a quantitative `t log (1 / t)` singularity governed by the
kernel-projection overlap `b = RCLike.re (kernelProjector hρ.posSemidef * σ).trace > 0`:
for all `t ∈ (0, 1 / 2]`,
`S(ρ) + b t log (1 / t) - C₁ t ≤ S((1 - t) • ρ + t • σ) ≤ S(ρ) + b t log (1 / t) + C₂ t`.

## Main declarations

- `Matrix.KernelIdx`, `Matrix.kernelIsometry`, `Matrix.kernelIsometry_def`,
  `Matrix.kernelIsometry_apply`, `Matrix.conjTranspose_mul_kernelIsometry`,
  `Matrix.kernelProjector`, `Matrix.kernelProjector_def`,
  `Matrix.kernelProjector_eq_kernelIsometry_mul_conjTranspose`,
  `Matrix.posSemidef_kernelProjector`, `Matrix.isHermitian_kernelProjector`,
  `Matrix.kernelProjector_mul_eq_zero`, `Matrix.re_trace_kernelProjector_mul_pos`:
  eigenbasis isometry and orthogonal projector onto the kernel subspace of a positive
  semidefinite matrix, together with positivity of its Hilbert–Schmidt inner product with any
  positive definite matrix when `ρ` is rank-deficient.
- `Matrix.vonNeumannEntropy_fromBlocks_zero`:
  additivity of von Neumann entropy for block-diagonal Hermitian matrices `fromBlocks A 0 0 B`.
- `Matrix.IsDensityMatrix.vonNeumannEntropy_convex_le_of_posDef`,
  `Matrix.IsDensityMatrix.vonNeumannEntropy_convex_ge_of_concave`:
  linear upper and lower bounds on von Neumann entropy along mixtures `(1 - t) • σ + t • τ`.
- `Matrix.IsDensityMatrix.entropic_singularity_lower_bound`,
  `Matrix.IsDensityMatrix.entropic_singularity_upper_bound`:
  two-sided `t log (1 / t)` entropic singularity bounds for full-rank perturbations of
  rank-deficient density matrices under standard Lean axioms.

## References

* Rabsan Galib Ahmed, Graeme Smith, *No cardinality bound for squashed entanglement*,
  arXiv:2609.14031 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Kernel subspace isometry and orthogonal projector -/

section KernelProjector

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Index type of zero eigenvalues of a positive semidefinite matrix `ρ`. -/
abbrev KernelIdx {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) : Type _ :=
  { k : m // ¬ 0 < hρ.isHermitian.eigenvalues k }

/-- Isometric embedding from the kernel eigenbasis `Matrix.KernelIdx hρ` into `m`. -/
def kernelIsometry {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) : Matrix m (KernelIdx hρ) 𝕜 :=
  of fun a k ↦ (hρ.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) a k.val

/-- Definitional expansion of `Matrix.kernelIsometry`. -/
theorem kernelIsometry_def {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    kernelIsometry hρ =
      of fun a k ↦ (hρ.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) a k.val := by rfl

@[simp, grind =]
theorem kernelIsometry_apply {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) (a : m)
    (k : KernelIdx hρ) :
    kernelIsometry hρ a k = (hρ.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) a k.val := by rfl

/-- The kernel eigenbasis embedding `Matrix.kernelIsometry hρ` is an isometry:
`(kernelIsometry hρ)ᴴ * kernelIsometry hρ = 1`. -/
@[simp]
theorem conjTranspose_mul_kernelIsometry {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    (kernelIsometry hρ)ᴴ * kernelIsometry hρ = 1 := by
  ext k₁ k₂
  simpa [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using
    congr_fun₂ (Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary) k₁.val k₂.val

private lemma conjTranspose_supportIsometry_mul_kernelIsometry {ρ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) :
    (supportIsometry hρ)ᴴ * kernelIsometry hρ = 0 := by
  ext k₁ k₂
  have hne : k₁.val ≠ k₂.val := fun h ↦ k₂.property (h ▸ k₁.property)
  simpa [Matrix.mul_apply, Matrix.one_apply, hne] using
    congr_fun₂ (Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary) k₁.val k₂.val

private lemma supportIsometry_proj_add_kernelIsometry_proj {ρ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) :
    supportIsometry hρ * (supportIsometry hρ)ᴴ +
      kernelIsometry hρ * (kernelIsometry hρ)ᴴ = 1 := by
  ext a b
  have hunit := congr_fun₂ (Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary) a b
  have hsub := Fintype.sum_subtype_add_sum_subtype
    (fun k : m ↦ 0 < hρ.isHermitian.eigenvalues k)
    (fun k ↦ (hρ.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) a k *
      star ((hρ.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) b k))
  simpa [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, supportIsometry_apply,
    kernelIsometry_apply] using hsub.trans hunit

/-- Orthogonal projector onto the kernel subspace of a positive semidefinite matrix `ρ`,
defined as `1 - supportIsometry hρ * (supportIsometry hρ)ᴴ`. -/
def kernelProjector {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) : Matrix m m 𝕜 :=
  1 - supportIsometry hρ * (supportIsometry hρ)ᴴ

/-- Definitional expansion of `Matrix.kernelProjector`. -/
theorem kernelProjector_def {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    kernelProjector hρ = 1 - supportIsometry hρ * (supportIsometry hρ)ᴴ := by rfl

/-- The kernel projector factors through `Matrix.kernelIsometry hρ` as
`kernelIsometry hρ * (kernelIsometry hρ)ᴴ`. -/
theorem kernelProjector_eq_kernelIsometry_mul_conjTranspose {ρ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) :
    kernelProjector hρ = kernelIsometry hρ * (kernelIsometry hρ)ᴴ := by
  rw [kernelProjector_def, ← supportIsometry_proj_add_kernelIsometry_proj hρ, add_sub_cancel_left]

/-- The kernel projector `Matrix.kernelProjector hρ` is positive semidefinite. -/
theorem posSemidef_kernelProjector {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    (kernelProjector hρ).PosSemidef :=
  posSemidef_one_sub_supportIsometry_mul_conjTranspose hρ

/-- The kernel projector `Matrix.kernelProjector hρ` is Hermitian. -/
theorem isHermitian_kernelProjector {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    (kernelProjector hρ).IsHermitian :=
  (posSemidef_kernelProjector hρ).isHermitian

/-- Multiplying `ρ` on the left by its kernel projector `Matrix.kernelProjector hρ` yields zero. -/
@[simp]
theorem kernelProjector_mul_eq_zero {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    kernelProjector hρ * ρ = 0 :=
  one_sub_supportIsometry_mul_conjTranspose_mul hρ

private lemma mul_kernelProjector_eq_zero {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    ρ * kernelProjector hρ = 0 := by
  have h := congrArg conjTranspose (kernelProjector_mul_eq_zero hρ)
  simpa only [conjTranspose_mul, (isHermitian_kernelProjector hρ).eq, hρ.isHermitian.eq,
    conjTranspose_zero] using h

private lemma kernelIsometry_mulVec_injective {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    Function.Injective (kernelIsometry hρ).mulVec := by
  intro x y hxy
  have h1 := congrArg ((kernelIsometry hρ)ᴴ *ᵥ ·) hxy
  simpa only [mulVec_mulVec, conjTranspose_mul_kernelIsometry, one_mulVec] using h1

private lemma nonempty_kernelIdx_of_not_posDef {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef)
    (hrank : ¬ ρ.PosDef) : Nonempty (KernelIdx hρ) := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact hrank (hρ.isHermitian.posDef_iff_eigenvalues_pos.mpr fun k ↦
    by_contra fun hk ↦ h.false ⟨k, hk⟩)

/-- When `ρ` is positive semidefinite and rank-deficient (`¬ ρ.PosDef`) and `σ` is positive
definite, `0 < RCLike.re (kernelProjector hρ * σ).trace`. -/
theorem re_trace_kernelProjector_mul_pos {ρ σ : Matrix m m 𝕜} (hρ : ρ.PosSemidef)
    (hrank : ¬ ρ.PosDef) (hσ : σ.PosDef) :
    0 < RCLike.re (kernelProjector hρ * σ).trace := by
  have hne : Nonempty (KernelIdx hρ) := nonempty_kernelIdx_of_not_posDef hρ hrank
  have hσ₀₀ : ((kernelIsometry hρ)ᴴ * σ * kernelIsometry hρ).PosDef :=
    hσ.conjTranspose_mul_mul_same (kernelIsometry_mulVec_injective hρ)
  have htr : (kernelProjector hρ * σ).trace =
      ((kernelIsometry hρ)ᴴ * σ * kernelIsometry hρ).trace := by
    rw [kernelProjector_eq_kernelIsometry_mul_conjTranspose, Matrix.mul_assoc (kernelIsometry hρ),
      trace_mul_comm]
  rw [htr]
  exact (RCLike.pos_iff.mp hσ₀₀.trace_pos).1

end KernelProjector

/-! ### 2. Block-diagonal functional calculus and entropy additivity -/

section BlockEntropy

variable {𝕜 p q : Type*} [RCLike 𝕜]

variable [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- The von Neumann entropy of a block-diagonal Hermitian matrix `fromBlocks A 0 0 B` is the sum
`A.vonNeumannEntropy + B.vonNeumannEntropy`. -/
theorem vonNeumannEntropy_fromBlocks_zero {A : Matrix p p 𝕜} {B : Matrix q q 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (fromBlocks A 0 0 B).vonNeumannEntropy = A.vonNeumannEntropy + B.vonNeumannEntropy := by
  simp only [vonNeumannEntropy_def, cfc_fromBlocks_zero₁₂_zero₂₁ hA hB Real.negMulLog,
    trace_fromBlocks, map_add]

end BlockEntropy

/-! ### 3. Linear mixture bounds for von Neumann entropy -/

section MixtureBounds

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private lemma vonNeumannEntropy_convex_le_of_posDef_posSemidef {σ τ : Matrix m m 𝕜}
    (hσ : σ.PosDef) (hσ₁ : σ.IsDensityMatrix) (hτ : τ.PosSemidef)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ((1 - t) • σ + t • τ).vonNeumannEntropy ≤
      σ.vonNeumannEntropy +
        (1 - RCLike.re τ.trace - σ.vonNeumannEntropy -
          RCLike.re (τ * cfc Real.log σ).trace) * t := by
  let ρ : Matrix m m 𝕜 := (1 - t) • σ + t • τ
  have hρ : ρ.PosSemidef := (hσ.posSemidef.smul (sub_nonneg.mpr ht₁)).add (hτ.smul ht₀)
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hσ.mulVec_injective]
    exact bot_le
  have hklein := hρ.re_trace_sub_trace_le_relativeEntropy hσ.posSemidef
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, EReal.coe_le_coe_iff]
    at hklein
  have htr_sub : RCLike.re (ρ.trace - σ.trace) = (RCLike.re τ.trace - 1) * t := by
    simp only [ρ, trace_add, trace_smul, map_sub, map_add, RCLike.smul_re, hσ₁.re_trace]
    ring
  have hlog : RCLike.re (ρ * cfc Real.log σ).trace =
      -(1 - t) * σ.vonNeumannEntropy + t * RCLike.re (τ * cfc Real.log σ).trace := by
    simp only [ρ, add_mul, smul_mul_assoc, trace_add, trace_smul, map_add, RCLike.smul_re,
      hσ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    ring
  linarith

/-- Upper linear bound on the von Neumann entropy along a mixture `(1 - t) • σ + t • τ`
anchored at a positive definite density matrix `σ`. -/
theorem IsDensityMatrix.vonNeumannEntropy_convex_le_of_posDef {σ τ : Matrix m m 𝕜}
    (hσ : σ.PosDef) (hσ₁ : σ.IsDensityMatrix) (hτ : τ.IsDensityMatrix)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ((1 - t) • σ + t • τ).vonNeumannEntropy ≤
      σ.vonNeumannEntropy + (-σ.vonNeumannEntropy - RCLike.re (τ * cfc Real.log σ).trace) * t := by
  simpa [hτ.re_trace] using
    vonNeumannEntropy_convex_le_of_posDef_posSemidef hσ hσ₁ hτ.posSemidef ht₀ ht₁

private lemma vonNeumannEntropy_convex_ge_of_concave_posSemidef {σ τ : Matrix m m 𝕜}
    (hσ : σ.IsDensityMatrix) (hτ : τ.PosSemidef) (htr : RCLike.re τ.trace ≤ 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    σ.vonNeumannEntropy - σ.vonNeumannEntropy * t ≤ ((1 - t) • σ + t • τ).vonNeumannEntropy := by
  have hconc := concaveOn_vonNeumannEntropy.2 hσ.posSemidef hτ (sub_nonneg.mpr ht₁) ht₀
    (sub_add_cancel 1 t)
  have hnn : 0 ≤ τ.vonNeumannEntropy := hτ.vonNeumannEntropy_nonneg htr
  simp only [smul_eq_mul] at hconc
  linarith [mul_nonneg ht₀ hnn]

/-- Lower linear bound on the von Neumann entropy along a mixture `(1 - t) • σ + t • τ` of
density matrices, derived from concavity and nonnegativity of von Neumann entropy. -/
theorem IsDensityMatrix.vonNeumannEntropy_convex_ge_of_concave {σ τ : Matrix m m 𝕜}
    (hσ : σ.IsDensityMatrix) (hτ : τ.IsDensityMatrix) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    σ.vonNeumannEntropy - σ.vonNeumannEntropy * t ≤ ((1 - t) • σ + t • τ).vonNeumannEntropy :=
  vonNeumannEntropy_convex_ge_of_concave_posSemidef hσ hτ.posSemidef hτ.re_trace.le ht₀ ht₁

end MixtureBounds

/-! ### 4. Two-sided entropic singularity bounds -/

section SingularityBounds

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private lemma nonempty_supportIdx_of_isDensityMatrix {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    Nonempty (SupportIdx hρ.posSemidef) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have heig : ∀ k : m, hρ.posSemidef.isHermitian.eigenvalues k = 0 := fun k ↦
    le_antisymm (not_lt.mp fun hk ↦ h.false ⟨k, hk⟩) (hρ.posSemidef.eigenvalues_nonneg k)
  have htr : RCLike.re ρ.trace = 0 := by
    rw [hρ.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [heig k]
  linarith [hρ.re_trace]

private lemma support_kernel_unitary_mul_self {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    let U : Matrix m (SupportIdx hρ ⊕ KernelIdx hρ) 𝕜 :=
      fromCols (supportIsometry hρ) (kernelIsometry hρ)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  intro U
  have hU_adj : Uᴴ = fromRows (supportIsometry hρ)ᴴ (kernelIsometry hρ)ᴴ := by
    simp [U, conjTranspose_fromCols_eq_fromRows_conjTranspose]
  have h12 : (supportIsometry hρ)ᴴ * kernelIsometry hρ = 0 :=
    conjTranspose_supportIsometry_mul_kernelIsometry hρ
  have h21 : (kernelIsometry hρ)ᴴ * supportIsometry hρ = 0 := by
    have h := congrArg conjTranspose h12
    simpa [conjTranspose_mul] using h
  refine ⟨?_, ?_⟩
  · rw [hU_adj, fromRows_mul_fromCols, conjTranspose_mul_supportIsometry,
      conjTranspose_mul_kernelIsometry, h12, h21, fromBlocks_one]
  · rw [hU_adj, fromCols_mul_fromRows, supportIsometry_proj_add_kernelIsometry_proj]

private lemma support_kernel_unitary_conj_state {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    let U : Matrix m (SupportIdx hρ ⊕ KernelIdx hρ) 𝕜 :=
      fromCols (supportIsometry hρ) (kernelIsometry hρ)
    Uᴴ * ρ * U = fromBlocks (supportState hρ) 0 0 0 := by
  intro U
  have hU_adj : Uᴴ = fromRows (supportIsometry hρ)ᴴ (kernelIsometry hρ)ᴴ := by
    simp [U, conjTranspose_fromCols_eq_fromRows_conjTranspose]
  have hkerR : ρ * kernelIsometry hρ = 0 := by
    calc
      ρ * kernelIsometry hρ
          = ρ * (kernelIsometry hρ * ((kernelIsometry hρ)ᴴ * kernelIsometry hρ)) := by
            rw [conjTranspose_mul_kernelIsometry, Matrix.mul_one]
      _ = (ρ * kernelProjector hρ) * kernelIsometry hρ := by
            rw [kernelProjector_eq_kernelIsometry_mul_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [mul_kernelProjector_eq_zero hρ, Matrix.zero_mul]
  have hkerL : (kernelIsometry hρ)ᴴ * ρ = 0 := by
    have h := congrArg conjTranspose hkerR
    simpa [conjTranspose_mul, hρ.isHermitian.eq] using h
  rw [hU_adj, Matrix.mul_assoc, mul_fromCols, fromRows_mul_fromCols]
  simp only [← Matrix.mul_assoc, hkerR, hkerL, Matrix.mul_zero, Matrix.zero_mul,
    ← supportState_def]

private lemma support_kernel_unitary_conj_matrix {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef)
    (σ : Matrix m m 𝕜) :
    let U : Matrix m (SupportIdx hρ ⊕ KernelIdx hρ) 𝕜 :=
      fromCols (supportIsometry hρ) (kernelIsometry hρ)
    Uᴴ * σ * U = fromBlocks
      ((supportIsometry hρ)ᴴ * σ * supportIsometry hρ)
      ((supportIsometry hρ)ᴴ * σ * kernelIsometry hρ)
      ((kernelIsometry hρ)ᴴ * σ * supportIsometry hρ)
      ((kernelIsometry hρ)ᴴ * σ * kernelIsometry hρ) := by
  intro U
  have hU_adj : Uᴴ = fromRows (supportIsometry hρ)ᴴ (kernelIsometry hρ)ᴴ := by
    simp [U, conjTranspose_fromCols_eq_fromRows_conjTranspose]
  rw [hU_adj, Matrix.mul_assoc, mul_fromCols, fromRows_mul_fromCols]
  simp only [Matrix.mul_assoc]

private lemma vonNeumannEntropy_smul_kernelBlock {n : Type*} [Fintype n] [DecidableEq n]
    {σ₀₀ : Matrix n n 𝕜} (hσ₀₀ : σ₀₀.IsHermitian) (t : ℝ) :
    (t • σ₀₀).vonNeumannEntropy =
      RCLike.re σ₀₀.trace * (t * Real.log (1 / t)) + σ₀₀.vonNeumannEntropy * t := by
  simp only [hσ₀₀.vonNeumannEntropy_smul t, Real.negMulLog, one_div, Real.log_inv]
  ring

private lemma dotProduct_mulVec_eq_inner {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α 𝕜) (u v : α → 𝕜) :
    star u ⬝ᵥ M *ᵥ v = ⟪WithLp.toLp 2 u, M.toEuclideanLin (WithLp.toLp 2 v)⟫_𝕜 := by
  simp [dotProduct, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mul_comm]

private lemma posSemidef_block_perturbation_gap
    {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    [Nonempty p] [Nonempty q]
    {S₀ σ₁₁ : Matrix p p 𝕜} {σ₁₀ : Matrix p q 𝕜} {σ₀₀ : Matrix q q 𝕜}
    (hS₀ : S₀.PosDef) (hσ₁₁ : σ₁₁.PosSemidef) (hσ₀₀ : σ₀₀.PosDef) :
    let μ₁ := hS₀.isHermitian.minEigenvalue
    let μ₀ := hσ₀₀.isHermitian.minEigenvalue
    let K := ‖σ₁₀.toEuclideanLin.toContinuousLinearMap‖
    let c₁ := 2 * K / μ₁ + 1
    let c₂ := K / μ₀ + 1
    0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
        (fromBlocks (c₁ • ((1 - t) • S₀ + t • σ₁₁)) (-σ₁₀) (-σ₁₀ᴴ) (c₂ • σ₀₀)).PosSemidef := by
  intro μ₁ μ₀ K c₁ c₂
  have hμ₁ : 0 < μ₁ := hS₀.minEigenvalue_pos
  have hμ₀ : 0 < μ₀ := hσ₀₀.minEigenvalue_pos
  have hK : 0 ≤ K := norm_nonneg _
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  refine ⟨hc₁, hc₂, fun t ht₀ ht₁ ↦ ?_⟩
  set A_t : Matrix p p 𝕜 := (1 - t) • S₀ + t • σ₁₁
  have hA_t_herm : A_t.IsHermitian :=
    ((hS₀.posSemidef.smul (by linarith)).add (hσ₁₁.smul ht₀.le)).isHermitian
  set N : Matrix (p ⊕ q) (p ⊕ q) 𝕜 := fromBlocks (c₁ • A_t) (-σ₁₀) (-σ₁₀ᴴ) (c₂ • σ₀₀)
  have hN_herm : N.IsHermitian := by
    have hc₁_herm : (c₁ • A_t).IsHermitian :=
      IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg hc₁) hA_t_herm
    have hc₂_herm : (c₂ • σ₀₀).IsHermitian :=
      IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg hc₂) hσ₀₀.isHermitian
    rw [IsHermitian, fromBlocks_conjTranspose, conjTranspose_neg, conjTranspose_neg,
      conjTranspose_conjTranspose, hc₁_herm.eq, hc₂_herm.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hN_herm fun z ↦ ?_
  have hself : starRingEnd 𝕜 (star z ⬝ᵥ N *ᵥ z) = star z ⬝ᵥ N *ᵥ z := by
    rw [← RCLike.star_def]
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (N j i) = N i j := by
      simpa [conjTranspose_apply] using congr_fun₂ hN_herm.eq i j
    rw [hij]
    ring
  rw [← RCLike.conj_eq_iff_re.mp hself]
  refine RCLike.ofReal_nonneg.mpr ?_
  set x : p → 𝕜 := z ∘ Sum.inl
  set y : q → 𝕜 := z ∘ Sum.inr
  have hz_eq : z = Sum.elim x y := by ext (i | i) <;> rfl
  have hquad : star z ⬝ᵥ N *ᵥ z =
      star x ⬝ᵥ (c₁ • A_t) *ᵥ x - star x ⬝ᵥ σ₁₀ *ᵥ y -
        star y ⬝ᵥ σ₁₀ᴴ *ᵥ x + star y ⬝ᵥ (c₂ • σ₀₀) *ᵥ y := by
    rw [hz_eq]
    simp only [N, fromBlocks_mulVec, neg_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.star_apply,
      Pi.add_apply, Pi.neg_apply, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  set xe : EuclideanSpace 𝕜 p := WithLp.toLp 2 x
  set ye : EuclideanSpace 𝕜 q := WithLp.toLp 2 y
  have hbound₁ : K * ‖xe‖ ^ 2 ≤ RCLike.re (star x ⬝ᵥ (c₁ • A_t) *ᵥ x) := by
    have hS₀_q : μ₁ * ‖xe‖ ^ 2 ≤ RCLike.re (star x ⬝ᵥ S₀ *ᵥ x) := by
      rw [dotProduct_mulVec_eq_inner]
      exact hS₀.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner xe
    have hσ₁₁_q : 0 ≤ RCLike.re (star x ⬝ᵥ σ₁₁ *ᵥ x) := hσ₁₁.re_dotProduct_nonneg x
    have hA_q : (1 / 2 : ℝ) * (μ₁ * ‖xe‖ ^ 2) ≤ RCLike.re (star x ⬝ᵥ A_t *ᵥ x) := by
      simp only [A_t, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, map_add,
        RCLike.smul_re]
      nlinarith [mul_nonneg hμ₁.le (sq_nonneg ‖xe‖)]
    have hcoeff : K ≤ c₁ * ((1 / 2 : ℝ) * μ₁) := by
      dsimp only [c₁]
      field_simp
      linarith
    simp only [smul_mulVec, dotProduct_smul, RCLike.smul_re]
    nlinarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖xe‖)]
  have hbound₂ : K * ‖ye‖ ^ 2 ≤ RCLike.re (star y ⬝ᵥ (c₂ • σ₀₀) *ᵥ y) := by
    have hσ₀₀_q : μ₀ * ‖ye‖ ^ 2 ≤ RCLike.re (star y ⬝ᵥ σ₀₀ *ᵥ y) := by
      rw [dotProduct_mulVec_eq_inner]
      exact hσ₀₀.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner ye
    have hcoeff : K ≤ c₂ * μ₀ := by
      dsimp only [c₂]
      field_simp
      linarith
    simp only [smul_mulVec, dotProduct_smul, RCLike.smul_re]
    nlinarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖ye‖)]
  have hcross_symm : star y ⬝ᵥ σ₁₀ᴴ *ᵥ x = star (star x ⬝ᵥ σ₁₀ *ᵥ y) := by
    simp only [dotProduct, mulVec, conjTranspose_apply, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hcross_bound : |RCLike.re (star x ⬝ᵥ σ₁₀ *ᵥ y)| ≤ K * (‖xe‖ * ‖ye‖) := by
    have hinner : star x ⬝ᵥ σ₁₀ *ᵥ y =
        ⟪xe, σ₁₀.toEuclideanLin.toContinuousLinearMap ye⟫_𝕜 := by
      simp [xe, ye, dotProduct, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mul_comm]
    rw [hinner]
    refine (RCLike.abs_re_le_norm _).trans ?_
    refine (norm_inner_le_norm xe _).trans ?_
    have hop := σ₁₀.toEuclideanLin.toContinuousLinearMap.le_opNorm ye
    nlinarith [norm_nonneg xe]
  have hre_quad : RCLike.re (star z ⬝ᵥ N *ᵥ z) =
      RCLike.re (star x ⬝ᵥ (c₁ • A_t) *ᵥ x) - 2 * RCLike.re (star x ⬝ᵥ σ₁₀ *ᵥ y) +
        RCLike.re (star y ⬝ᵥ (c₂ • σ₀₀) *ᵥ y) := by
    rw [hquad]
    simp only [map_add, map_sub, hcross_symm, RCLike.star_def, RCLike.conj_re]
    ring
  rw [hre_quad]
  have hcs := le_abs_self (RCLike.re (star x ⬝ᵥ σ₁₀ *ᵥ y)) |>.trans hcross_bound
  have hsq : 2 * (‖xe‖ * ‖ye‖) ≤ ‖xe‖ ^ 2 + ‖ye‖ ^ 2 := by
    simpa [mul_assoc] using two_mul_le_add_sq ‖xe‖ ‖ye‖
  nlinarith

/-- Quantitative upper bound for the `t log (1 / t)` entropic singularity when perturbing a
rank-deficient density matrix `ρ` toward a positive definite density matrix `σ` along
`(1 - t) • ρ + t • σ` for `t ∈ (0, 1 / 2]`. -/
theorem IsDensityMatrix.entropic_singularity_upper_bound {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hrank : ¬ ρ.PosDef) (hσ : σ.PosDef) (hσ₁ : σ.IsDensityMatrix) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ((1 - t) • ρ + t • σ).vonNeumannEntropy ≤
        ρ.vonNeumannEntropy +
          RCLike.re (kernelProjector hρ.posSemidef * σ).trace * (t * Real.log (1 / t)) +
          C * t := by
  let S₀ := supportState hρ.posSemidef
  let σ₁₁ := (supportIsometry hρ.posSemidef)ᴴ * σ * supportIsometry hρ.posSemidef
  let σ₁₀ := (supportIsometry hρ.posSemidef)ᴴ * σ * kernelIsometry hρ.posSemidef
  let σ₀₁ := (kernelIsometry hρ.posSemidef)ᴴ * σ * supportIsometry hρ.posSemidef
  let σ₀₀ := (kernelIsometry hρ.posSemidef)ᴴ * σ * kernelIsometry hρ.posSemidef
  let b := RCLike.re (kernelProjector hρ.posSemidef * σ).trace
  have hb_pos : 0 < b := re_trace_kernelProjector_mul_pos hρ.posSemidef hrank hσ
  have hS₀_pd : S₀.PosDef := posDef_supportState hρ.posSemidef
  have hS₀_dm : S₀.IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hS₀_pd.posSemidef, (trace_supportState hρ.posSemidef).trans hρ.trace⟩
  have hS₀_ent : S₀.vonNeumannEntropy = ρ.vonNeumannEntropy := by
    conv_rhs => rw [← supportIsometry_conj_supportState hρ.posSemidef]
    exact (vonNeumannEntropy_conj_of_conjTranspose_mul_self
      (conjTranspose_mul_supportIsometry hρ.posSemidef) S₀).symm
  have hσ₁₁_psd : σ₁₁.PosSemidef := hσ.posSemidef.conjTranspose_mul_mul_same _
  have hσ₀₀_pd : σ₀₀.PosDef :=
    hσ.conjTranspose_mul_mul_same (kernelIsometry_mulVec_injective hρ.posSemidef)
  have hb_eq : RCLike.re σ₀₀.trace = b := by
    dsimp only [b, σ₀₀]
    rw [kernelProjector_eq_kernelIsometry_mul_conjTranspose,
      Matrix.mul_assoc (kernelIsometry hρ.posSemidef), trace_mul_comm]
  obtain ⟨hU_left, hU_right⟩ := support_kernel_unitary_mul_self hρ.posSemidef
  set U : Matrix m (SupportIdx hρ.posSemidef ⊕ KernelIdx hρ.posSemidef) 𝕜 :=
    fromCols (supportIsometry hρ.posSemidef) (kernelIsometry hρ.posSemidef)
  have hU_rho : Uᴴ * ρ * U = fromBlocks S₀ 0 0 0 :=
    support_kernel_unitary_conj_state hρ.posSemidef
  have hU_sigma : Uᴴ * σ * U = fromBlocks σ₁₁ σ₁₀ σ₀₁ σ₀₀ :=
    support_kernel_unitary_conj_matrix hρ.posSemidef σ
  have htr_sum : RCLike.re σ₁₁.trace + RCLike.re σ₀₀.trace = 1 := by
    have h1 : (Uᴴ * σ * U).trace = 1 := by
      rw [trace_mul_cycle, hU_right, Matrix.one_mul, hσ₁.trace]
    rw [hU_sigma, trace_fromBlocks] at h1
    simpa [map_add] using congrArg RCLike.re h1
  have h1_sub : 1 - RCLike.re σ₁₁.trace = b := by linarith
  refine ⟨b - S₀.vonNeumannEntropy - RCLike.re (σ₁₁ * cfc Real.log S₀).trace +
      σ₀₀.vonNeumannEntropy, fun t ht₀ ht₁ ↦ ?_⟩
  set ρ_t : Matrix m m 𝕜 := (1 - t) • ρ + t • σ
  set A_t : Matrix (SupportIdx hρ.posSemidef) (SupportIdx hρ.posSemidef) 𝕜 :=
    (1 - t) • S₀ + t • σ₁₁
  set B_t : Matrix (KernelIdx hρ.posSemidef) (KernelIdx hρ.posSemidef) 𝕜 := t • σ₀₀
  set M_t := Uᴴ * ρ_t * U
  set ρtilde_t := fromBlocks A_t 0 0 B_t
  have hM_eq : M_t = fromBlocks A_t (t • σ₁₀) (t • σ₀₁) B_t := by
    simp only [M_t, ρ_t, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hU_rho, hU_sigma, fromBlocks_smul, fromBlocks_add, smul_zero, zero_add]
    rfl
  have hA_pd : A_t.PosDef :=
    (hS₀_pd.smul (by linarith)).add_posSemidef (hσ₁₁_psd.smul ht₀.le)
  have hB_pd : B_t.PosDef := hσ₀₀_pd.smul ht₀
  have hρtilde_pd : ρtilde_t.PosDef := posDef_fromBlocks_zero₁₂_zero₂₁_iff.mpr ⟨hA_pd, hB_pd⟩
  have hM_psd : M_t.PosSemidef :=
    ((hρ.posSemidef.smul (by linarith)).add (hσ.posSemidef.smul ht₀.le)).conjTranspose_mul_mul_same
      U
  have htr_eq : M_t.trace = ρtilde_t.trace := by
    rw [hM_eq, trace_fromBlocks, trace_fromBlocks]
  have hklein := hM_psd.relativeEntropy_nonneg hρtilde_pd.posSemidef htr_eq
  have hker : LinearMap.ker ρtilde_t.mulVecLin ≤ LinearMap.ker M_t.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hρtilde_pd.mulVec_injective]
    exact bot_le
  rw [hM_psd.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, ← EReal.coe_zero,
    EReal.coe_le_coe_iff] at hklein
  have hpinch : M_t.vonNeumannEntropy ≤ ρtilde_t.vonNeumannEntropy := by
    have hlog_block : cfc Real.log ρtilde_t =
        fromBlocks (cfc Real.log A_t) 0 0 (cfc Real.log B_t) :=
      cfc_fromBlocks_zero₁₂_zero₂₁ hA_pd.isHermitian hB_pd.isHermitian Real.log
    have hmul_log : (M_t * cfc Real.log ρtilde_t).trace =
        (A_t * cfc Real.log A_t).trace + (B_t * cfc Real.log B_t).trace := by
      rw [hM_eq, hlog_block, fromBlocks_multiply, trace_fromBlocks]
      simp
    have hre_log : -RCLike.re (M_t * cfc Real.log ρtilde_t).trace = ρtilde_t.vonNeumannEntropy := by
      rw [hmul_log, map_add, neg_add,
        ← hA_pd.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
        ← hB_pd.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
        ← vonNeumannEntropy_fromBlocks_zero hA_pd.isHermitian hB_pd.isHermitian]
    linarith
  have hEnt_M : M_t.vonNeumannEntropy = ρ_t.vonNeumannEntropy := by
    have hW : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa only [conjTranspose_conjTranspose] using hU_right
    simpa only [conjTranspose_conjTranspose] using
      vonNeumannEntropy_conj_of_conjTranspose_mul_self hW ρ_t
  have hEnt_tilde : ρtilde_t.vonNeumannEntropy =
      A_t.vonNeumannEntropy + b * (t * Real.log (1 / t)) + σ₀₀.vonNeumannEntropy * t := by
    rw [vonNeumannEntropy_fromBlocks_zero hA_pd.isHermitian hB_pd.isHermitian,
      vonNeumannEntropy_smul_kernelBlock hσ₀₀_pd.isHermitian t, hb_eq]
    ring
  have hA_le := vonNeumannEntropy_convex_le_of_posDef_posSemidef hS₀_pd hS₀_dm hσ₁₁_psd
    ht₀.le (by linarith [hb_pos])
  rw [h1_sub] at hA_le
  linarith

/-- Quantitative lower bound for the `t log (1 / t)` entropic singularity when perturbing a
rank-deficient density matrix `ρ` toward a positive definite density matrix `σ` along
`(1 - t) • ρ + t • σ` for `t ∈ (0, 1 / 2]`. -/
theorem IsDensityMatrix.entropic_singularity_lower_bound {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hrank : ¬ ρ.PosDef) (hσ : σ.PosDef) (hσ₁ : σ.IsDensityMatrix) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ρ.vonNeumannEntropy +
          RCLike.re (kernelProjector hρ.posSemidef * σ).trace * (t * Real.log (1 / t)) -
          C * t ≤
        ((1 - t) • ρ + t • σ).vonNeumannEntropy := by
  have hne_supp : Nonempty (SupportIdx hρ.posSemidef) := nonempty_supportIdx_of_isDensityMatrix hρ
  have hne_ker : Nonempty (KernelIdx hρ.posSemidef) :=
    nonempty_kernelIdx_of_not_posDef hρ.posSemidef hrank
  let S₀ := supportState hρ.posSemidef
  let σ₁₁ := (supportIsometry hρ.posSemidef)ᴴ * σ * supportIsometry hρ.posSemidef
  let σ₁₀ := (supportIsometry hρ.posSemidef)ᴴ * σ * kernelIsometry hρ.posSemidef
  let σ₀₁ := (kernelIsometry hρ.posSemidef)ᴴ * σ * supportIsometry hρ.posSemidef
  let σ₀₀ := (kernelIsometry hρ.posSemidef)ᴴ * σ * kernelIsometry hρ.posSemidef
  let b := RCLike.re (kernelProjector hρ.posSemidef * σ).trace
  have hS₀_pd : S₀.PosDef := posDef_supportState hρ.posSemidef
  have hS₀_dm : S₀.IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hS₀_pd.posSemidef, (trace_supportState hρ.posSemidef).trans hρ.trace⟩
  have hS₀_ent : S₀.vonNeumannEntropy = ρ.vonNeumannEntropy := by
    conv_rhs => rw [← supportIsometry_conj_supportState hρ.posSemidef]
    exact (vonNeumannEntropy_conj_of_conjTranspose_mul_self
      (conjTranspose_mul_supportIsometry hρ.posSemidef) S₀).symm
  have hσ₁₁_psd : σ₁₁.PosSemidef := hσ.posSemidef.conjTranspose_mul_mul_same _
  have hσ₀₀_pd : σ₀₀.PosDef :=
    hσ.conjTranspose_mul_mul_same (kernelIsometry_mulVec_injective hρ.posSemidef)
  have hb_eq : RCLike.re σ₀₀.trace = b := by
    dsimp only [b, σ₀₀]
    rw [kernelProjector_eq_kernelIsometry_mul_conjTranspose,
      Matrix.mul_assoc (kernelIsometry hρ.posSemidef), trace_mul_comm]
  have hσ₁₀_adj : σ₁₀ᴴ = σ₀₁ := by
    simp [σ₁₀, σ₀₁, conjTranspose_mul, hσ.isHermitian.eq, Matrix.mul_assoc]
  obtain ⟨hU_left, hU_right⟩ := support_kernel_unitary_mul_self hρ.posSemidef
  set U : Matrix m (SupportIdx hρ.posSemidef ⊕ KernelIdx hρ.posSemidef) 𝕜 :=
    fromCols (supportIsometry hρ.posSemidef) (kernelIsometry hρ.posSemidef)
  have hU_rho : Uᴴ * ρ * U = fromBlocks S₀ 0 0 0 :=
    support_kernel_unitary_conj_state hρ.posSemidef
  have hU_sigma : Uᴴ * σ * U = fromBlocks σ₁₁ σ₁₀ σ₀₁ σ₀₀ :=
    support_kernel_unitary_conj_matrix hρ.posSemidef σ
  have htr_sum : RCLike.re σ₁₁.trace + RCLike.re σ₀₀.trace = 1 := by
    have h1 : (Uᴴ * σ * U).trace = 1 := by
      rw [trace_mul_cycle, hU_right, Matrix.one_mul, hσ₁.trace]
    rw [hU_sigma, trace_fromBlocks] at h1
    simpa [map_add] using congrArg RCLike.re h1
  have htr_σ₁₁_le : RCLike.re σ₁₁.trace ≤ 1 := by
    have hnn : 0 ≤ RCLike.re σ₀₀.trace := (RCLike.pos_iff.mp hσ₀₀_pd.trace_pos).1.le
    linarith
  obtain ⟨hc₁, hc₂, hgap⟩ :=
    posSemidef_block_perturbation_gap hS₀_pd hσ₁₁_psd hσ₀₀_pd
  set c₁ := 2 * ‖σ₁₀.toEuclideanLin.toContinuousLinearMap‖ / hS₀_pd.isHermitian.minEigenvalue + 1
  set c₂ := ‖σ₁₀.toEuclideanLin.toContinuousLinearMap‖ / hσ₀₀_pd.isHermitian.minEigenvalue + 1
  refine ⟨S₀.vonNeumannEntropy - σ₀₀.vonNeumannEntropy + c₁ + b * Real.log (1 + c₂),
    fun t ht₀ ht₁ ↦ ?_⟩
  set ρ_t : Matrix m m 𝕜 := (1 - t) • ρ + t • σ
  set A_t : Matrix (SupportIdx hρ.posSemidef) (SupportIdx hρ.posSemidef) 𝕜 :=
    (1 - t) • S₀ + t • σ₁₁
  set B_t : Matrix (KernelIdx hρ.posSemidef) (KernelIdx hρ.posSemidef) 𝕜 := t • σ₀₀
  set M_t := Uᴴ * ρ_t * U
  have hM_eq : M_t = fromBlocks A_t (t • σ₁₀) (t • σ₀₁) B_t := by
    simp only [M_t, ρ_t, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hU_rho, hU_sigma, fromBlocks_smul, fromBlocks_add, smul_zero, zero_add]
    rfl
  have hA_pd : A_t.PosDef :=
    (hS₀_pd.smul (by linarith)).add_posSemidef (hσ₁₁_psd.smul ht₀.le)
  have hB_pd : B_t.PosDef := hσ₀₀_pd.smul ht₀
  have h1c₁ : 0 < 1 + c₁ * t := by positivity
  have h1c₂ : 0 < 1 + c₂ := by positivity
  set D₁ := (1 + c₁ * t) • A_t
  set D₂ := (1 + c₂) • B_t
  have hD₁_pd : D₁.PosDef := hA_pd.smul h1c₁
  have hD₂_pd : D₂.PosDef := hB_pd.smul h1c₂
  set G_t := fromBlocks D₁ 0 0 D₂
  have hM_psd : M_t.PosSemidef :=
    ((hρ.posSemidef.smul (by linarith)).add (hσ.posSemidef.smul ht₀.le)).conjTranspose_mul_mul_same
      U
  have hGM_psd : (G_t - M_t).PosSemidef := by
    have hdiff : G_t - M_t =
        t • fromBlocks (c₁ • A_t) (-σ₁₀) (-σ₁₀ᴴ) (c₂ • σ₀₀) := by
      rw [hM_eq, hσ₁₀_adj]
      ext (i | i) (j | j)
      · simp [G_t, D₁, add_smul, one_smul, smul_smul, mul_comm c₁ t]
      · simp [G_t]
      · simp [G_t]
      · simp [G_t, D₂, B_t, add_mul, one_mul, add_smul, smul_smul, mul_comm c₂ t]
    rw [hdiff]
    exact (hgap t ht₀ ht₁).smul ht₀.le
  have htr_le := hM_psd.re_trace_mul_cfc_log_le hGM_psd
  have hlog_G : cfc Real.log G_t =
      fromBlocks (Real.log (1 + c₁ * t) • 1 + cfc Real.log A_t) 0 0
        (Real.log (1 + c₂) • 1 + cfc Real.log B_t) := by
    rw [cfc_fromBlocks_zero₁₂_zero₂₁ hD₁_pd.isHermitian hD₂_pd.isHermitian Real.log,
      hA_pd.cfc_log_smul h1c₁, hB_pd.cfc_log_smul h1c₂]
  have hmul_G : RCLike.re (M_t * cfc Real.log G_t).trace =
      Real.log (1 + c₁ * t) * RCLike.re A_t.trace - A_t.vonNeumannEntropy +
        Real.log (1 + c₂) * RCLike.re B_t.trace - B_t.vonNeumannEntropy := by
    rw [hM_eq, hlog_G, fromBlocks_multiply, trace_fromBlocks]
    simp only [Matrix.mul_zero, add_zero, zero_add, mul_add, Matrix.mul_smul, Matrix.mul_one,
      trace_add, trace_smul, map_add, RCLike.smul_re]
    rw [hA_pd.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      hB_pd.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    ring
  have htr_A_nn : 0 ≤ RCLike.re A_t.trace := by
    simp only [A_t, trace_add, trace_smul, map_add, RCLike.smul_re, hS₀_dm.re_trace]
    have hnn11 : 0 ≤ RCLike.re σ₁₁.trace := by
      have := hσ₁₁_psd.eigenvalues_nonneg
      rw [hσ₁₁_psd.isHermitian.trace_eq_sum_eigenvalues, map_sum]
      exact Finset.sum_nonneg fun i _ ↦ by simp [this i]
    nlinarith
  have htr_A_le : RCLike.re A_t.trace ≤ 1 := by
    simp only [A_t, trace_add, trace_smul, map_add, RCLike.smul_re, hS₀_dm.re_trace]
    nlinarith
  have hlog1 : Real.log (1 + c₁ * t) * RCLike.re A_t.trace ≤ c₁ * t := by
    have h1 : Real.log (1 + c₁ * t) ≤ c₁ * t := by
      simpa using Real.log_le_sub_one_of_pos h1c₁
    have h2 : 0 ≤ Real.log (1 + c₁ * t) := Real.log_nonneg (by linarith [mul_nonneg hc₁ ht₀.le])
    nlinarith
  have htr_B : Real.log (1 + c₂) * RCLike.re B_t.trace = (b * Real.log (1 + c₂)) * t := by
    simp only [B_t, trace_smul, RCLike.smul_re, hb_eq]
    ring
  have hEnt_M : M_t.vonNeumannEntropy = ρ_t.vonNeumannEntropy := by
    have hW : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa only [conjTranspose_conjTranspose] using hU_right
    simpa only [conjTranspose_conjTranspose] using
      vonNeumannEntropy_conj_of_conjTranspose_mul_self hW ρ_t
  have hM_lower : A_t.vonNeumannEntropy + B_t.vonNeumannEntropy -
      (c₁ + b * Real.log (1 + c₂)) * t ≤ ρ_t.vonNeumannEntropy := by
    rw [← hEnt_M, hM_psd.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    linarith
  have hA_ge := vonNeumannEntropy_convex_ge_of_concave_posSemidef hS₀_dm hσ₁₁_psd htr_σ₁₁_le
    ht₀.le (by linarith)
  have hB_eq : B_t.vonNeumannEntropy =
      b * (t * Real.log (1 / t)) + σ₀₀.vonNeumannEntropy * t := by
    rw [vonNeumannEntropy_smul_kernelBlock hσ₀₀_pd.isHermitian t, hb_eq]
  linarith

end SingularityBounds

end Matrix
