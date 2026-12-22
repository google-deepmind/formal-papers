/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Singular Systems, Picard's Criterion, and Linear Spectral Filter Regularization

For a bounded linear operator `T : E →L[𝕜] F` between complete inner product spaces over `𝕜`
(`[RCLike 𝕜]`), a *singular system* `(σ, v, u)` indexed by `ι` consists of strictly positive real
singular values `σ : ι → ℝ`, an orthonormal family of right singular vectors `v : ι → E`, and an
orthonormal family of left singular vectors `u : ι → F` satisfying the coupled singular equations
`T (v i) = σ i • u i` and `T.adjoint (u i) = σ i • v i` together with the unconditional Schmidt
expansion `T x = ∑' i, (σ i * ⟪v i, x⟫_𝕜) • u i` for every `x : E`.

This module develops the operator-theoretic and regularization calculus associated with singular
systems in Hilbert spaces, following E. Picard, *Rend. Circ. Mat. Palermo* **29** (1910), 79–97;
A. Kirsch, *An Introduction to the Mathematical Theory of Inverse Problems*, Springer (1996),
Chapter 2; and H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*,
Kluwer (1996), Sections 2.2 and 4.1:

1. **Singular-system calculus and residual Parseval identity**: Gram eigenvector equations,
   operator-norm bounds `σ i ≤ ‖T‖`, dual Schmidt expansion of `T.adjoint`, kernel and orthogonal
   range characterizations, Fourier expansion of `(ker T)ᗮ.starProjection`, Parseval energy
   identities, the exact residual decomposition
   `‖T x - y‖ ^ 2 = ∑' i, ‖σ i * ⟪v i, x⟫_𝕜 - ⟪u i, y⟫_𝕜‖ ^ 2 +`
   `‖(ker T.adjoint).starProjection y‖ ^ 2`, and compactness properties (`{i | ε ≤ σ i}.Finite`,
   `σ → 0` cofinite, `Countable ι`).
2. **Existence for compact operators**: every compact operator `T : E →L[𝕜] F` admits a countable
   singular system (`IsCompactOperator.exists_isSingularSystem`), and when `T` does not have
   finite-dimensional range it admits a `ℕ`-indexed singular system with `Antitone σ` and
   `σ n → 0` (`IsCompactOperator.exists_nat_antitone_isSingularSystem`).
3. **Picard's solvability criterion**: `∃ x, T x = y` holds if and only if
   `y ∈ (ker T.adjoint)ᗮ` and `∑' i, ‖⟪u i, y⟫_𝕜‖ ^ 2 / (σ i) ^ 2 < ∞`, with minimum-norm
   solution `hS.picardSolution y = ∑' i, (⟪u i, y⟫_𝕜 / σ i) • v i`.
4. **Linear spectral filter regularization**: for filter functions satisfying
   `|q (σ i)| ≤ c * σ i`, the spectral filter operator `hS.spectralFilterOp q c hc₀ hc : F →L[𝕜] E`
   has operator norm at most `c`, converges pointwise as `α → 0⁺` to `(ker T)ᗮ.starProjection x`
   under uniform boundedness and `q α (σ i) → 1`, and regularizes noisy data when `c α * δ α → 0`.
5. **Diagonal `ℓ²` witnesses and Picard sharpness**: explicit singular system for positive
   diagonal operators on `ℓ²` and a compact injective diagonal operator on `ℓ²(ℕ, ℝ)` with dense
   range (`(ker T.adjoint)ᗮ = ⊤`) exhibiting data `y` failing Picard's series condition.

## Main declarations

* `ContinuousLinearMap.IsSingularSystem`, `ContinuousLinearMap.isSingularSystem_iff`: singular
  system predicate and characterization.
* `ContinuousLinearMap.IsSingularSystem.hasSum_adjoint_apply`,
  `ContinuousLinearMap.IsSingularSystem.adjoint`,
  `ContinuousLinearMap.IsSingularSystem.topologicalClosure_span_right`,
  `ContinuousLinearMap.IsSingularSystem.hasSum_starProjection_ker_orthogonal`,
  `ContinuousLinearMap.IsSingularSystem.norm_apply_sub_sq_eq`: adjoint symmetry, orthogonal
  subspace identifications, projection expansion, and residual Parseval identity.
* `IsCompactOperator.exists_isSingularSystem`,
  `IsCompactOperator.exists_nat_antitone_isSingularSystem`: existence of countable and
  `ℕ`-indexed antitone singular systems for compact Hilbert-space operators.
* `ContinuousLinearMap.IsSingularSystem.picardSolution`,
  `ContinuousLinearMap.IsSingularSystem.solvable_iff_picard`,
  `ContinuousLinearMap.IsSingularSystem.apply_picardSolution`,
  `ContinuousLinearMap.IsSingularSystem.norm_picardSolution_le`: Picard's solvability theorem and
  minimum-norm solution API.
* `ContinuousLinearMap.IsSingularSystem.spectralFilterOp`,
  `ContinuousLinearMap.IsSingularSystem.norm_spectralFilterOp_le`,
  `ContinuousLinearMap.IsSingularSystem.tendsto_spectralFilterOp_apply_starProjection`,
  `ContinuousLinearMap.IsSingularSystem.tendsto_spectralFilterOp_noisy_of_mem_ker_orthogonal`:
  bounded spectral filter operators, strong zero-noise convergence, and noisy-data regularization.
* `ContinuousLinearMap.isSingularSystem_diagonalCLM`,
  `ContinuousLinearMap.exists_mem_ker_orthogonal_not_solvable_diagonalCLM`: concrete `ℓ²`
  diagonal singular system and non-solvability witness inside `(ker T.adjoint)ᗮ`.

## References

* Long Li, Liang Ding, *SVD method for sparse recovery*, arXiv:2506.11379 (2025) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal lp

universe u

/-! ### Internal orthonormal `ℓ²` synthesis helpers -/

section PrivateOrthonormalPreHilbert

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma summable_norm_sq_inner_right {v : ι → E} (hv : Orthonormal 𝕜 v) (x : E) :
    Summable fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  have h := hv.summable_norm_apply_sq (innerSL 𝕜 x)
  have hfg : (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) = fun i ↦ ‖(innerSL 𝕜 x) (v i)‖ ^ 2 := by
    ext i
    rw [innerSL_apply_apply, norm_inner_symm]
  rwa [hfg]

private lemma pairwise_inner_smul_eq_zero {v : ι → E} (hv : Orthonormal 𝕜 v) (c : ι → 𝕜) :
    Pairwise fun i j ↦ ⟪c i • v i, c j • v j⟫_𝕜 = 0 := by
  intro i j hij
  rw [inner_smul_left, inner_smul_right, hv.2 hij, mul_zero, mul_zero]

private lemma memℓp_two_of_summable_norm_sq {c : ι → 𝕜} (hc : Summable fun i ↦ ‖c i‖ ^ 2) :
    Memℓp c 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simpa using hc

private lemma hasSum_inner_of_hasSum_smul {v : ι → E} (hv : Orthonormal 𝕜 v) {c : ι → 𝕜}
    {w : E} (hw : HasSum (fun j ↦ c j • v j) w) (i : ι) :
    ⟪v i, w⟫_𝕜 = c i := by
  classical
  have hinner : HasSum (fun j ↦ ⟪v i, c j • v j⟫_𝕜) ⟪v i, w⟫_𝕜 :=
    hw.map (innerSL 𝕜 (v i)).toAddMonoidHom (innerSL 𝕜 (v i)).continuous
  have hite : HasSum (fun j ↦ if j = i then c i else 0) (c i) := hasSum_ite_eq i (c i)
  have hfg : (fun j ↦ if j = i then c i else 0) = fun j ↦ ⟪v i, c j • v j⟫_𝕜 := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [inner_smul_right, hv.norm_eq_one j]
    · simp [hji, inner_smul_right, hv.2 (Ne.symm hji)]
  rw [hfg] at hite
  exact hinner.unique hite

private lemma mem_closure_span_of_hasSum_smul {v : ι → E} {c : ι → 𝕜} {w : E}
    (hw : HasSum (fun i ↦ c i • v i) w) :
    w ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
  refine mem_closure_of_tendsto hw (Filter.Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end PrivateOrthonormalPreHilbert

section PrivateOrthonormalHilbert

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

private lemma summable_smul_of_orthonormal {v : ι → E} (hv : Orthonormal 𝕜 v) {c : ι → 𝕜}
    (hc : Summable fun i ↦ ‖c i‖ ^ 2) :
    Summable fun i ↦ c i • v i := by
  let f : lp (fun _ : ι ↦ 𝕜) 2 := ⟨c, memℓp_two_of_summable_norm_sq hc⟩
  simpa [f, LinearIsometry.toSpanSingleton_apply] using hv.orthogonalFamily.summable_of_lp f

end PrivateOrthonormalHilbert

namespace ContinuousLinearMap

/-! ### 1. Singular Systems and Schmidt Expansion Calculus -/

/-- A singular system `(σ, v, u)` for a bounded linear operator `T : E →L[𝕜] F` between Hilbert
spaces consists of strictly positive singular values `σ : ι → ℝ`, orthonormal right singular
vectors `v : ι → E`, and orthonormal left singular vectors `u : ι → F` satisfying
`T (v i) = σ i • u i`, `T.adjoint (u i) = σ i • v i`, and the unconditional Schmidt expansion
`T x = ∑' i, (σ i * ⟪v i, x⟫_𝕜) • u i` for every `x : E`. -/
inductive IsSingularSystem {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) (σ : ι → ℝ) (v : ι → E) (u : ι → F) : Prop where
  /-- Construct a singular system from positivity, right/left orthonormality, the coupled singular
  equations, and the pointwise unconditional Schmidt series expansion. -/
  | mk (pos : ∀ i, 0 < σ i)
      (orthonormal_right : Orthonormal 𝕜 v)
      (orthonormal_left : Orthonormal 𝕜 u)
      (map_right : ∀ i, T (v i) = (σ i : 𝕜) • u i)
      (adjoint_left : ∀ i, T.adjoint (u i) = (σ i : 𝕜) • v i)
      (hasSum_apply : ∀ x : E, HasSum (fun i ↦ ((σ i : 𝕜) * ⟪v i, x⟫_𝕜) • u i) (T x))

namespace IsSingularSystem

section Projections

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {T : E →L[𝕜] F} {σ : ι → ℝ} {v : ι → E} {u : ι → F}

/-- Every singular value is strictly positive. -/
theorem pos (hS : T.IsSingularSystem σ v u) : ∀ i, 0 < σ i :=
  let ⟨h, _, _, _, _, _⟩ := hS; h

/-- The right singular vectors form an orthonormal family in `E`. -/
theorem orthonormal_right (hS : T.IsSingularSystem σ v u) : Orthonormal 𝕜 v :=
  let ⟨_, h, _, _, _, _⟩ := hS; h

/-- The left singular vectors form an orthonormal family in `F`. -/
theorem orthonormal_left (hS : T.IsSingularSystem σ v u) : Orthonormal 𝕜 u :=
  let ⟨_, _, h, _, _, _⟩ := hS; h

/-- `T` maps each right singular vector `v i` to `σ i • u i`. -/
theorem map_right (hS : T.IsSingularSystem σ v u) : ∀ i, T (v i) = (σ i : 𝕜) • u i :=
  let ⟨_, _, _, h, _, _⟩ := hS; h

/-- The Hilbert adjoint `T.adjoint` maps each left singular vector `u i` to `σ i • v i`. -/
theorem adjoint_left (hS : T.IsSingularSystem σ v u) :
    ∀ i, T.adjoint (u i) = (σ i : 𝕜) • v i :=
  let ⟨_, _, _, _, h, _⟩ := hS; h

/-- Pointwise unconditional Schmidt series representation of `T x`. -/
theorem hasSum_apply (hS : T.IsSingularSystem σ v u) :
    ∀ x : E, HasSum (fun i ↦ ((σ i : 𝕜) * ⟪v i, x⟫_𝕜) • u i) (T x) :=
  let ⟨_, _, _, _, _, h⟩ := hS; h

end Projections

end IsSingularSystem

/-- Unfolded characterization of `ContinuousLinearMap.IsSingularSystem`. -/
@[simp]
theorem isSingularSystem_iff {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) (σ : ι → ℝ) (v : ι → E) (u : ι → F) :
    T.IsSingularSystem σ v u ↔
      (∀ i, 0 < σ i) ∧ Orthonormal 𝕜 v ∧ Orthonormal 𝕜 u ∧
      (∀ i, T (v i) = (σ i : 𝕜) • u i) ∧
      (∀ i, T.adjoint (u i) = (σ i : 𝕜) • v i) ∧
      ∀ x : E, HasSum (fun i ↦ ((σ i : 𝕜) * ⟪v i, x⟫_𝕜) • u i) (T x) :=
  ⟨fun h ↦ ⟨h.pos, h.orthonormal_right, h.orthonormal_left, h.map_right, h.adjoint_left,
    h.hasSum_apply⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsSingularSystem

section General

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {T : E →L[𝕜] F} {σ : ι → ℝ} {v : ι → E} {u : ι → F}

/-- Singular values of a singular system are nonnegative. -/
theorem sigma_nonneg (hS : T.IsSingularSystem σ v u) (i : ι) : 0 ≤ σ i :=
  (hS.pos i).le

/-- Singular values of a singular system are nonzero. -/
theorem sigma_ne_zero (hS : T.IsSingularSystem σ v u) (i : ι) : σ i ≠ 0 :=
  (hS.pos i).ne'

/-- Right singular vectors are eigenvectors of the Gram operator `T.adjoint ∘L T` with
eigenvalue `(σ i) ^ 2`. -/
theorem gram_right (hS : T.IsSingularSystem σ v u) (i : ι) :
    (T.adjoint.comp T) (v i) = (((σ i) ^ 2 : ℝ) : 𝕜) • v i := by
  rw [comp_apply, hS.map_right, map_smul, hS.adjoint_left, smul_smul, sq, RCLike.ofReal_mul]

/-- Left singular vectors are eigenvectors of `T ∘L T.adjoint` with eigenvalue `(σ i) ^ 2`. -/
theorem gram_left (hS : T.IsSingularSystem σ v u) (i : ι) :
    (T.comp T.adjoint) (u i) = (((σ i) ^ 2 : ℝ) : 𝕜) • u i := by
  rw [comp_apply, hS.adjoint_left, map_smul, hS.map_right, smul_smul, sq, RCLike.ofReal_mul]

/-- The norm of `T (v i)` equals the singular value `σ i`. -/
theorem norm_apply_right (hS : T.IsSingularSystem σ v u) (i : ι) :
    ‖T (v i)‖ = σ i := by
  rw [hS.map_right, norm_smul, hS.orthonormal_left.norm_eq_one i, mul_one, RCLike.norm_ofReal,
    abs_of_pos (hS.pos i)]

/-- Every singular value is bounded above by the operator norm `‖T‖`. -/
theorem sigma_le_opNorm (hS : T.IsSingularSystem σ v u) (i : ι) :
    σ i ≤ ‖T‖ := by
  calc σ i = ‖T (v i)‖ := (hS.norm_apply_right i).symm
    _ ≤ ‖T‖ * ‖v i‖ := T.le_opNorm (v i)
    _ = ‖T‖ := by rw [hS.orthonormal_right.norm_eq_one i, mul_one]

/-- Coordinate identity `⟪u i, T x⟫_𝕜 = σ i * ⟪v i, x⟫_𝕜` along a singular system. -/
theorem inner_left_apply (hS : T.IsSingularSystem σ v u) (x : E) (i : ι) :
    ⟪u i, T x⟫_𝕜 = (σ i : 𝕜) * ⟪v i, x⟫_𝕜 := by
  calc ⟪u i, T x⟫_𝕜 = ⟪T.adjoint (u i), x⟫_𝕜 := (adjoint_inner_left T x (u i)).symm
    _ = ⟪(σ i : 𝕜) • v i, x⟫_𝕜 := by rw [hS.adjoint_left]
    _ = (σ i : 𝕜) * ⟪v i, x⟫_𝕜 := by rw [inner_smul_left, RCLike.conj_ofReal]

/-- Real Hilbert-space coordinate identity `⟪K x, u i⟫_ℝ = σ i * ⟪x, v i⟫_ℝ`. -/
theorem inner_apply_left_real {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}
    (hS : K.IsSingularSystem σ v u) (x : X) (i : ι) :
    ⟪K x, u i⟫_ℝ = σ i * ⟪x, v i⟫_ℝ := by
  rw [real_inner_comm, hS.inner_left_apply, RCLike.ofReal_real_eq_id, id_eq, real_inner_comm]

/-- Adjoint coordinate identity `⟪v i, T.adjoint y⟫_𝕜 = σ i * ⟪u i, y⟫_𝕜`. -/
theorem inner_right_adjoint (hS : T.IsSingularSystem σ v u) (y : F) (i : ι) :
    ⟪v i, T.adjoint y⟫_𝕜 = (σ i : 𝕜) * ⟪u i, y⟫_𝕜 := by
  calc ⟪v i, T.adjoint y⟫_𝕜 = ⟪T (v i), y⟫_𝕜 := adjoint_inner_right T (v i) y
    _ = ⟪(σ i : 𝕜) • u i, y⟫_𝕜 := by rw [hS.map_right]
    _ = (σ i : 𝕜) * ⟪u i, y⟫_𝕜 := by rw [inner_smul_left, RCLike.conj_ofReal]

/-- Dual unconditional Schmidt series representation of `T.adjoint y` along a singular system. -/
theorem hasSum_adjoint_apply (hS : T.IsSingularSystem σ v u) (y : F) :
    HasSum (fun i ↦ ((σ i : 𝕜) * ⟪u i, y⟫_𝕜) • v i) (T.adjoint y) := by
  have hsum_coeff : Summable fun i ↦ ‖(σ i : 𝕜) * ⟪u i, y⟫_𝕜‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
      ((summable_norm_sq_inner_right hS.orthonormal_left y).mul_left (‖T‖ ^ 2))
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hS.pos i), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hS.sigma_nonneg i) (hS.sigma_le_opNorm i) 2) (sq_nonneg _)
  obtain ⟨w, hw⟩ := summable_smul_of_orthonormal hS.orthonormal_right hsum_coeff
  suffices w = T.adjoint y by rwa [← this]
  refine ext_inner_left 𝕜 fun x ↦ ?_
  have h1 : HasSum (fun i ↦ ⟪x, ((σ i : 𝕜) * ⟪u i, y⟫_𝕜) • v i⟫_𝕜) ⟪x, w⟫_𝕜 :=
    hw.map (innerSL 𝕜 x).toAddMonoidHom (innerSL 𝕜 x).continuous
  have h2_raw : HasSum (fun i ↦ ⟪y, ((σ i : 𝕜) * ⟪v i, x⟫_𝕜) • u i⟫_𝕜) ⟪y, T x⟫_𝕜 :=
    (hS.hasSum_apply x).map (innerSL 𝕜 y).toAddMonoidHom (innerSL 𝕜 y).continuous
  have h2 :
      HasSum (fun i ↦ conj ⟪y, ((σ i : 𝕜) * ⟪v i, x⟫_𝕜) • u i⟫_𝕜) ⟪x, T.adjoint y⟫_𝕜 := by
    have hc :
        HasSum (fun i ↦ conj ⟪y, ((σ i : 𝕜) * ⟪v i, x⟫_𝕜) • u i⟫_𝕜) (conj ⟪y, T x⟫_𝕜) :=
      h2_raw.map RCLike.conjCLE.toLinearEquiv.toAddMonoidHom RCLike.conjCLE.continuous
    rwa [inner_conj_symm, ← adjoint_inner_right] at hc
  have hfg :
      (fun i ↦ conj ⟪y, ((σ i : 𝕜) * ⟪v i, x⟫_𝕜) • u i⟫_𝕜) =
        fun i ↦ ⟪x, ((σ i : 𝕜) * ⟪u i, y⟫_𝕜) • v i⟫_𝕜 := by
    ext i
    simp only [inner_smul_right, map_mul, RCLike.conj_ofReal, inner_conj_symm]
    ring
  rw [hfg] at h2
  exact h1.unique h2

/-- Symmetry of singular systems under taking the Hilbert adjoint: if `(σ, v, u)` is a singular
system for `T`, then `(σ, u, v)` is a singular system for `T.adjoint`. -/
theorem adjoint (hS : T.IsSingularSystem σ v u) :
    T.adjoint.IsSingularSystem σ u v :=
  ⟨hS.pos, hS.orthonormal_left, hS.orthonormal_right, hS.adjoint_left,
    fun i ↦ by simpa [adjoint_adjoint] using hS.map_right i, hS.hasSum_adjoint_apply⟩

/-- Reindexing a singular system along an equivalence `e : κ ≃ ι` preserves `IsSingularSystem`. -/
theorem compEquiv {κ : Type*} (hS : T.IsSingularSystem σ v u) (e : κ ≃ ι) :
    T.IsSingularSystem (σ ∘ e) (v ∘ e) (u ∘ e) :=
  ⟨fun k ↦ hS.pos (e k), hS.orthonormal_right.comp e e.injective,
    hS.orthonormal_left.comp e e.injective, fun k ↦ hS.map_right (e k),
    fun k ↦ hS.adjoint_left (e k), fun x ↦ (Equiv.hasSum_iff e).mpr (hS.hasSum_apply x)⟩

/-- A vector `x : E` belongs to `ker T` if and only if it is orthogonal to every right singular
vector `v i`. -/
theorem mem_ker_iff (hS : T.IsSingularSystem σ v u) (x : E) :
    x ∈ LinearMap.ker (T : E →ₗ[𝕜] F) ↔ ∀ i, ⟪v i, x⟫_𝕜 = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hx i
    have h0 : ⟪u i, T x⟫_𝕜 = 0 := by simp [hx]
    rw [hS.inner_left_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left (RCLike.ofReal_ne_zero.mpr (hS.sigma_ne_zero i))
  · intro hx
    have hsum := hS.hasSum_apply x
    have hfg : (fun i ↦ ((σ i : 𝕜) * ⟪v i, x⟫_𝕜) • u i) = fun _ : ι ↦ (0 : F) := by
      ext i
      simp [hx i]
    rw [hfg] at hsum
    exact hsum.unique hasSum_zero

/-- The kernel of `T` equals the orthogonal complement of the span of the right singular
vectors. -/
theorem ker_eq_orthogonal_span_right (hS : T.IsSingularSystem σ v u) :
    LinearMap.ker (T : E →ₗ[𝕜] F) = (Submodule.span 𝕜 (Set.range v))ᗮ := by
  ext x
  rw [hS.mem_ker_iff, Submodule.mem_orthogonal]
  constructor
  · intro hx y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      exact hx i
    · exact inner_zero_left x
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro r a _ ha
      rw [inner_smul_left, ha, mul_zero]
  · intro hx i
    exact hx (v i) (Submodule.subset_span ⟨i, rfl⟩)

/-- The closed linear span of the right singular vectors equals `(ker T)ᗮ`. -/
theorem topologicalClosure_span_right (hS : T.IsSingularSystem σ v u) :
    (Submodule.span 𝕜 (Set.range v)).topologicalClosure =
      (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ := by
  rw [hS.ker_eq_orthogonal_span_right, Submodule.orthogonal_orthogonal_eq_closure]

/-- The closed linear span of the left singular vectors equals `(ker T.adjoint)ᗮ`. -/
theorem topologicalClosure_span_left (hS : T.IsSingularSystem σ v u) :
    (Submodule.span 𝕜 (Set.range u)).topologicalClosure =
      (LinearMap.ker (T.adjoint : F →ₗ[𝕜] E))ᗮ :=
  hS.adjoint.topologicalClosure_span_right

/-- Unconditional Fourier expansion of the orthogonal projection of `x` onto `(ker T)ᗮ` in terms
of the right singular vectors `v`. -/
theorem hasSum_starProjection_ker_orthogonal (hS : T.IsSingularSystem σ v u) (x : E) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i)
      (((LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ.starProjection x : E)) := by
  obtain ⟨w, hw⟩ :=
    summable_smul_of_orthonormal hS.orthonormal_right
      (summable_norm_sq_inner_right hS.orthonormal_right x)
  have hw_mem : w ∈ (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ := by
    rw [← hS.topologicalClosure_span_right]
    exact mem_closure_span_of_hasSum_smul hw
  have hsub_ker : x - w ∈ LinearMap.ker (T : E →ₗ[𝕜] F) := by
    rw [hS.mem_ker_iff]
    intro i
    rw [inner_sub_right, hasSum_inner_of_hasSum_smul hS.orthonormal_right hw i, sub_self]
  have hsub_orth : x - w ∈ (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮᗮ :=
    Submodule.le_orthogonal_orthogonal _ hsub_ker
  have hproj : (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ.starProjection x = w :=
    Submodule.eq_starProjection_of_mem_orthogonal hw_mem hsub_orth
  rwa [hproj]

/-- Every element `x ∈ (ker T)ᗮ` expands unconditionally in the right singular vectors `v`. -/
theorem hasSum_of_mem_ker_orthogonal (hS : T.IsSingularSystem σ v u) {x : E}
    (hx : x ∈ (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) x := by
  simpa [Submodule.starProjection_eq_self_iff.mpr hx] using
    hS.hasSum_starProjection_ker_orthogonal x

/-- When `T` is injective, every `x : E` expands unconditionally in the right singular vectors
`v`. -/
theorem hasSum_self_of_injective (hS : T.IsSingularSystem σ v u) (hT : Function.Injective T)
    (x : E) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) x := by
  refine hS.hasSum_of_mem_ker_orthogonal ?_
  have hker : LinearMap.ker (T : E →ₗ[𝕜] F) = ⊥ := LinearMap.ker_eq_bot.mpr hT
  rw [hker, Submodule.bot_orthogonal_eq_top]
  trivial

/-- Parseval's identity on `(ker T)ᗮ`: for `x ∈ (ker T)ᗮ`, `∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2`. -/
theorem hasSum_norm_sq_of_mem_ker_orthogonal (hS : T.IsSingularSystem σ v u) {x : E}
    (hx : x ∈ (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ) :
    HasSum (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
  have hp :=
    TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero
      (pairwise_inner_smul_eq_zero hS.orthonormal_right fun i ↦ ⟪v i, x⟫_𝕜)
      (hS.hasSum_of_mem_ker_orthogonal hx)
  have hfg : (fun i ↦ ‖⟪v i, x⟫_𝕜 • v i‖ ^ 2) = fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
    ext i
    rw [norm_smul, hS.orthonormal_right.norm_eq_one i, mul_one]
  rwa [hfg] at hp

/-- Parseval identity for `‖T x‖ ^ 2` along a singular system. -/
theorem hasSum_norm_sq_apply (hS : T.IsSingularSystem σ v u) (x : E) :
    HasSum (fun i ↦ (σ i) ^ 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2) (‖T x‖ ^ 2) := by
  have hp :=
    TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero
      (pairwise_inner_smul_eq_zero hS.orthonormal_left fun i ↦ (σ i : 𝕜) * ⟪v i, x⟫_𝕜)
      (hS.hasSum_apply x)
  have hfg :
      (fun i ↦ ‖((σ i : 𝕜) * ⟪v i, x⟫_𝕜) • u i‖ ^ 2) =
        fun i ↦ (σ i) ^ 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
    ext i
    rw [norm_smul, hS.orthonormal_left.norm_eq_one i, mul_one, norm_mul, RCLike.norm_ofReal,
      abs_of_pos (hS.pos i), mul_pow]
  rwa [hfg] at hp

/-- Square-summability of the spectral residual coordinates `σ i * ⟪v i, x⟫_𝕜 - ⟪u i, y⟫_𝕜`. -/
theorem summable_norm_sq_residual (hS : T.IsSingularSystem σ v u) (x : E) (y : F) :
    Summable fun i ↦ ‖(σ i : 𝕜) * ⟪v i, x⟫_𝕜 - ⟪u i, y⟫_𝕜‖ ^ 2 := by
  have hs := summable_norm_sq_inner_right hS.orthonormal_left (T x - y)
  have hfg :
      (fun i ↦ ‖⟪u i, T x - y⟫_𝕜‖ ^ 2) =
        fun i ↦ ‖(σ i : 𝕜) * ⟪v i, x⟫_𝕜 - ⟪u i, y⟫_𝕜‖ ^ 2 := by
    ext i
    rw [inner_sub_right, hS.inner_left_apply]
  rwa [hfg] at hs

/-- Exact Parseval decomposition of the squared data residual `‖T x - y‖ ^ 2` into the spectral
series over `u` and the squared norm of the projection onto `ker T.adjoint`. -/
theorem norm_apply_sub_sq_eq (hS : T.IsSingularSystem σ v u) (x : E) (y : F) :
    ‖T x - y‖ ^ 2 =
      (∑' i, ‖(σ i : 𝕜) * ⟪v i, x⟫_𝕜 - ⟪u i, y⟫_𝕜‖ ^ 2) +
        ‖((LinearMap.ker (T.adjoint : F →ₗ[𝕜] E)).starProjection y : F)‖ ^ 2 := by
  set K : Submodule 𝕜 F := LinearMap.ker (T.adjoint : F →ₗ[𝕜] E)
  set z : F := T x - y
  have hz_proj : HasSum (fun i ↦ ⟪u i, z⟫_𝕜 • u i) (Kᗮ.starProjection z) :=
    hS.adjoint.hasSum_starProjection_ker_orthogonal z
  have hz_norm : HasSum (fun i ↦ ‖⟪u i, z⟫_𝕜‖ ^ 2) (‖Kᗮ.starProjection z‖ ^ 2) := by
    have hp :=
      TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero
        (pairwise_inner_smul_eq_zero hS.orthonormal_left fun i ↦ ⟪u i, z⟫_𝕜) hz_proj
    have hfg : (fun i ↦ ‖⟪u i, z⟫_𝕜 • u i‖ ^ 2) = fun i ↦ ‖⟪u i, z⟫_𝕜‖ ^ 2 := by
      ext i
      rw [norm_smul, hS.orthonormal_left.norm_eq_one i, mul_one]
    rwa [hfg] at hp
  have hTx_orth : T x ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw0 : T.adjoint w = 0 := LinearMap.mem_ker.mp hw
    rw [← adjoint_inner_left, hw0, inner_zero_left]
  have hK_Tx : K.starProjection (T x) = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem K)
      (by simpa only [sub_zero] using hTx_orth)
  have hK_z : ‖K.starProjection z‖ = ‖K.starProjection y‖ := by
    rw [map_sub, hK_Tx, zero_sub, norm_neg]
  have hcoord (i : ι) : ⟪u i, z⟫_𝕜 = (σ i : 𝕜) * ⟪v i, x⟫_𝕜 - ⟪u i, y⟫_𝕜 := by
    rw [inner_sub_right, hS.inner_left_apply]
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection z K, add_comm, ← hz_norm.tsum_eq, hK_z]
  simp_rw [hcoord]
  rfl

/-! ### Compactness consequences for singular values -/

/-- For a compact operator `T`, only finitely many singular values satisfy `ε ≤ σ i` for any
`ε > 0`. -/
theorem finite_le_sigma (hS : T.IsSingularSystem σ v u) (hTc : IsCompactOperator T) {ε : ℝ}
    (hε : 0 < ε) :
    {i : ι | ε ≤ σ i}.Finite := by
  have h := hS.orthonormal_right.finite_setOf_le_norm_apply hTc hε
  simpa only [hS.norm_apply_right] using h

/-- For a compact operator `T`, the singular values tend to `0` along the cofinite filter. -/
theorem tendsto_sigma_cofinite (hS : T.IsSingularSystem σ v u) (hTc : IsCompactOperator T) :
    Filter.Tendsto σ Filter.cofinite (nhds 0) := by
  have h := hS.orthonormal_right.tendsto_norm_apply_cofinite hTc
  simpa only [hS.norm_apply_right] using h

/-- The index type `ι` of any singular system of a compact operator is countable. -/
theorem countable_of_isCompactOperator (hS : T.IsSingularSystem σ v u)
    (hTc : IsCompactOperator T) :
    Countable ι := by
  rw [← Set.countable_univ_iff]
  have huniv : (Set.univ : Set ι) = ⋃ n : ℕ, {i : ι | 1 / ((n : ℝ) + 1) ≤ σ i} := by
    ext i
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hS.pos i)
    exact ⟨n, hn.le⟩
  rw [huniv]
  exact Set.countable_iUnion fun n ↦ (hS.finite_le_sigma hTc (by positivity)).countable

/-! ### 3. Picard's Solvability Criterion -/

/-- The candidate minimum-norm solution `∑' i, (⟪u i, y⟫_𝕜 / σ i) • v i` synthesized in `E` via
the orthonormal right singular family of `hS` (and equal to `0` when the coefficient family is
not square-summable). -/
def picardSolution (hS : T.IsSingularSystem σ v u) (y : F) : E :=
  @dite E (Summable fun i ↦ ‖⟪u i, y⟫_𝕜 / (σ i : 𝕜)‖ ^ 2) (Classical.propDecidable _)
    (fun hs ↦ hS.orthonormal_right.orthogonalFamily.linearIsometry
      ⟨fun i ↦ ⟪u i, y⟫_𝕜 / (σ i : 𝕜), memℓp_two_of_summable_norm_sq hs⟩)
    (fun _ ↦ 0)

/-- Explicit series formula for `ContinuousLinearMap.IsSingularSystem.picardSolution`. -/
theorem picardSolution_def (hS : T.IsSingularSystem σ v u) (y : F) :
    hS.picardSolution y = ∑' i, (⟪u i, y⟫_𝕜 / (σ i : 𝕜)) • v i := by
  by_cases hs : Summable fun i ↦ ‖⟪u i, y⟫_𝕜 / (σ i : 𝕜)‖ ^ 2
  · rw [picardSolution, dite_eq_left_of_eq_true (eq_true hs),
      OrthogonalFamily.linearIsometry_apply]
    rfl
  · have hnot : ¬ Summable fun i ↦ (⟪u i, y⟫_𝕜 / (σ i : 𝕜)) • v i := by
      intro hsum
      have hsq : Summable fun i ↦ ‖(⟪u i, y⟫_𝕜 / (σ i : 𝕜)) • v i‖ ^ 2 :=
        (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero
          (pairwise_inner_smul_eq_zero hS.orthonormal_right fun i ↦ ⟪u i, y⟫_𝕜 / (σ i : 𝕜))
          hsum.hasSum).summable
      refine hs ?_
      have hfg :
          (fun i ↦ ‖(⟪u i, y⟫_𝕜 / (σ i : 𝕜)) • v i‖ ^ 2) =
            fun i ↦ ‖⟪u i, y⟫_𝕜 / (σ i : 𝕜)‖ ^ 2 := by
        ext i
        rw [norm_smul, hS.orthonormal_right.norm_eq_one i, mul_one]
      rwa [hfg] at hsq
    rw [picardSolution, dite_eq_right_of_eq_false (eq_false hs),
      tsum_eq_zero_of_not_summable hnot]

/-- Under Picard's series condition, the series defining `hS.picardSolution y` converges
unconditionally to `hS.picardSolution y`. -/
theorem hasSum_picardSolution (hS : T.IsSingularSystem σ v u) {y : F}
    (hsum : Summable fun i ↦ ‖⟪u i, y⟫_𝕜‖ ^ 2 / (σ i) ^ 2) :
    HasSum (fun i ↦ (⟪u i, y⟫_𝕜 / (σ i : 𝕜)) • v i) (hS.picardSolution y) := by
  have hcoeff : Summable fun i ↦ ‖⟪u i, y⟫_𝕜 / (σ i : 𝕜)‖ ^ 2 := by
    have hfg :
        (fun i ↦ ‖⟪u i, y⟫_𝕜‖ ^ 2 / (σ i) ^ 2) =
          fun i ↦ ‖⟪u i, y⟫_𝕜 / (σ i : 𝕜)‖ ^ 2 := by
      ext i
      rw [norm_div, RCLike.norm_ofReal, div_pow, sq_abs]
    rwa [hfg] at hsum
  rw [hS.picardSolution_def]
  exact (summable_smul_of_orthonormal hS.orthonormal_right hcoeff).hasSum

/-- The Picard candidate `hS.picardSolution y` always lies in `(ker T)ᗮ`. -/
theorem picardSolution_mem_ker_orthogonal (hS : T.IsSingularSystem σ v u) (y : F) :
    hS.picardSolution y ∈ (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ := by
  rw [hS.picardSolution_def]
  by_cases hs : Summable fun i ↦ (⟪u i, y⟫_𝕜 / (σ i : 𝕜)) • v i
  · rw [← hS.topologicalClosure_span_right]
    exact mem_closure_span_of_hasSum_smul hs.hasSum
  · rw [tsum_eq_zero_of_not_summable hs]
    exact Submodule.zero_mem _

/-- When `y ∈ (ker T.adjoint)ᗮ` satisfies Picard's series condition, `hS.picardSolution y` solves
`T x = y`. -/
theorem apply_picardSolution (hS : T.IsSingularSystem σ v u) {y : F}
    (hy : y ∈ (LinearMap.ker (T.adjoint : F →ₗ[𝕜] E))ᗮ)
    (hsum : Summable fun i ↦ ‖⟪u i, y⟫_𝕜‖ ^ 2 / (σ i) ^ 2) :
    T (hS.picardSolution y) = y := by
  have h1 :
      HasSum (fun i ↦ T ((⟪u i, y⟫_𝕜 / (σ i : 𝕜)) • v i)) (T (hS.picardSolution y)) :=
    (hS.hasSum_picardSolution hsum).map T.toAddMonoidHom T.continuous
  have h2 := hS.adjoint.hasSum_of_mem_ker_orthogonal hy
  have hfg :
      (fun i ↦ ⟪u i, y⟫_𝕜 • u i) = fun i ↦ T ((⟪u i, y⟫_𝕜 / (σ i : 𝕜)) • v i) := by
    ext i
    have hσ : (σ i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hS.sigma_ne_zero i)
    rw [map_smul, hS.map_right, smul_smul, div_mul_cancel₀ _ hσ]
  rw [hfg] at h2
  exact h1.unique h2

/-- **Picard's solvability criterion**: the first-kind equation `T x = y` is solvable in `E` if
and only if `y ∈ (ker T.adjoint)ᗮ` and `∑' i, ‖⟪u i, y⟫_𝕜‖ ^ 2 / (σ i) ^ 2` converges. -/
theorem solvable_iff_picard (hS : T.IsSingularSystem σ v u) (y : F) :
    (∃ x : E, T x = y) ↔
      y ∈ (LinearMap.ker (T.adjoint : F →ₗ[𝕜] E))ᗮ ∧
        Summable (fun i ↦ ‖⟪u i, y⟫_𝕜‖ ^ 2 / (σ i) ^ 2) := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Submodule.mem_orthogonal]
      intro w hw
      have hw0 : T.adjoint w = 0 := LinearMap.mem_ker.mp hw
      rw [← adjoint_inner_left, hw0, inner_zero_left]
    · have hs := summable_norm_sq_inner_right hS.orthonormal_right x
      have hfg :
          (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) = fun i ↦ ‖⟪u i, T x⟫_𝕜‖ ^ 2 / (σ i) ^ 2 := by
        ext i
        have hσ : (σ i) ^ 2 ≠ 0 := pow_ne_zero 2 (hS.sigma_ne_zero i)
        rw [hS.inner_left_apply, norm_mul, RCLike.norm_ofReal, abs_of_pos (hS.pos i), mul_pow,
          mul_div_cancel_left₀ _ hσ]
      rwa [hfg] at hs
  · rintro ⟨hy, hsum⟩
    exact ⟨hS.picardSolution y, hS.apply_picardSolution hy hsum⟩

/-- Evaluating `hS.picardSolution` on an exact image `T x` recovers the orthogonal projection of
`x` onto `(ker T)ᗮ`. -/
theorem picardSolution_apply_eq_starProjection (hS : T.IsSingularSystem σ v u) (x : E) :
    hS.picardSolution (T x) = (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ.starProjection x := by
  have hproj := hS.hasSum_starProjection_ker_orthogonal x
  rw [hS.picardSolution_def, ← hproj.tsum_eq]
  congr 1 with i
  have hσ : (σ i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hS.sigma_ne_zero i)
  rw [hS.inner_left_apply, mul_div_cancel_left₀ _ hσ]

/-- Minimum-norm property of `hS.picardSolution`: if `T x = y`, then
`‖hS.picardSolution y‖ ≤ ‖x‖`. -/
theorem norm_picardSolution_le (hS : T.IsSingularSystem σ v u) {x : E} {y : F}
    (hxy : T x = y) :
    ‖hS.picardSolution y‖ ≤ ‖x‖ := by
  subst hxy
  rw [hS.picardSolution_apply_eq_starProjection]
  exact Submodule.norm_starProjection_apply_le (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ x

/-- Uniqueness via `hS.picardSolution` when `T` is injective: if `T x = y`, then
`x = hS.picardSolution y`. -/
theorem eq_picardSolution_of_injective (hS : T.IsSingularSystem σ v u)
    (hT : Function.Injective T) {x : E} {y : F} (hxy : T x = y) :
    x = hS.picardSolution y := by
  subst hxy
  rw [hS.picardSolution_apply_eq_starProjection]
  have hx : x ∈ (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ := by
    rw [LinearMap.ker_eq_bot.mpr hT, Submodule.bot_orthogonal_eq_top]
    trivial
  exact (Submodule.starProjection_eq_self_iff.mpr hx).symm

/-! ### 4. Linear Spectral Filter Regularization -/

private lemma summable_norm_sq_spectralFilter (hS : T.IsSingularSystem σ v u) (q : ℝ → ℝ)
    (c : ℝ) (hc : ∀ i, |q (σ i)| ≤ c * σ i) (y : F) :
    Summable fun i ↦ ‖((q (σ i) / σ i : ℝ) : 𝕜) * ⟪u i, y⟫_𝕜‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    ((summable_norm_sq_inner_right hS.orthonormal_left y).mul_left (c ^ 2))
  have hdiv : |q (σ i) / σ i| ≤ c := by
    rw [abs_div, abs_of_pos (hS.pos i), div_le_iff₀ (hS.pos i)]
    exact hc i
  rw [norm_mul, RCLike.norm_ofReal, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hdiv 2) (sq_nonneg _)

private lemma tsum_norm_sq_inner_left_le (hS : T.IsSingularSystem σ v u) (y : F) :
    (∑' i, ‖⟪u i, y⟫_𝕜‖ ^ 2) ≤ ‖y‖ ^ 2 := by
  set K : Submodule 𝕜 F := LinearMap.ker (T.adjoint : F →ₗ[𝕜] E)
  have hproj := hS.adjoint.hasSum_starProjection_ker_orthogonal y
  have hnorm : HasSum (fun i ↦ ‖⟪u i, y⟫_𝕜‖ ^ 2) (‖Kᗮ.starProjection y‖ ^ 2) := by
    have hp :=
      TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero
        (pairwise_inner_smul_eq_zero hS.orthonormal_left fun i ↦ ⟪u i, y⟫_𝕜) hproj
    have hfg : (fun i ↦ ‖⟪u i, y⟫_𝕜 • u i‖ ^ 2) = fun i ↦ ‖⟪u i, y⟫_𝕜‖ ^ 2 := by
      ext i
      rw [norm_smul, hS.orthonormal_left.norm_eq_one i, mul_one]
    rwa [hfg] at hp
  rw [hnorm.tsum_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le Kᗮ y) 2

/-- The bounded linear spectral filter regularization operator `R_q : F →L[𝕜] E` given by
`R_q y = ∑' i, ((q (σ i) / σ i) * ⟪u i, y⟫_𝕜) • v i` for a filter `q : ℝ → ℝ` satisfying the
stability bound `|q (σ i)| ≤ c * σ i` (`0 ≤ c`). -/
def spectralFilterOp (hS : T.IsSingularSystem σ v u) (q : ℝ → ℝ) (c : ℝ) (hc₀ : 0 ≤ c)
    (hc : ∀ i, |q (σ i)| ≤ c * σ i) : F →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ∑' i, (((q (σ i) / σ i : ℝ) : 𝕜) * ⟪u i, y⟫_𝕜) • v i
      map_add' := fun y₁ y₂ ↦ by
        have hs₁ := summable_smul_of_orthonormal hS.orthonormal_right
          (summable_norm_sq_spectralFilter hS q c hc y₁)
        have hs₂ := summable_smul_of_orthonormal hS.orthonormal_right
          (summable_norm_sq_spectralFilter hS q c hc y₂)
        rw [← hs₁.tsum_add hs₂]
        congr 1 with i
        rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun r y ↦ by
        have hs := summable_smul_of_orthonormal hS.orthonormal_right
          (summable_norm_sq_spectralFilter hS q c hc y)
        simp only [RingHom.id_apply]
        rw [← hs.tsum_const_smul r]
        congr 1 with i
        rw [inner_smul_right, smul_smul, mul_left_comm] }
    c
    (fun y ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hs := summable_smul_of_orthonormal hS.orthonormal_right
        (summable_norm_sq_spectralFilter hS q c hc y)
      have hp :=
        TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero
          (pairwise_inner_smul_eq_zero hS.orthonormal_right
            fun i ↦ ((q (σ i) / σ i : ℝ) : 𝕜) * ⟪u i, y⟫_𝕜)
          hs.hasSum
      have hsq :
          ‖∑' i, (((q (σ i) / σ i : ℝ) : 𝕜) * ⟪u i, y⟫_𝕜) • v i‖ ^ 2 ≤ (c * ‖y‖) ^ 2 := by
        rw [← hp.tsum_eq]
        have hterm (i : ι) :
            ‖(((q (σ i) / σ i : ℝ) : 𝕜) * ⟪u i, y⟫_𝕜) • v i‖ ^ 2 ≤
              c ^ 2 * ‖⟪u i, y⟫_𝕜‖ ^ 2 := by
          have hdiv : |q (σ i) / σ i| ≤ c := by
            rw [abs_div, abs_of_pos (hS.pos i), div_le_iff₀ (hS.pos i)]
            exact hc i
          rw [norm_smul, hS.orthonormal_right.norm_eq_one i, mul_one, norm_mul,
            RCLike.norm_ofReal, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hdiv 2) (sq_nonneg _)
        calc (∑' i, ‖(((q (σ i) / σ i : ℝ) : 𝕜) * ⟪u i, y⟫_𝕜) • v i‖ ^ 2)
            ≤ ∑' i, c ^ 2 * ‖⟪u i, y⟫_𝕜‖ ^ 2 :=
              Summable.tsum_le_tsum hterm hp.summable
                ((summable_norm_sq_inner_right hS.orthonormal_left y).mul_left (c ^ 2))
          _ = c ^ 2 * ∑' i, ‖⟪u i, y⟫_𝕜‖ ^ 2 := tsum_mul_left
          _ ≤ c ^ 2 * ‖y‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (tsum_norm_sq_inner_left_le hS y) (sq_nonneg c)
          _ = (c * ‖y‖) ^ 2 := (mul_pow c ‖y‖ 2).symm
      rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg (mul_nonneg hc₀ (norm_nonneg y)),
        ← sq_le_sq]
      exact hsq)

@[simp]
theorem spectralFilterOp_apply (hS : T.IsSingularSystem σ v u) (q : ℝ → ℝ) (c : ℝ)
    (hc₀ : 0 ≤ c) (hc : ∀ i, |q (σ i)| ≤ c * σ i) (y : F) :
    hS.spectralFilterOp q c hc₀ hc y =
      ∑' i, (((q (σ i) / σ i : ℝ) : 𝕜) * ⟪u i, y⟫_𝕜) • v i := by
  rfl

/-- Unconditional convergence of the spectral filter series to
`hS.spectralFilterOp q c hc₀ hc y`. -/
theorem hasSum_spectralFilterOp (hS : T.IsSingularSystem σ v u) (q : ℝ → ℝ) (c : ℝ)
    (hc₀ : 0 ≤ c) (hc : ∀ i, |q (σ i)| ≤ c * σ i) (y : F) :
    HasSum (fun i ↦ (((q (σ i) / σ i : ℝ) : 𝕜) * ⟪u i, y⟫_𝕜) • v i)
      (hS.spectralFilterOp q c hc₀ hc y) := by
  rw [spectralFilterOp_apply]
  exact (summable_smul_of_orthonormal hS.orthonormal_right
    (summable_norm_sq_spectralFilter hS q c hc y)).hasSum

/-- Operator-norm bound `‖hS.spectralFilterOp q c hc₀ hc‖ ≤ c`. -/
theorem norm_spectralFilterOp_le (hS : T.IsSingularSystem σ v u) (q : ℝ → ℝ) (c : ℝ)
    (hc₀ : 0 ≤ c) (hc : ∀ i, |q (σ i)| ≤ c * σ i) :
    ‖hS.spectralFilterOp q c hc₀ hc‖ ≤ c :=
  LinearMap.mkContinuous_norm_le _ hc₀ _

/-- Exact spectral action of `hS.spectralFilterOp` on `T x`:
`R_q (T x) = ∑' i, (q (σ i) * ⟪v i, x⟫_𝕜) • v i`. -/
theorem hasSum_spectralFilterOp_apply_self (hS : T.IsSingularSystem σ v u) (q : ℝ → ℝ) (c : ℝ)
    (hc₀ : 0 ≤ c) (hc : ∀ i, |q (σ i)| ≤ c * σ i) (x : E) :
    HasSum (fun i ↦ ((q (σ i) : 𝕜) * ⟪v i, x⟫_𝕜) • v i)
      (hS.spectralFilterOp q c hc₀ hc (T x)) := by
  have hs := hS.hasSum_spectralFilterOp q c hc₀ hc (T x)
  have hfg :
      (fun i ↦ (((q (σ i) / σ i : ℝ) : 𝕜) * ⟪u i, T x⟫_𝕜) • v i) =
        fun i ↦ ((q (σ i) : 𝕜) * ⟪v i, x⟫_𝕜) • v i := by
    ext i
    have hσ : σ i ≠ 0 := hS.sigma_ne_zero i
    rw [hS.inner_left_apply, ← mul_assoc, ← RCLike.ofReal_mul, div_mul_cancel₀ _ hσ]
  rwa [hfg] at hs

/-- Pointwise strong convergence `R_α (T x) → (ker T)ᗮ.starProjection x` as `α → 0⁺` for any
uniformly bounded family of spectral filters (`|q α (σ i)| ≤ M`) converging pointwise to `1` at
every singular value `σ i`. -/
theorem tendsto_spectralFilterOp_apply_starProjection_of_le (hS : T.IsSingularSystem σ v u)
    (q : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (hc₀ : ∀ α > 0, 0 ≤ c α)
    (hc : ∀ α > 0, ∀ i, |q α (σ i)| ≤ c α * σ i) {M : ℝ}
    (hbdd : ∀ α > 0, ∀ i, |q α (σ i)| ≤ M)
    (hlim : ∀ i, Filter.Tendsto (fun α ↦ q α (σ i)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (x : E) :
    Filter.Tendsto
      (fun α ↦ if hα : 0 < α then hS.spectralFilterOp (q α) (c α) (hc₀ α hα) (hc α hα) (T x)
        else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ.starProjection x)) := by
  set P : E := (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ.starProjection x
  set B : ℝ := max M 0 + 1
  have hsum_x := summable_norm_sq_inner_right hS.orthonormal_right x
  have hdom :
      Filter.Tendsto
        (fun α : ℝ ↦ ∑' i, (q α (σ i) - 1) ^ 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht :=
      tendsto_tsum_of_dominated_convergence (𝓕 := nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (f := fun (α : ℝ) (i : ι) ↦ (q α (σ i) - 1) ^ 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2)
        (g := fun _ : ι ↦ (0 : ℝ))
        (hsum_x.mul_left (B ^ 2)) (fun i ↦ ?_) ?_
    · simpa only [tsum_zero] using ht
    · have hsub : Filter.Tendsto (fun α ↦ (q α (σ i) - 1) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using ((hlim i).sub_const (1 : ℝ)).pow 2
      simpa using hsub.mul_const (‖⟪v i, x⟫_𝕜‖ ^ 2)
    · filter_upwards [self_mem_nhdsWithin] with α hα i
      have hα_pos : 0 < α := hα
      have hqi : |q α (σ i) - 1| ≤ B := by
        have h1 : |q α (σ i) - 1| ≤ |q α (σ i)| + 1 := by
          simpa using norm_sub_le (q α (σ i)) (1 : ℝ)
        have h2 : |q α (σ i)| ≤ max M 0 := (hbdd α hα_pos i).trans (le_max_left M 0)
        linarith
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hqi 2) (sq_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt :
      Filter.Tendsto
        (fun α : ℝ ↦ Real.sqrt (∑' i, (q α (σ i) - 1) ^ 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hdom
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα_pos : 0 < α := hα
  rw [dite_eq_left_of_eq_true (eq_true hα_pos)]
  have hR := hS.hasSum_spectralFilterOp_apply_self (q α) (c α) (hc₀ α hα_pos) (hc α hα_pos) x
  have hP := hS.hasSum_starProjection_ker_orthogonal x
  have hdiff :
      HasSum (fun i ↦ (((q α (σ i) - 1 : ℝ) : 𝕜) * ⟪v i, x⟫_𝕜) • v i)
        (hS.spectralFilterOp (q α) (c α) (hc₀ α hα_pos) (hc α hα_pos) (T x) - P) := by
    have hsub := hR.sub hP
    have hfg :
        (fun i ↦ ((q α (σ i) : 𝕜) * ⟪v i, x⟫_𝕜) • v i - ⟪v i, x⟫_𝕜 • v i) =
          fun i ↦ (((q α (σ i) - 1 : ℝ) : 𝕜) * ⟪v i, x⟫_𝕜) • v i := by
      ext i
      rw [← sub_smul, RCLike.ofReal_sub, RCLike.ofReal_one, sub_mul, one_mul]
    rwa [hfg] at hsub
  have hnorm_sq :=
    TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero
      (pairwise_inner_smul_eq_zero hS.orthonormal_right
        fun i ↦ ((q α (σ i) - 1 : ℝ) : 𝕜) * ⟪v i, x⟫_𝕜)
      hdiff
  have htsum :
      (∑' i, (q α (σ i) - 1) ^ 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2) =
        ‖hS.spectralFilterOp (q α) (c α) (hc₀ α hα_pos) (hc α hα_pos) (T x) - P‖ ^ 2 := by
    rw [← hnorm_sq.tsum_eq]
    congr 1 with i
    rw [norm_smul, hS.orthonormal_right.norm_eq_one i, mul_one, norm_mul, RCLike.norm_ofReal,
      mul_pow, sq_abs]
  rw [htsum, Real.sqrt_sq (norm_nonneg _)]

/-- Pointwise strong convergence `R_α (T x) → (ker T)ᗮ.starProjection x` as `α → 0⁺` under the
standard filter bound `|q α (σ i)| ≤ 1`. -/
theorem tendsto_spectralFilterOp_apply_starProjection (hS : T.IsSingularSystem σ v u)
    (q : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (hc₀ : ∀ α > 0, 0 ≤ c α)
    (hc : ∀ α > 0, ∀ i, |q α (σ i)| ≤ c α * σ i)
    (hbdd : ∀ α > 0, ∀ i, |q α (σ i)| ≤ 1)
    (hlim : ∀ i, Filter.Tendsto (fun α ↦ q α (σ i)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (x : E) :
    Filter.Tendsto
      (fun α ↦ if hα : 0 < α then hS.spectralFilterOp (q α) (c α) (hc₀ α hα) (hc α hα) (T x)
        else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ.starProjection x)) :=
  hS.tendsto_spectralFilterOp_apply_starProjection_of_le q c hc₀ hc hbdd hlim x

/-- Pointwise strong convergence `R_α (T x) → x` as `α → 0⁺` for `x ∈ (ker T)ᗮ`. -/
theorem tendsto_spectralFilterOp_apply_of_mem_ker_orthogonal (hS : T.IsSingularSystem σ v u)
    (q : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (hc₀ : ∀ α > 0, 0 ≤ c α)
    (hc : ∀ α > 0, ∀ i, |q α (σ i)| ≤ c α * σ i)
    (hbdd : ∀ α > 0, ∀ i, |q α (σ i)| ≤ 1)
    (hlim : ∀ i, Filter.Tendsto (fun α ↦ q α (σ i)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    {x : E} (hx : x ∈ (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ) :
    Filter.Tendsto
      (fun α ↦ if hα : 0 < α then hS.spectralFilterOp (q α) (c α) (hc₀ α hα) (hc α hα) (T x)
        else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
  simpa [Submodule.starProjection_eq_self_iff.mpr hx] using
    hS.tendsto_spectralFilterOp_apply_starProjection q c hc₀ hc hbdd hlim x

/-- Pointwise strong convergence `R_α (T x) → x` as `α → 0⁺` for every `x : E` when `T` is
injective. -/
theorem tendsto_spectralFilterOp_apply_of_injective (hS : T.IsSingularSystem σ v u)
    (hT : Function.Injective T) (q : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (hc₀ : ∀ α > 0, 0 ≤ c α)
    (hc : ∀ α > 0, ∀ i, |q α (σ i)| ≤ c α * σ i)
    (hbdd : ∀ α > 0, ∀ i, |q α (σ i)| ≤ 1)
    (hlim : ∀ i, Filter.Tendsto (fun α ↦ q α (σ i)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (x : E) :
    Filter.Tendsto
      (fun α ↦ if hα : 0 < α then hS.spectralFilterOp (q α) (c α) (hc₀ α hα) (hc α hα) (T x)
        else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
  have hx : x ∈ (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ := by
    rw [LinearMap.ker_eq_bot.mpr hT, Submodule.bot_orthogonal_eq_top]
    trivial
  exact hS.tendsto_spectralFilterOp_apply_of_mem_ker_orthogonal q c hc₀ hc hbdd hlim hx

/-- Noisy-data regularization convergence: if `x ∈ (ker T)ᗮ`, `‖y α - T x‖ ≤ δ α` for `α > 0`,
and the amplified noise bound `c α * δ α` tends to `0` as `α → 0⁺`, then `R_α (y α) → x`. -/
theorem tendsto_spectralFilterOp_noisy_of_mem_ker_orthogonal (hS : T.IsSingularSystem σ v u)
    (q : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (hc₀ : ∀ α > 0, 0 ≤ c α)
    (hc : ∀ α > 0, ∀ i, |q α (σ i)| ≤ c α * σ i)
    (hbdd : ∀ α > 0, ∀ i, |q α (σ i)| ≤ 1)
    (hlim : ∀ i, Filter.Tendsto (fun α ↦ q α (σ i)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    {x : E} (hx : x ∈ (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ)
    {y : ℝ → F} {δ : ℝ → ℝ} (hy : ∀ α > 0, ‖y α - T x‖ ≤ δ α)
    (hnoise : Filter.Tendsto (fun α ↦ c α * δ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Filter.Tendsto
      (fun α ↦ if hα : 0 < α then hS.spectralFilterOp (q α) (c α) (hc₀ α hα) (hc α hα) (y α)
        else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
  have hbias :=
    hS.tendsto_spectralFilterOp_apply_of_mem_ker_orthogonal q c hc₀ hc hbdd hlim hx
  rw [tendsto_iff_norm_sub_tendsto_zero] at hbias ⊢
  refine squeeze_zero_norm' ?_ (by simpa only [add_zero] using hbias.add hnoise)
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα_pos : 0 < α := hα
  rw [dite_eq_left_of_eq_true (eq_true hα_pos), dite_eq_left_of_eq_true (eq_true hα_pos),
    Real.norm_of_nonneg (norm_nonneg _)]
  set R := hS.spectralFilterOp (q α) (c α) (hc₀ α hα_pos) (hc α hα_pos)
  have hsplit : R (y α) - x = (R (T x) - x) + R (y α - T x) := by
    rw [map_sub]
    abel
  calc ‖R (y α) - x‖ ≤ ‖R (T x) - x‖ + ‖R (y α - T x)‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ ≤ ‖R (T x) - x‖ + ‖R‖ * ‖y α - T x‖ :=
        add_le_add le_rfl (R.le_opNorm _)
    _ ≤ ‖R (T x) - x‖ + c α * ‖y α - T x‖ :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (hS.norm_spectralFilterOp_le (q α) (c α) (hc₀ α hα_pos)
            (hc α hα_pos)) (norm_nonneg _))
    _ ≤ ‖R (T x) - x‖ + c α * δ α :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hy α hα_pos) (hc₀ α hα_pos))

end General

end IsSingularSystem

/-! ### 5. Concrete `ℓ²` Diagonal Singular System and Picard Sharpness Witness -/

private lemma orthonormal_lp_single_real (ι : Type*) [DecidableEq ι] :
    Orthonormal ℝ (fun i : ι ↦ (lp.single 2 i (1 : ℝ) : ℓ^2(ι, ℝ))) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp
  · intro i j hij
    dsimp only
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hij, inner_zero_right]

private lemma adjoint_diagonalCLM_real {ι : Type*} (d : ℓ^∞(ι, ℝ)) :
    (lp.diagonalCLM (p := 2) d).adjoint = lp.diagonalCLM (p := 2) d := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  rw [adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1 with i
  simp only [lp.diagonalCLM_apply, RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- A bounded strictly positive real sequence `d : ℓ^∞(ι, ℝ)` induces a canonical singular system
`(fun i ↦ d i, fun i ↦ lp.single 2 i 1, fun i ↦ lp.single 2 i 1)` for the diagonal operator
`lp.diagonalCLM (p := 2) d` on `ℓ^2(ι, ℝ)`. -/
theorem isSingularSystem_diagonalCLM {ι : Type*} [DecidableEq ι] (d : ℓ^∞(ι, ℝ))
    (hd : ∀ i, 0 < d i) :
    (lp.diagonalCLM (p := 2) d).IsSingularSystem (fun i ↦ d i)
      (fun i ↦ lp.single 2 i 1) (fun i ↦ lp.single 2 i 1) :=
  ⟨hd, orthonormal_lp_single_real ι, orthonormal_lp_single_real ι,
    fun i ↦ by
      rw [lp.diagonalCLM_single, RCLike.ofReal_real_eq_id, id_eq, mul_one, ← lp.single_smul,
        smul_eq_mul, mul_one],
    fun i ↦ by
      rw [adjoint_diagonalCLM_real, lp.diagonalCLM_single, RCLike.ofReal_real_eq_id, id_eq,
        mul_one, ← lp.single_smul, smul_eq_mul, mul_one],
    fun x ↦ by
      rw [HasSum, SummationFilter.unconditional_filter]
      have htend := lp.tendsto_diagonalTruncation_apply (by simp : (2 : ℝ≥0∞) ≠ ∞) d x
      refine htend.congr fun s ↦ ?_
      rw [lp.diagonalTruncation_apply_eq_sum_single]
      congr 1 with i
      rw [lp.inner_single_left, RCLike.inner_apply, RCLike.conj_to_real, mul_one,
        RCLike.ofReal_real_eq_id, id_eq]⟩

/-- **Sharpness of Picard's criterion on `(ker T.adjoint)ᗮ`**: on `ℓ^2(ℕ, ℝ)`, the compact
injective diagonal operator `T = lp.diagonalCLM d` with singular values `d n = 1 / (n + 1)` has
`(ker T.adjoint)ᗮ = ⊤`, yet `y_n = 1 / (n + 1)` in `ℓ^2(ℕ, ℝ)` fails Picard's summability
condition `∑' n, ‖⟪u n, y⟫_ℝ‖ ^ 2 / (d n) ^ 2 < ∞` and therefore admits no solution `T x = y`. -/
theorem exists_mem_ker_orthogonal_not_solvable_diagonalCLM :
    ∃ (d : ℓ^∞(ℕ, ℝ)) (y : ℓ^2(ℕ, ℝ)),
      (∀ n, d n = 1 / ((n : ℝ) + 1)) ∧
      IsCompactOperator (lp.diagonalCLM (p := 2) d) ∧
      Function.Injective (lp.diagonalCLM (p := 2) d) ∧
      y ∈ (LinearMap.ker
        ((lp.diagonalCLM (p := 2) d).adjoint : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)))ᗮ ∧
      ¬ Summable (fun n ↦ ‖⟪(lp.single 2 n (1 : ℝ) : ℓ^2(ℕ, ℝ)), y⟫_ℝ‖ ^ 2 / (d n) ^ 2) ∧
      ¬ ∃ x : ℓ^2(ℕ, ℝ), lp.diagonalCLM (p := 2) d x = y := by
  have hc : Antitone (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) := by
    intro m n hmn
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  let d : ℓ^∞(ℕ, ℝ) := lp.ofAntitone ℝ hc
  have hd_eq (n : ℕ) : d n = 1 / ((n : ℝ) + 1) := by
    simp [d, lp.ofAntitone_apply, one_div]
  have hd_pos (n : ℕ) : 0 < d n := by
    rw [hd_eq]
    positivity
  have hy_mem : Memℓp (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    have hs : Summable fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2) := by
      simp [one_div, Real.summable_nat_pow_inv.mpr one_lt_two]
    have hs_shift : Summable fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ 2) :=
      hs.comp_injective Nat.succ_injective
    have hfg :
        (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) =
          fun n : ℕ ↦ ‖1 / ((n : ℝ) + 1)‖ ^ (2 : ℝ≥0∞).toReal := by
      ext n
      simp [Nat.cast_add]
    rwa [hfg] at hs_shift
  let y : ℓ^2(ℕ, ℝ) := ⟨fun n ↦ 1 / ((n : ℝ) + 1), hy_mem⟩
  have hS := isSingularSystem_diagonalCLM d hd_pos
  have hcomp : IsCompactOperator (lp.diagonalCLM (p := 2) d) := by
    refine lp.isCompactOperator_diagonalCLM d ?_
    rw [Nat.cofinite_eq_atTop]
    have ht : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ht.congr fun n ↦ ?_
    rw [hd_eq, Real.norm_of_nonneg (by positivity)]
  have hinj : Function.Injective (lp.diagonalCLM (p := 2) d) := by
    intro x₁ x₂ h12
    ext n
    have hn := congr_arg (fun z : ℓ^2(ℕ, ℝ) ↦ z n) h12
    simp only [lp.diagonalCLM_apply] at hn
    exact mul_left_cancel₀ (hd_pos n).ne' hn
  have hy_orth :
      y ∈ (LinearMap.ker
        ((lp.diagonalCLM (p := 2) d).adjoint : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)))ᗮ := by
    rw [adjoint_diagonalCLM_real, LinearMap.ker_eq_bot.mpr hinj, Submodule.bot_orthogonal_eq_top]
    trivial
  have hnot_sum :
      ¬ Summable (fun n ↦ ‖⟪(lp.single 2 n (1 : ℝ) : ℓ^2(ℕ, ℝ)), y⟫_ℝ‖ ^ 2 / (d n) ^ 2) := by
    have hconst :
        (fun n ↦ ‖⟪(lp.single 2 n (1 : ℝ) : ℓ^2(ℕ, ℝ)), y⟫_ℝ‖ ^ 2 / (d n) ^ 2) =
          fun _ : ℕ ↦ (1 : ℝ) := by
      ext n
      have hinner : ⟪(lp.single 2 n (1 : ℝ) : ℓ^2(ℕ, ℝ)), y⟫_ℝ = d n := by
        rw [lp.inner_single_left, RCLike.inner_apply, RCLike.conj_to_real, mul_one, hd_eq]
        rfl
      rw [hinner, Real.norm_eq_abs, sq_abs, div_self (pow_ne_zero 2 (hd_pos n).ne')]
    rw [hconst]
    exact mt Summable.tendsto_atTop_zero (by norm_num)
  have hnot_solv : ¬ ∃ x : ℓ^2(ℕ, ℝ), lp.diagonalCLM (p := 2) d x = y := by
    rw [hS.solvable_iff_picard]
    exact fun h ↦ hnot_sum h.2
  exact ⟨d, y, hd_eq, hcomp, hinj, hy_orth, hnot_sum, hnot_solv⟩

end ContinuousLinearMap

/-! ### 2. Existence of Singular Systems for Compact Operators -/

namespace IsCompactOperator

section GreedyAntitone

private lemma exists_max_compl_finset {ι : Type*} [Infinite ι] {σ : ι → ℝ}
    (hpos : ∀ i, 0 < σ i) (hfin : ∀ {ε : ℝ}, 0 < ε → {i : ι | ε ≤ σ i}.Finite)
    (s : Finset ι) :
    ∃ m ∉ s, ∀ j ∉ s, σ j ≤ σ m := by
  classical
  obtain ⟨i₀, hi₀⟩ := s.finite_toSet.infinite_compl.nonempty
  have hB_fin : ({i : ι | σ i₀ ≤ σ i} ∩ (s : Set ι)ᶜ).Finite :=
    (hfin (hpos i₀)).subset Set.inter_subset_left
  let BF : Finset ι := hB_fin.toFinset
  have hi₀_BF : i₀ ∈ BF := hB_fin.mem_toFinset.mpr ⟨Set.mem_ofPred_eq.mpr le_rfl, hi₀⟩
  obtain ⟨m, hm_BF, hm_max⟩ := Finset.exists_max_image BF σ ⟨i₀, hi₀_BF⟩
  have hm_mem := hB_fin.mem_toFinset.mp hm_BF
  refine ⟨m, hm_mem.2, fun j hj ↦ ?_⟩
  by_cases hji₀ : σ i₀ ≤ σ j
  · exact hm_max j (hB_fin.mem_toFinset.mpr ⟨hji₀, hj⟩)
  · exact (lt_of_not_ge hji₀).le.trans (hm_max i₀ hi₀_BF)

private lemma exists_equiv_nat_antitone {ι : Type*} [Infinite ι] {σ : ι → ℝ}
    (hpos : ∀ i, 0 < σ i) (hfin : ∀ {ε : ℝ}, 0 < ε → {i : ι | ε ≤ σ i}.Finite) :
    ∃ e : ℕ ≃ ι, Antitone (σ ∘ e) := by
  classical
  choose step hstep_notMem hstep_max using exists_max_compl_finset hpos hfin
  let seen : ℕ → Finset ι := Nat.rec ∅ fun _ s ↦ insert (step s) s
  let e : ℕ → ι := fun n ↦ step (seen n)
  have hseen_succ (n : ℕ) : seen (n + 1) = insert (e n) (seen n) := rfl
  have hseen_mono : Monotone seen :=
    monotone_nat_of_le_succ fun n ↦ by
      rw [hseen_succ]
      exact Finset.subset_insert _ _
  have he_mem_succ (n : ℕ) : e n ∈ seen (n + 1) := by
    rw [hseen_succ]
    exact Finset.mem_insert_self _ _
  have he_notMem (n : ℕ) : e n ∉ seen n := hstep_notMem (seen n)
  have he_inj : Function.Injective e := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exfalso
      have hm : e m ∈ seen n := hseen_mono (Nat.succ_le_of_lt hlt) (he_mem_succ m)
      exact he_notMem n (hmn ▸ hm)
    · rfl
    · exfalso
      have hn : e n ∈ seen m := hseen_mono (Nat.succ_le_of_lt hgt) (he_mem_succ n)
      exact he_notMem m (hmn.symm ▸ hn)
  have hanti : Antitone (σ ∘ e) := by
    intro m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · have hnot : e n ∉ seen m := fun hm ↦ he_notMem n (hseen_mono hlt.le hm)
      exact hstep_max (seen m) (e n) hnot
  have hseen_range : ∀ n (x : ι), x ∈ seen n → x ∈ Set.range e := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simp [seen] at hx
    | succ n ih =>
      intro x hx
      rw [hseen_succ, Finset.mem_insert] at hx
      rcases hx with rfl | hx'
      · exact ⟨n, rfl⟩
      · exact ih x hx'
  have he_surj : Function.Surjective e := by
    intro i
    by_contra hi
    have hnot_seen (n : ℕ) : i ∉ seen n := fun hs ↦ hi (hseen_range n i hs)
    have hle (n : ℕ) : σ i ≤ σ (e n) := hstep_max (seen n) i (hnot_seen n)
    have hsub : Set.range e ⊆ {j : ι | σ i ≤ σ j} := by
      rintro _ ⟨n, rfl⟩
      exact hle n
    exact (Set.infinite_range_of_injective he_inj) ((hfin (hpos i)).subset hsub)
  exact ⟨Equiv.ofBijective e ⟨he_inj, he_surj⟩, hanti⟩

end GreedyAntitone

/-- Every compact linear operator `T : E →L[𝕜] F` between complete inner product spaces admits a
singular system indexed by a countable type `ι : Type u` (where `E : Type u`). -/
theorem exists_isSingularSystem {𝕜 : Type*} {E : Type u} {F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) :
    ∃ (ι : Type u) (_ : Countable ι) (σ : ι → ℝ) (v : ι → E) (u : ι → F),
      T.IsSingularSystem σ v u := by
  let A : E →L[𝕜] E := T.adjoint.comp T
  have hA : IsCompactOperator A := hT.clm_comp T.adjoint
  have hAsym : (A : E →ₗ[𝕜] E).IsSymmetric := fun x y ↦ by
    simp [A, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨s, b, nu, hb, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hA hAsym
  have hAb (z : s) : A (b z) = nu z • b z := by
    rw [hb]
    exact Module.End.mem_eigenspace_iff.mp (hev z).1
  have hpair : Pairwise fun z₁ z₂ : s ↦ ⟪T (b z₁), T (b z₂)⟫_𝕜 = 0 := by
    intro z₁ z₂ hz
    calc ⟪T (b z₁), T (b z₂)⟫_𝕜
        = ⟪b z₁, A (b z₂)⟫_𝕜 := (ContinuousLinearMap.adjoint_inner_right T (b z₁) (T (b z₂))).symm
      _ = 0 := by rw [hAb z₂, inner_smul_right, b.orthonormal.2 hz, mul_zero]
  let ι : Type u := {z : s // T (b z) ≠ 0}
  let σ : ι → ℝ := fun i ↦ ‖T (b i.val)‖
  let v : ι → E := fun i ↦ b i.val
  let u : ι → F := fun i ↦ (((σ i)⁻¹ : ℝ) : 𝕜) • T (b i.val)
  have hS : T.IsSingularSystem σ v u :=
    ⟨fun i ↦ norm_pos_iff.mpr i.property,
      b.orthonormal.comp Subtype.val Subtype.val_injective,
      TauCeti.orthonormal_inv_norm_smul_of_pairwise_inner_eq_zero hpair,
      fun i ↦ by
        have hσ : (σ i : 𝕜) ≠ 0 :=
          RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr i.property)
        simp only [v, u, smul_smul, RCLike.ofReal_inv, mul_inv_cancel₀ hσ, one_smul],
      fun i ↦ by
        have hσ_ne : σ i ≠ 0 := norm_ne_zero_iff.mpr i.property
        have hnu : nu i.val = (((σ i) ^ 2 : ℝ) : 𝕜) := by
          have h1 : ⟪b i.val, A (b i.val)⟫_𝕜 = nu i.val := by
            rw [hAb i.val, inner_smul_right, inner_self_eq_norm_sq_to_K,
              b.orthonormal.norm_eq_one i.val, RCLike.ofReal_one, one_pow, mul_one]
          have h2 : ⟪b i.val, A (b i.val)⟫_𝕜 = (((σ i) ^ 2 : ℝ) : 𝕜) := by
            calc ⟪b i.val, A (b i.val)⟫_𝕜
                = ⟪T (b i.val), T (b i.val)⟫_𝕜 :=
                  ContinuousLinearMap.adjoint_inner_right T (b i.val) (T (b i.val))
              _ = (((σ i) ^ 2 : ℝ) : 𝕜) := by
                  rw [inner_self_eq_norm_sq_to_K]
                  norm_cast
          exact h1.symm.trans h2
        calc T.adjoint (u i)
            = (((σ i)⁻¹ : ℝ) : 𝕜) • A (b i.val) := by simp [u, A]
          _ = (((σ i)⁻¹ : ℝ) : 𝕜) • (nu i.val • v i) := by rw [hAb i.val]
          _ = (σ i : 𝕜) • v i := by
              rw [hnu, smul_smul, ← RCLike.ofReal_mul, sq, inv_mul_cancel_left₀ hσ_ne],
      fun x ↦ by
        have hfull : HasSum (fun z : s ↦ ⟪b z, x⟫_𝕜 • T (b z)) (T x) :=
          b.hasSum_inner_smul_apply T x
        have hsub : HasSum (fun i : ι ↦ ⟪b i.val, x⟫_𝕜 • T (b i.val)) (T x) := by
          refine (Function.Injective.hasSum_iff Subtype.val_injective ?_).mpr hfull
          intro z hz
          have hTz : T (b z) = 0 := by
            by_contra hne
            exact hz ⟨⟨z, hne⟩, rfl⟩
          simp [hTz]
        have hfg :
            (fun i : ι ↦ ⟪b i.val, x⟫_𝕜 • T (b i.val)) =
              fun i : ι ↦ ((σ i : 𝕜) * ⟪v i, x⟫_𝕜) • u i := by
          ext i
          have hσ : (σ i : 𝕜) ≠ 0 :=
            RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr i.property)
          simp only [v, u, smul_smul, RCLike.ofReal_inv]
          congr 1
          calc ⟪b i.val, x⟫_𝕜 = ⟪b i.val, x⟫_𝕜 * ((σ i : 𝕜) * (σ i : 𝕜)⁻¹) := by
                rw [mul_inv_cancel₀ hσ, mul_one]
            _ = ((σ i : 𝕜) * ⟪b i.val, x⟫_𝕜) * (σ i : 𝕜)⁻¹ := by ring
        rwa [hfg] at hsub⟩
  exact ⟨ι, hS.countable_of_isCompactOperator hT, σ, v, u, hS⟩

/-- Every compact operator `T : E →L[𝕜] F` without finite-dimensional range admits a `ℕ`-indexed
singular system `(σ, v, u)` with `Antitone σ` and `σ n → 0` as `n → ∞`. -/
theorem exists_nat_antitone_isSingularSystem {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) (hinf : ¬ (T : E →ₗ[𝕜] F).HasFiniteRange) :
    ∃ (σ : ℕ → ℝ) (v : ℕ → E) (u : ℕ → F),
      Antitone σ ∧ Filter.Tendsto σ Filter.atTop (nhds 0) ∧ T.IsSingularSystem σ v u := by
  obtain ⟨ι, _, σ₀, v₀, u₀, hS₀⟩ := hT.exists_isSingularSystem
  have _ : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let _ : Fintype ι := Fintype.ofFinite ι
    have hrange_le : LinearMap.range (T : E →ₗ[𝕜] F) ≤ Submodule.span 𝕜 (Set.range u₀) := by
      rintro _ ⟨x, rfl⟩
      have hsum : T x = ∑ i : ι, ((σ₀ i : 𝕜) * ⟪v₀ i, x⟫_𝕜) • u₀ i :=
        (hS₀.hasSum_apply x).unique (hasSum_fintype _)
      rw [ContinuousLinearMap.coe_coe, hsum]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have _ : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range u₀)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range u₀)
    have _ : FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) :=
      Module.Finite.of_injective (Submodule.inclusion hrange_le)
        (Submodule.inclusion_injective hrange_le)
    exact hinf Submodule.FG.of_finite
  obtain ⟨e, hanti⟩ :=
    exists_equiv_nat_antitone hS₀.pos (fun hε ↦ hS₀.finite_le_sigma hT hε)
  have he_cofin : Filter.Tendsto e Filter.atTop Filter.cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact e.injective.tendsto_cofinite
  have htend : Filter.Tendsto (σ₀ ∘ e) Filter.atTop (nhds 0) :=
    (hS₀.tendsto_sigma_cofinite hT).comp he_cofin
  exact ⟨σ₀ ∘ e, v₀ ∘ e, u₀ ∘ e, hanti, htend, hS₀.compEquiv e⟩

end IsCompactOperator
