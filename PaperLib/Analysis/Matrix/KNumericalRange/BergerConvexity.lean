module

public import PaperLib.Analysis.Matrix.KNumericalRange.ComplexKyFan
public import PaperLib.Analysis.Matrix.KNumericalRange.ComplexStiefel
public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Strong.Basic
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Berger's Convexity Theorem, Planar Sectorial Envelopes, and Subspace Ky Fan Reductions

For finite-dimensional matrices over commutative star-rings and `[RCLike 𝕜]` (`ℝ` or `ℂ`), this
module develops:

1. **`k`-numerical ranges, weighted `k`-numerical ranges, and subspace-restricted variants**:
   `Matrix.kNumericalRange`, `Matrix.weightedKNumericalRange`, and
   `Matrix.subspaceWeightedKNumericalRange`, with compactness, nonemptiness, unitary similarity,
   affine covariance, `CFC.sqrt` normalization, and isometric-frame reduction.
2. **Berger's convexity theorem**: `Matrix.convex_kNumericalRange`, proving convexity over `ℝ` via
   SVD decomposition of `U₁ᴴ * U₂` into orthogonal rank-at-most-2 blocks and Toeplitz–Hausdorff
   convexity, together with weighted and subspace-restricted convexities.
3. **Planar sectorial support and anti-support envelopes**: `Matrix.complexSupport` and
   `Matrix.complexAntiSupport`, continuity, strict concavity on `[0, π / 2]`, unique interior
   maximizer and unique minimum-norm point, and exact minimax/maximax norm identities.
4. **Subspace stationarity, Ky Fan sectorial envelopes, and witnesses**:
   `Matrix.sectorialPencilHerm`, `Matrix.subspace_weighted_stationarity_of_isLocalExtr`, Ky Fan
   characterizations, norm minimax/maximax theorems, spectral-gap uniqueness modulo
   `unitaryGroup (Fin k) ℂ`, and concrete `Fin 3` witnesses, proved under standard Lean axioms.

## Main declarations

- `Matrix.kNumericalRange`, `Matrix.weightedKNumericalRange`,
  `Matrix.subspaceWeightedKNumericalRange`
- `Matrix.convex_kNumericalRange`, `Matrix.convex_weightedKNumericalRange`,
  `Matrix.convex_subspaceWeightedKNumericalRange`
- `Matrix.complexSupport`, `Matrix.complexAntiSupport`,
  `Matrix.strictConcaveOn_complexAntiSupport_Icc`, `Matrix.sInf_norm_eq_sSup_complexAntiSupport`,
  `Matrix.existsUnique_min_norm_of_convex`, `Matrix.isMaxOn_complexAntiSupport_of_min_norm`,
  `Matrix.sSup_norm_eq_sSup_complexSupport`
- `Matrix.sectorialPencilHerm`, `Matrix.subspace_weighted_stationarity_of_isLocalExtr`,
  `Matrix.weighted_min_norm_eq_max_kyFan`, `Matrix.weighted_max_norm_eq_max_kyFan`,
  `Matrix.subspaceWeighted_min_norm_eq_max_kyFan`,
  `Matrix.subspaceWeighted_max_norm_eq_max_kyFan`,
  `Matrix.exists_sectorial_kNumericalRange_witness_finThree`

## References

* Maksim V. Kukushkin, Mikhail S. Arbatskiy, Dmitriy E. Balandin, Alexey V. Churov, *Diagonal
  Multi-omics Integration of Heterogeneous Datasets*, arXiv:2608.16968 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Real Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder Topology

namespace Matrix

/-! ### 1. `k`-Numerical Range, Weighted, and Subspace-Restricted Variants -/

section Defs

/-- The `k`-numerical range `{tr(Uᴴ A U) | U ∈ stiefelSet ι (Fin k) 𝕜}` of a square
matrix `A` over a commutative star-ring `𝕜`. -/
def kNumericalRange {ι 𝕜 : Type*} [Fintype ι] [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix ι ι 𝕜) (k : ℕ) : Set 𝕜 :=
  {z | ∃ U ∈ stiefelSet ι (Fin k) 𝕜, (Uᴴ * A * U).trace = z}

/-- Definitional expansion of `Matrix.kNumericalRange`. -/
theorem kNumericalRange_def {ι 𝕜 : Type*} [Fintype ι] [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix ι ι 𝕜) (k : ℕ) :
    A.kNumericalRange k =
      {z | ∃ U ∈ stiefelSet ι (Fin k) 𝕜, (Uᴴ * A * U).trace = z} := rfl

/-- Membership characterization for `Matrix.kNumericalRange`. -/
@[simp, grind =]
theorem mem_kNumericalRange_iff {ι 𝕜 : Type*} [Fintype ι] [CommRing 𝕜] [StarRing 𝕜]
    {A : Matrix ι ι 𝕜} {k : ℕ} {z : 𝕜} :
    z ∈ A.kNumericalRange k ↔ ∃ U ∈ stiefelSet ι (Fin k) 𝕜, (Uᴴ * A * U).trace = z :=
  Iff.rfl

/-- For `k = 0`, the `0`-numerical range of any matrix is the singleton `{0}`. -/
@[simp]
theorem kNumericalRange_zero {ι 𝕜 : Type*} [Fintype ι] [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix ι ι 𝕜) : A.kNumericalRange 0 = {0} := by
  ext z; simp only [mem_kNumericalRange_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, _, hz⟩ ↦ by simpa [Matrix.trace] using hz.symm, fun hz ↦ ?_⟩
  refine ⟨(0 : Matrix ι (Fin 0) 𝕜), ?_, by simp [hz, Matrix.trace]⟩
  rw [mem_stiefelSet_iff]; ext i; exact i.elim0

/-- For `k = 1`, `A.kNumericalRange 1` coincides with `A.numericalRange` over `[RCLike 𝕜]`. -/
theorem kNumericalRange_one_eq_numericalRange {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι 𝕜) : A.kNumericalRange 1 = A.numericalRange := by
  have htrace_inner : ∀ (x : EuclideanSpace 𝕜 ι) (U : Matrix ι (Fin 1) 𝕜),
      (∀ i, U i 0 = x.ofLp i) → (Uᴴ * A * U).trace = ⟪x, A.toEuclideanLin x⟫_𝕜 := by
    intro x U hU
    rw [PiLp.inner_apply]
    simp only [Matrix.trace, diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, conjTranspose_apply, toLpLin_apply,
      RCLike.inner_apply, ← RCLike.star_def, mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hU i]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hU j]; ring
  ext z; rw [mem_kNumericalRange_iff, mem_numericalRange_iff]
  constructor
  · rintro ⟨U, hU, rfl⟩
    let x : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (U.col 0)
    have hnorm_sq : ‖x‖ ^ 2 = 1 := by
      have h00 := congr_arg RCLike.re (congr_fun (congr_fun (mem_stiefelSet_iff.mp hU) 0) 0)
      rw [Matrix.mul_apply, Matrix.one_apply_eq, RCLike.one_re, map_sum] at h00
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h00
      simp only [x, col_apply, conjTranspose_apply, RCLike.star_def, RCLike.conj_mul,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
    exact ⟨x, by nlinarith [norm_nonneg x], (htrace_inner x U (fun _ ↦ rfl)).symm⟩
  · rintro ⟨x, hx, rfl⟩
    let U : Matrix ι (Fin 1) 𝕜 := Matrix.of fun i _ ↦ x.ofLp i
    have hU : U ∈ stiefelSet ι (Fin 1) 𝕜 := by
      rw [mem_stiefelSet_iff]; ext a b; fin_cases a; fin_cases b
      have hxx : ⟪x, x⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
      rw [PiLp.inner_apply] at hxx
      rw [Matrix.mul_apply, Matrix.one_apply_eq, ← hxx]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [U, conjTranspose_apply, of_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]
    exact ⟨U, hU, htrace_inner x U (fun _ ↦ rfl)⟩

/-- Over `[RCLike 𝕜]`, `A.kNumericalRange k` is nonempty iff `k ≤ Fintype.card ι`. -/
@[simp]
theorem kNumericalRange_nonempty_iff {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    (A : Matrix ι ι 𝕜) (k : ℕ) : (A.kNumericalRange k).Nonempty ↔ k ≤ Fintype.card ι := by
  rw [show A.kNumericalRange k = (fun U : Matrix ι (Fin k) 𝕜 ↦ (Uᴴ * A * U).trace) ''
    stiefelSet ι (Fin k) 𝕜 from by ext z; simp [kNumericalRange_def],
    image_nonempty, nonempty_stiefelSet_iff, Fintype.card_fin]

/-- When `Fintype.card ι < k`, the `k`-numerical range is empty. -/
theorem kNumericalRange_eq_empty_of_lt {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    (A : Matrix ι ι 𝕜) {k : ℕ} (hk : Fintype.card ι < k) : A.kNumericalRange k = ∅ :=
  not_nonempty_iff_eq_empty.mp <| mt (A.kNumericalRange_nonempty_iff k).mp (not_le_of_gt hk)

private lemma continuous_trace_conjTranspose_mul_mul {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] (A : Matrix ι ι 𝕜) :
    Continuous (fun U : Matrix ι κ 𝕜 ↦ (Uᴴ * A * U).trace) :=
  ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
    continuous_id).matrix_trace

/-- Over `[RCLike 𝕜]`, `A.kNumericalRange k` is compact. -/
theorem isCompact_kNumericalRange {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    (A : Matrix ι ι 𝕜) (k : ℕ) : IsCompact (A.kNumericalRange k) := by
  rw [show A.kNumericalRange k = (fun U : Matrix ι (Fin k) 𝕜 ↦ (Uᴴ * A * U).trace) ''
    stiefelSet ι (Fin k) 𝕜 from by ext z; simp [kNumericalRange_def]]
  exact isCompact_stiefelSet.image (continuous_trace_conjTranspose_mul_mul A)

/-- Taking the conjugate transpose conjugates the `k`-numerical range:
`Aᴴ.kNumericalRange k = star '' A.kNumericalRange k`. -/
theorem kNumericalRange_conjTranspose {ι 𝕜 : Type*} [Fintype ι] [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix ι ι 𝕜) (k : ℕ) : Aᴴ.kNumericalRange k = star '' A.kNumericalRange k := by
  ext z; simp only [mem_kNumericalRange_iff, mem_image]
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨(Uᴴ * A * U).trace, ⟨U, hU, rfl⟩, ?_⟩
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    refine ⟨U, hU, ?_⟩
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]

/-- Isometric compression shrinks the `k`-numerical range. -/
theorem kNumericalRange_conjTranspose_mul_mul_subset {ι ι' 𝕜 : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι'] [CommRing 𝕜] [StarRing 𝕜] {V : Matrix ι ι' 𝕜} (hV : Vᴴ * V = 1)
    (A : Matrix ι ι 𝕜) (k : ℕ) : (Vᴴ * A * V).kNumericalRange k ⊆ A.kNumericalRange k := by
  rintro _ ⟨U, hU, rfl⟩
  refine ⟨V * U, ?_, by simp only [conjTranspose_mul, Matrix.mul_assoc]⟩
  rw [mem_stiefelSet_iff, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᴴ V U, hV, Matrix.one_mul, mem_stiefelSet_iff.mp hU]

/-- Unitary similarity preserves the `k`-numerical range. -/
theorem kNumericalRange_conjTranspose_mul_mul_unitary {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing 𝕜] [StarRing 𝕜] {U : Matrix ι ι 𝕜} (hU : U ∈ unitaryGroup ι 𝕜)
    (A : Matrix ι ι 𝕜) (k : ℕ) : (Uᴴ * A * U).kNumericalRange k = A.kNumericalRange k := by
  have h1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have h2 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  refine Subset.antisymm (kNumericalRange_conjTranspose_mul_mul_subset h1 A k) ?_
  have hrev := kNumericalRange_conjTranspose_mul_mul_subset (V := Uᴴ) (by simpa using h2)
    (Uᴴ * A * U) k
  have hid : (Uᴴ)ᴴ * (Uᴴ * A * U) * Uᴴ = A := by
    calc (Uᴴ)ᴴ * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by
          simp [conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = A := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  rwa [hid] at hrev

/-- Affine covariance of the `k`-numerical range. -/
theorem kNumericalRange_smul_add_smul_one {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing 𝕜] [StarRing 𝕜] (α β : 𝕜) (A : Matrix ι ι 𝕜) (k : ℕ) :
    (α • A + β • (1 : Matrix ι ι 𝕜)).kNumericalRange k =
      (fun z ↦ α * z + (k : 𝕜) * β) '' A.kNumericalRange k := by
  have htr : ∀ U ∈ stiefelSet ι (Fin k) 𝕜,
      (Uᴴ * (α • A + β • (1 : Matrix ι ι 𝕜)) * U).trace =
        α * (Uᴴ * A * U).trace + (k : 𝕜) * β := fun U hU ↦ by
    rw [Matrix.mul_add, Matrix.add_mul, trace_add, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
      Matrix.mul_smul, Matrix.smul_mul, trace_smul, Matrix.mul_one,
      mem_stiefelSet_iff.mp hU, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
      mul_comm β (k : 𝕜)]
  ext w; simp only [mem_kNumericalRange_iff, mem_image]
  exact ⟨fun ⟨U, hU, hw⟩ ↦ ⟨_, ⟨U, hU, rfl⟩, (htr U hU).symm.trans hw⟩,
    fun ⟨_, ⟨U, hU, rfl⟩, hw⟩ ↦ ⟨U, hU, (htr U hU).trans hw⟩⟩

/-- The `B`-weighted `k`-numerical range. -/
def weightedKNumericalRange {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (k : ℕ) : Set ℂ :=
  {z | ∃ X ∈ weightedComplexStiefelSet B (Fin k), (Xᴴ * A * X).trace = z}

/-- Definitional expansion of `Matrix.weightedKNumericalRange`. -/
theorem weightedKNumericalRange_def {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (k : ℕ) :
    weightedKNumericalRange A B k =
      {z | ∃ X ∈ weightedComplexStiefelSet B (Fin k), (Xᴴ * A * X).trace = z} := rfl

/-- Membership characterization for `Matrix.weightedKNumericalRange`. -/
@[simp, grind =]
theorem mem_weightedKNumericalRange_iff {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} {k : ℕ}
    {z : ℂ} :
    z ∈ weightedKNumericalRange A B k ↔
      ∃ X ∈ weightedComplexStiefelSet B (Fin k), (Xᴴ * A * X).trace = z := Iff.rfl

/-- For positive-definite `B`, `weightedKNumericalRange A B k` equals the unweighted
`k`-numerical range of `(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹`. -/
theorem weightedKNumericalRange_eq_kNumericalRange_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.PosDef) (k : ℕ) :
    weightedKNumericalRange A B k = ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹).kNumericalRange k := by
  have hSinv : ((CFC.sqrt B)⁻¹)ᴴ = (CFC.sqrt B)⁻¹ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.inv.eq
  ext z
  simp only [mem_weightedKNumericalRange_iff, mem_kNumericalRange_iff,
    (weightedComplexStiefelSet_eq_preimage_sqrt hB).2, mem_image]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    exact ⟨U, hU, by simp only [conjTranspose_mul, hSinv, Matrix.mul_assoc]⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨(CFC.sqrt B)⁻¹ * U, ⟨U, hU, rfl⟩,
      by simp only [conjTranspose_mul, hSinv, Matrix.mul_assoc]⟩

/-- For positive-definite `B`, `weightedKNumericalRange A B k` is compact. -/
theorem isCompact_weightedKNumericalRange {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    {B : Matrix ι ι ℂ} (hB : B.PosDef) (k : ℕ) : IsCompact (weightedKNumericalRange A B k) := by
  rw [show weightedKNumericalRange A B k = (fun X : Matrix ι (Fin k) ℂ ↦ (Xᴴ * A * X).trace) ''
    weightedComplexStiefelSet B (Fin k) from by ext z; simp [weightedKNumericalRange_def]]
  exact (isCompact_weightedComplexStiefelSet hB).image (continuous_trace_conjTranspose_mul_mul A)

/-- For positive-definite `B`, `weightedKNumericalRange A B k` is nonempty iff
`k ≤ Fintype.card ι`. -/
@[simp]
theorem weightedKNumericalRange_nonempty_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    {B : Matrix ι ι ℂ} (hB : B.PosDef) (k : ℕ) :
    (weightedKNumericalRange A B k).Nonempty ↔ k ≤ Fintype.card ι := by
  rw [show weightedKNumericalRange A B k = (fun X : Matrix ι (Fin k) ℂ ↦ (Xᴴ * A * X).trace) ''
    weightedComplexStiefelSet B (Fin k) from by ext z; simp [weightedKNumericalRange_def],
    image_nonempty, nonempty_weightedComplexStiefelSet_iff hB, Fintype.card_fin]

/-- The subspace-restricted `B`-weighted `k`-numerical range. -/
def subspaceWeightedKNumericalRange {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (A B : Matrix ι ι ℂ) (k : ℕ) : Set ℂ :=
  {z | ∃ X ∈ subspaceWeightedStiefelSet S B (Fin k), (Xᴴ * A * X).trace = z}

/-- Definitional expansion of `Matrix.subspaceWeightedKNumericalRange`. -/
theorem subspaceWeightedKNumericalRange_def {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (A B : Matrix ι ι ℂ) (k : ℕ) :
    subspaceWeightedKNumericalRange S A B k =
      {z | ∃ X ∈ subspaceWeightedStiefelSet S B (Fin k), (Xᴴ * A * X).trace = z} := rfl

/-- Membership characterization for `Matrix.subspaceWeightedKNumericalRange`. -/
@[simp, grind =]
theorem mem_subspaceWeightedKNumericalRange_iff {ι : Type*} [Fintype ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {A B : Matrix ι ι ℂ} {k : ℕ} {z : ℂ} :
    z ∈ subspaceWeightedKNumericalRange S A B k ↔
      ∃ X ∈ subspaceWeightedStiefelSet S B (Fin k), (Xᴴ * A * X).trace = z := Iff.rfl

/-- Frame reduction: for any isometric frame `V` spanning `S`,
`subspaceWeightedKNumericalRange S A B k = weightedKNumericalRange (Vᴴ * A * V) (Vᴴ * B * V) k`. -/
theorem subspaceWeightedKNumericalRange_eq_weightedKNumericalRange_frame {ι : Type*} [Fintype ι]
    {d : ℕ} {S : Submodule ℂ (EuclideanSpace ℂ ι)} (A B : Matrix ι ι ℂ) (k : ℕ)
    {V : Matrix ι (Fin d) ℂ} (hV : V ∈ stiefelSet ι (Fin d) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin = S) :
    subspaceWeightedKNumericalRange S A B k =
      weightedKNumericalRange (Vᴴ * A * V) (Vᴴ * B * V) k := by
  let e := subspaceWeightedStiefelHomeomorph (κ := Fin k) B hV hrange
  ext z; simp only [mem_subspaceWeightedKNumericalRange_iff, mem_weightedKNumericalRange_iff]
  constructor
  · rintro ⟨X, hX, rfl⟩
    let Y := e.symm ⟨X, hX⟩
    have hVY : V * Y.val = X := congrArg Subtype.val (e.right_inv ⟨X, hX⟩)
    exact ⟨Y.val, Y.property, by rw [← conjTranspose_mul_mul_frame_mul, hVY]⟩
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨(e ⟨Y, hY⟩).val, (e ⟨Y, hY⟩).property,
      congrArg Matrix.trace (conjTranspose_mul_mul_frame_mul V A Y)⟩

private lemma subspaceWeightedKNumericalRange_eq_image {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (A B : Matrix ι ι ℂ) (k : ℕ) :
    subspaceWeightedKNumericalRange S A B k =
      (fun X : Matrix ι (Fin k) ℂ ↦ (Xᴴ * A * X).trace) ''
        subspaceWeightedStiefelSet S B (Fin k) := by
  ext z; simp [subspaceWeightedKNumericalRange_def]

/-- For positive-definite `B`, `subspaceWeightedKNumericalRange S A B k` is compact. -/
theorem isCompact_subspaceWeightedKNumericalRange {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ}
    (hB : B.PosDef) (k : ℕ) : IsCompact (subspaceWeightedKNumericalRange S A B k) := by
  rw [subspaceWeightedKNumericalRange_eq_image]
  exact (isCompact_subspaceWeightedStiefelSet S hB).image
    (continuous_trace_conjTranspose_mul_mul A)

/-- For positive-definite `B`, `subspaceWeightedKNumericalRange S A B k` is nonempty iff
`k ≤ Module.finrank ℂ S`. -/
@[simp]
theorem subspaceWeightedKNumericalRange_nonempty_iff {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ}
    (hB : B.PosDef) (k : ℕ) :
    (subspaceWeightedKNumericalRange S A B k).Nonempty ↔ k ≤ Module.finrank ℂ S := by
  rw [subspaceWeightedKNumericalRange_eq_image, image_nonempty,
    nonempty_subspaceWeightedStiefelSet_iff S hB, Fintype.card_fin]

end Defs

/-! ### 2. Berger's Convexity Theorem and Weighted / Subspace Corollaries -/

section BergerConvexity

private lemma posDef_conjTranspose_mul_mul_stiefel {ι : Type*} [Fintype ι] {d : ℕ}
    {B : Matrix ι ι ℂ} (hB : B.PosDef) {V : Matrix ι (Fin d) ℂ}
    (hV : V ∈ stiefelSet ι (Fin d) ℂ) : (Vᴴ * B * V).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_conjTranspose_mul_mul V hB.isHermitian)
    fun x hx ↦ ?_
  have hVx : V *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    calc x = (Vᴴ * V) *ᵥ x := by rw [mem_stiefelSet_iff.mp hV, one_mulVec]
      _ = Vᴴ *ᵥ (V *ᵥ x) := (mulVec_mulVec x Vᴴ V).symm
      _ = 0 := by rw [h0, mulVec_zero]
  have hdot : star x ⬝ᵥ ((Vᴴ * B * V) *ᵥ x) = star (V *ᵥ x) ⬝ᵥ (B *ᵥ (V *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]; simp [mulVec_mulVec]
  exact hdot ▸ (posDef_iff_dotProduct_mulVec.mp hB).2 hVx

private lemma inner_toLp_col_eq_conjTranspose_mul {ι κ : Type*} [Fintype ι]
    (U₁ U₂ : Matrix ι κ ℂ) (r s : κ) :
    ⟪(WithLp.toLp 2 (U₁.col r) : EuclideanSpace ℂ ι),
      (WithLp.toLp 2 (U₂.col s) : EuclideanSpace ℂ ι)⟫_ℂ = (U₁ᴴ * U₂) r s := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, col_apply, Matrix.mul_apply,
    conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma trace_conjTranspose_mul_mul_eq_sum_col_inner {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (A : Matrix ι ι ℂ) (U : Matrix ι κ ℂ) :
    (Uᴴ * A * U).trace =
      ∑ r : κ, ⟪(WithLp.toLp 2 (U.col r) : EuclideanSpace ℂ ι),
        A.toEuclideanLin (WithLp.toLp 2 (U.col r))⟫_ℂ := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, RCLike.star_def, Matrix.trace,
    diag_apply, Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct, col_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Berger's convexity theorem**: `A.kNumericalRange k` is convex over `ℝ`. -/
theorem convex_kNumericalRange {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (k : ℕ) : Convex ℝ (A.kNumericalRange k) := by
  classical
  rintro z₁ ⟨U₁, hU₁, rfl⟩ z₂ ⟨U₂, hU₂, rfl⟩ a b ha hb hab
  obtain ⟨V₁, V₂, hsvd⟩ := exists_unitary_mul_diagonal_mul_unitary (U₁ᴴ * U₂)
  let V₁M : Matrix (Fin k) (Fin k) ℂ := V₁
  let V₂M : Matrix (Fin k) (Fin k) ℂ := V₂
  have hV₁_l : V₁Mᴴ * V₁M = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V₁.property
  have hV₁_r : V₁M * V₁Mᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V₁.property
  have hV₂_l : V₂Mᴴ * V₂M = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V₂.property
  have hV₂_r : V₂M * V₂Mᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V₂.property
  let X₁ : Matrix ι (Fin k) ℂ := U₁ * V₁M
  let X₂ : Matrix ι (Fin k) ℂ := U₂ * V₂Mᴴ
  have hX₁ : X₁ ∈ stiefelSet ι (Fin k) ℂ :=
    mul_mem_stiefelSet_of_mem_unitaryGroup hU₁ V₁.property
  have hX₂ : X₂ ∈ stiefelSet ι (Fin k) ℂ :=
    mul_mem_stiefelSet_of_mem_unitaryGroup hU₂
      (by simpa [star_eq_conjTranspose] using Unitary.star_mem V₂.property)
  have hz₁ : (X₁ᴴ * A * X₁).trace = (U₁ᴴ * A * U₁).trace := by
    calc (X₁ᴴ * A * X₁).trace = (V₁Mᴴ * (U₁ᴴ * A * U₁) * V₁M).trace := by
          simp only [X₁, conjTranspose_mul, Matrix.mul_assoc]
      _ = (V₁M * V₁Mᴴ * (U₁ᴴ * A * U₁)).trace := by rw [trace_mul_comm _ V₁M, ← Matrix.mul_assoc]
      _ = (U₁ᴴ * A * U₁).trace := by rw [hV₁_r, Matrix.one_mul]
  have hz₂ : (X₂ᴴ * A * X₂).trace = (U₂ᴴ * A * U₂).trace := by
    calc (X₂ᴴ * A * X₂).trace = (V₂M * (U₂ᴴ * A * U₂) * V₂Mᴴ).trace := by
          simp only [X₂, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (V₂Mᴴ * V₂M * (U₂ᴴ * A * U₂)).trace := by rw [trace_mul_comm _ V₂Mᴴ, ← Matrix.mul_assoc]
      _ = (U₂ᴴ * A * U₂).trace := by rw [hV₂_l, Matrix.one_mul]
  let D : Matrix (Fin k) (Fin k) ℂ :=
    diagonal (fun r : Fin k ↦ ((toEuclideanLin (U₁ᴴ * U₂)).singularValues r : ℂ))
  have hX₁₂ : X₁ᴴ * X₂ = D := by
    have hsvd' : U₁ᴴ * U₂ = V₁M * D * V₂M := hsvd
    calc X₁ᴴ * X₂ = V₁Mᴴ * (U₁ᴴ * U₂) * V₂Mᴴ := by
          simp only [X₁, X₂, conjTranspose_mul, Matrix.mul_assoc]
      _ = (V₁Mᴴ * V₁M) * D * (V₂M * V₂Mᴴ) := by rw [hsvd']; simp only [Matrix.mul_assoc]
      _ = D := by rw [hV₁_l, hV₂_r, Matrix.one_mul, Matrix.mul_one]
  let x : Fin k → EuclideanSpace ℂ ι := fun r ↦ WithLp.toLp 2 (X₁.col r)
  let y : Fin k → EuclideanSpace ℂ ι := fun r ↦ WithLp.toLp 2 (X₂.col r)
  let S : Fin k → Submodule ℂ (EuclideanSpace ℂ ι) := fun r ↦ Submodule.span ℂ {x r, y r}
  have hS_orth : ∀ {r s : Fin k}, r ≠ s → ∀ u ∈ S r, ∀ v ∈ S s, ⟪u, v⟫_ℂ = 0 := by
    intro r s hrs u hu v hv
    have hxx : ⟪x r, x s⟫_ℂ = 0 := by
      rw [inner_toLp_col_eq_conjTranspose_mul, mem_stiefelSet_iff.mp hX₁,
        Matrix.one_apply_ne hrs]
    have hyy : ⟪y r, y s⟫_ℂ = 0 := by
      rw [inner_toLp_col_eq_conjTranspose_mul, mem_stiefelSet_iff.mp hX₂,
        Matrix.one_apply_ne hrs]
    have hxy : ⟪x r, y s⟫_ℂ = 0 := by
      rw [inner_toLp_col_eq_conjTranspose_mul, hX₁₂]; dsimp only [D]; rw [diagonal_apply_ne _ hrs]
    have hyx : ⟪y r, x s⟫_ℂ = 0 := by
      rw [← inner_conj_symm, inner_toLp_col_eq_conjTranspose_mul, hX₁₂]
      dsimp only [D]; rw [diagonal_apply_ne _ hrs.symm, map_zero]
    have hu_gen : ⟪u, x s⟫_ℂ = 0 ∧ ⟪u, y s⟫_ℂ = 0 := by
      refine Submodule.span_induction (p := fun w _ ↦ ⟪w, x s⟫_ℂ = 0 ∧ ⟪w, y s⟫_ℂ = 0)
        (fun _ hw ↦ by rcases hw with rfl | rfl <;> [exact ⟨hxx, hxy⟩; exact ⟨hyx, hyy⟩])
        ⟨by simp, by simp⟩ (fun _ _ _ _ h₁ h₂ ↦ by simp [inner_add_left, h₁, h₂])
        (fun _ _ _ h ↦ by simp [inner_smul_left, h]) hu
    exact Submodule.span_induction (p := fun w _ ↦ ⟪u, w⟫_ℂ = 0)
      (fun _ hw ↦ by rcases hw with rfl | rfl <;> [exact hu_gen.1; exact hu_gen.2]) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simp [inner_add_right, h₁, h₂])
      (fun _ _ _ h ↦ by simp [inner_smul_right, h]) hv
  have hcol_comb : ∀ r : Fin k, ∃ u : EuclideanSpace ℂ ι, u ∈ S r ∧ ‖u‖ = 1 ∧
      ⟪u, A.toEuclideanLin u⟫_ℂ =
        a • ⟪x r, A.toEuclideanLin (x r)⟫_ℂ + b • ⟪y r, A.toEuclideanLin (y r)⟫_ℂ := by
    intro r
    obtain ⟨W, hW, hWrange⟩ := exists_stiefelSet_range_eq (S r)
    have hnormW : ∀ p : EuclideanSpace ℂ (Fin (Module.finrank ℂ (S r))),
        ‖W.toEuclideanLin p‖ = ‖p‖ := fun p ↦ by
      have hin := W.inner_toEuclideanLin_toEuclideanLin (1 : Matrix ι ι ℂ) p
      rw [Matrix.mul_one, mem_stiefelSet_iff.mp hW] at hin
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow] at hin
      nlinarith [norm_nonneg (W.toEuclideanLin p), norm_nonneg p, RCLike.ofReal_injective hin]
    obtain ⟨p, hp⟩ : x r ∈ LinearMap.range W.toEuclideanLin := by
      rw [hWrange]; exact Submodule.subset_span (Or.inl rfl)
    obtain ⟨q, hq⟩ : y r ∈ LinearMap.range W.toEuclideanLin := by
      rw [hWrange]; exact Submodule.subset_span (Or.inr rfl)
    have hunit_col : ∀ {M : Matrix ι (Fin k) ℂ} (_ : Mᴴ * M = 1) (c : EuclideanSpace ℂ ι),
        ⟪c, c⟫_ℂ = (Mᴴ * M) r r → ‖c‖ = 1 := fun hM c hcc ↦ by
      rw [inner_self_eq_norm_sq_to_K, hM, Matrix.one_apply_eq] at hcc
      have hre := congr_arg RCLike.re hcc
      rw [← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.one_re] at hre
      nlinarith [norm_nonneg c]
    have hp_norm : ‖p‖ = 1 := (hnormW p).symm.trans <| hp ▸
      hunit_col (mem_stiefelSet_iff.mp hX₁) (x r)
        (inner_toLp_col_eq_conjTranspose_mul X₁ X₁ r r)
    have hq_norm : ‖q‖ = 1 := (hnormW q).symm.trans <| hq ▸
      hunit_col (mem_stiefelSet_iff.mp hX₂) (y r)
        (inner_toLp_col_eq_conjTranspose_mul X₂ X₂ r r)
    have hmp : ⟪p, (Wᴴ * A * W).toEuclideanLin p⟫_ℂ = ⟪x r, A.toEuclideanLin (x r)⟫_ℂ := by
      rw [← hp, W.inner_toEuclideanLin_toEuclideanLin A p]
    have hmq : ⟪q, (Wᴴ * A * W).toEuclideanLin q⟫_ℂ = ⟪y r, A.toEuclideanLin (y r)⟫_ℂ := by
      rw [← hq, W.inner_toEuclideanLin_toEuclideanLin A q]
    obtain ⟨w, hw_norm, hw_val⟩ := mem_numericalRange_iff.mp <| convex_numericalRange (Wᴴ * A * W)
      (mem_numericalRange_iff.mpr ⟨p, hp_norm, hmp⟩)
      (mem_numericalRange_iff.mpr ⟨q, hq_norm, hmq⟩) ha hb hab
    have hmem : W.toEuclideanLin w ∈ LinearMap.range W.toEuclideanLin := ⟨w, rfl⟩
    rw [hWrange] at hmem
    refine ⟨W.toEuclideanLin w, hmem, (hnormW w).trans hw_norm, ?_⟩
    rw [W.inner_toEuclideanLin_toEuclideanLin A w, hw_val]
  choose u hu_mem hu_norm hu_val using hcol_comb
  let U : Matrix ι (Fin k) ℂ := Matrix.of fun i r ↦ (u r).ofLp i
  have hu_col : ∀ r : Fin k, WithLp.toLp 2 (U.col r) = u r := fun r ↦ by ext i; rfl
  have hU : U ∈ stiefelSet ι (Fin k) ℂ := by
    rw [mem_stiefelSet_iff]; ext r s
    rw [← inner_toLp_col_eq_conjTranspose_mul U U r s, hu_col r, hu_col s]
    by_cases hrs : r = s
    · subst hrs
      rw [Matrix.one_apply_eq, inner_self_eq_norm_sq_to_K, hu_norm r, RCLike.ofReal_one, one_pow]
    · rw [Matrix.one_apply_ne hrs]; exact hS_orth hrs (u r) (hu_mem r) (u s) (hu_mem s)
  refine ⟨U, hU, ?_⟩
  rw [trace_conjTranspose_mul_mul_eq_sum_col_inner, ← hz₁, ← hz₂,
    trace_conjTranspose_mul_mul_eq_sum_col_inner A X₁,
    trace_conjTranspose_mul_mul_eq_sum_col_inner A X₂]
  simp only [hu_col]; simp_rw [hu_val, Finset.sum_add_distrib, ← Finset.smul_sum]; rfl

/-- **Weighted Berger convexity**: for positive-definite `B`, `weightedKNumericalRange A B k` is
convex over `ℝ`. -/
theorem convex_weightedKNumericalRange {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℂ} (hB : B.PosDef) (A : Matrix ι ι ℂ) (k : ℕ) :
    Convex ℝ (weightedKNumericalRange A B k) := by
  classical
  rw [weightedKNumericalRange_eq_kNumericalRange_cfcSqrt A hB k]
  exact convex_kNumericalRange _ k

/-- **Subspace-restricted weighted Berger convexity**. -/
theorem convex_subspaceWeightedKNumericalRange {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) {B : Matrix ι ι ℂ} (hB : B.PosDef)
    (A : Matrix ι ι ℂ) (k : ℕ) : Convex ℝ (subspaceWeightedKNumericalRange S A B k) := by
  classical
  obtain ⟨V, hV, hrange⟩ := exists_stiefelSet_range_eq S
  rw [subspaceWeightedKNumericalRange_eq_weightedKNumericalRange_frame A B k hV hrange]
  exact convex_weightedKNumericalRange (posDef_conjTranspose_mul_mul_stiefel hB hV) _ k

end BergerConvexity

/-! ### 3. Planar Sectorial Convexity, Support Envelopes, and Strict Concavity -/

section PlanarSectorial

/-- Directional support function `h_K(θ) = sup_{z ∈ K} Re(e^{-iθ} z)` of `K ⊆ ℂ`. -/
noncomputable def complexSupport (K : Set ℂ) (θ : ℝ) : ℝ :=
  sSup ((fun z : ℂ ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * z).re) '' K)

/-- Definitional expansion of `Matrix.complexSupport`. -/
theorem complexSupport_def (K : Set ℂ) (θ : ℝ) :
    complexSupport K θ =
      sSup ((fun z : ℂ ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * z).re) '' K) := rfl

/-- Directional anti-support function `m_K(θ) = inf_{z ∈ K} Re(e^{-iθ} z)` of `K ⊆ ℂ`. -/
noncomputable def complexAntiSupport (K : Set ℂ) (θ : ℝ) : ℝ :=
  sInf ((fun z : ℂ ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * z).re) '' K)

/-- Definitional expansion of `Matrix.complexAntiSupport`. -/
theorem complexAntiSupport_def (K : Set ℂ) (θ : ℝ) :
    complexAntiSupport K θ =
      sInf ((fun z : ℂ ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * z).re) '' K) := rfl

/-- Real-part expansion of the rotated complex number `exp (-θ * I) * z`. -/
theorem re_exp_neg_mul_I_mul (θ : ℝ) (z : ℂ) :
    (Complex.exp (-(θ : ℂ) * Complex.I) * z).re = z.re * Real.cos θ + z.im * Real.sin θ := by
  have h1 : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; rfl
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma re_exp_neg_mul_I_mul_eq_norm_cos (θ : ℝ) (z : ℂ) :
    (Complex.exp (-(θ : ℂ) * Complex.I) * z).re = ‖z‖ * Real.cos (θ - Complex.arg z) := by
  rw [re_exp_neg_mul_I_mul]
  calc z.re * Real.cos θ + z.im * Real.sin θ
      = (‖z‖ * Real.cos (Complex.arg z)) * Real.cos θ +
          (‖z‖ * Real.sin (Complex.arg z)) * Real.sin θ := by
        rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    _ = ‖z‖ * Real.cos (θ - Complex.arg z) := by rw [Real.cos_sub]; ring

private lemma re_exp_neg_mul_I_mul_le_norm (θ : ℝ) (z : ℂ) :
    (Complex.exp (-(θ : ℂ) * Complex.I) * z).re ≤ ‖z‖ := by
  rw [re_exp_neg_mul_I_mul_eq_norm_cos]
  exact mul_le_of_le_one_right (norm_nonneg z) (Real.cos_le_one _)

private lemma mem_Ioo_arg_of_pos_re_im {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    Complex.arg z ∈ Ioo 0 (Real.pi / 2) := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h0 ↦ ?_,
    lt_of_le_of_ne (Complex.arg_le_pi_div_two_iff.mpr (Or.inl hre.le)) fun hpi2 ↦ ?_⟩
  · linarith [(Complex.arg_eq_zero_iff.mp h0.symm).2]
  · linarith [(Complex.arg_eq_pi_div_two_iff.mp hpi2).1]

private lemma bddAbove_rot_image {K : Set ℂ} (hKc : IsCompact K) (θ : ℝ) :
    BddAbove ((fun z : ℂ ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * z).re) '' K) :=
  (hKc.image (by fun_prop)).bddAbove

private lemma bddBelow_rot_image {K : Set ℂ} (hKc : IsCompact K) (θ : ℝ) :
    BddBelow ((fun z : ℂ ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * z).re) '' K) :=
  (hKc.image (by fun_prop)).bddBelow

private lemma exists_rot_mem_eq_complexSupport {K : Set ℂ} (hKne : K.Nonempty) (hKc : IsCompact K)
    (θ : ℝ) : ∃ z ∈ K, (Complex.exp (-(θ : ℂ) * Complex.I) * z).re = complexSupport K θ := by
  obtain ⟨z, hzK, hz⟩ := hKc.exists_isMaxOn hKne (by fun_prop : Continuous
    (fun z : ℂ ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * z).re)).continuousOn
  exact ⟨z, hzK, le_antisymm (le_csSup (bddAbove_rot_image hKc θ) (mem_image_of_mem _ hzK))
    (csSup_le (hKne.image _) fun _ ⟨w, hw, hr⟩ ↦ hr ▸ hz hw)⟩

private lemma rot_lipschitz_bound {K : Set ℂ} (hKne : K.Nonempty) (hKc : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K, ∀ θ₁ θ₂ : ℝ,
      |(Complex.exp (-(θ₁ : ℂ) * Complex.I) * z).re -
        (Complex.exp (-(θ₂ : ℂ) * Complex.I) * z).re| ≤ 2 * R * |θ₁ - θ₂| := by
  obtain ⟨z₀, _, hz₀_max⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
  refine ⟨‖z₀‖, norm_nonneg _, fun z hz θ₁ θ₂ ↦ ?_⟩
  rw [re_exp_neg_mul_I_mul, re_exp_neg_mul_I_mul]
  have hz_norm : ‖z‖ ≤ ‖z₀‖ := hz₀_max hz
  have hid : z.re * Real.cos θ₁ + z.im * Real.sin θ₁ - (z.re * Real.cos θ₂ + z.im * Real.sin θ₂) =
      z.re * (Real.cos θ₁ - Real.cos θ₂) + z.im * (Real.sin θ₁ - Real.sin θ₂) := by ring
  rw [hid]
  calc |z.re * (Real.cos θ₁ - Real.cos θ₂) + z.im * (Real.sin θ₁ - Real.sin θ₂)|
      ≤ |z.re| * |Real.cos θ₁ - Real.cos θ₂| + |z.im| * |Real.sin θ₁ - Real.sin θ₂| := by
        simpa only [abs_mul] using
          abs_add_le (z.re * (Real.cos θ₁ - Real.cos θ₂)) (z.im * (Real.sin θ₁ - Real.sin θ₂))
    _ ≤ ‖z₀‖ * |θ₁ - θ₂| + ‖z₀‖ * |θ₁ - θ₂| := add_le_add
        (mul_le_mul ((Complex.abs_re_le_norm z).trans hz_norm) (Real.abs_cos_sub_cos_le θ₁ θ₂)
          (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul ((Complex.abs_im_le_norm z).trans hz_norm) (Real.abs_sin_sub_sin_le θ₁ θ₂)
          (abs_nonneg _) (norm_nonneg _))
    _ = 2 * ‖z₀‖ * |θ₁ - θ₂| := by ring

private lemma continuous_of_lipschitz_bound {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hlip : ∀ θ₁ θ₂ : ℝ, f θ₁ ≤ f θ₂ + 2 * R * |θ₁ - θ₂|) : Continuous f := by
  refine Metric.continuous_iff.mpr fun θ₀ ε hε ↦ ⟨ε / (2 * R + 1),
    div_pos hε (by positivity : (0 : ℝ) < 2 * R + 1), fun θ hθ ↦ ?_⟩
  rw [Real.dist_eq] at hθ ⊢
  have h1 := hlip θ θ₀
  have h2 := hlip θ₀ θ; rw [abs_sub_comm θ₀ θ] at h2
  have habs : |f θ - f θ₀| ≤ 2 * R * |θ - θ₀| := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |f θ - f θ₀| ≤ 2 * R * |θ - θ₀| := habs
    _ ≤ (2 * R) * (ε / (2 * R + 1)) := mul_le_mul_of_nonneg_left hθ.le (by positivity)
    _ < (2 * R + 1) * (ε / (2 * R + 1)) := by
        nlinarith [div_pos hε (by positivity : (0 : ℝ) < 2 * R + 1)]
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Continuity of `complexSupport K` for nonempty compact `K`. -/
theorem continuous_complexSupport {K : Set ℂ} (hKne : K.Nonempty) (hKc : IsCompact K) :
    Continuous (complexSupport K) := by
  obtain ⟨R, hR, hlip⟩ := rot_lipschitz_bound hKne hKc
  refine continuous_of_lipschitz_bound hR fun θ₁ θ₂ ↦ csSup_le (hKne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz₂ : (Complex.exp (-(θ₂ : ℂ) * Complex.I) * z).re ≤ complexSupport K θ₂ :=
    le_csSup (bddAbove_rot_image hKc θ₂) (mem_image_of_mem _ hz)
  linarith [(abs_le.mp (hlip z hz θ₁ θ₂)).2]

/-- Continuity of `complexAntiSupport K` for nonempty compact `K`. -/
theorem continuous_complexAntiSupport {K : Set ℂ} (hKne : K.Nonempty) (hKc : IsCompact K) :
    Continuous (complexAntiSupport K) := by
  obtain ⟨R, hR, hlip⟩ := rot_lipschitz_bound hKne hKc
  refine continuous_of_lipschitz_bound hR fun θ₁ θ₂ ↦ ?_
  have hle : complexAntiSupport K θ₁ - 2 * R * |θ₁ - θ₂| ≤ complexAntiSupport K θ₂ := by
    refine le_csInf (hKne.image _) fun _ ⟨z, hz, hr⟩ ↦ ?_
    rw [← hr]
    have hz₁ : complexAntiSupport K θ₁ ≤ (Complex.exp (-(θ₁ : ℂ) * Complex.I) * z).re :=
      csInf_le (bddBelow_rot_image hKc θ₁) (mem_image_of_mem _ hz)
    linarith [(abs_le.mp (hlip z hz θ₁ θ₂)).2]
  linarith

private lemma sectorial_pos_lower_bounds {K : Set ℂ} (hKne : K.Nonempty) (hKc : IsCompact K)
    (hpos : ∀ z ∈ K, 0 < z.re ∧ 0 < z.im) :
    ∃ a₀ b₀ : ℝ, 0 < a₀ ∧ 0 < b₀ ∧ (∀ z ∈ K, a₀ ≤ z.re ∧ b₀ ≤ z.im) ∧
      complexAntiSupport K 0 = a₀ ∧ complexAntiSupport K (Real.pi / 2) = b₀ := by
  obtain ⟨z₁, hz₁K, hz₁⟩ := hKc.exists_isMinOn hKne Complex.continuous_re.continuousOn
  obtain ⟨z₂, hz₂K, hz₂⟩ := hKc.exists_isMinOn hKne Complex.continuous_im.continuousOn
  have hrot0 : ∀ z : ℂ, (Complex.exp (-((0 : ℝ) : ℂ) * Complex.I) * z).re = z.re :=
    fun z ↦ by rw [re_exp_neg_mul_I_mul, Real.cos_zero, Real.sin_zero]; ring
  have hrotpi2 : ∀ z : ℂ,
      (Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * z).re = z.im := fun z ↦ by
    rw [re_exp_neg_mul_I_mul, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  refine ⟨z₁.re, z₂.im, (hpos z₁ hz₁K).1, (hpos z₂ hz₂K).2, fun z hz ↦ ⟨hz₁ hz, hz₂ hz⟩, ?_, ?_⟩
  · refine le_antisymm ?_ (le_csInf (hKne.image _) fun _ ⟨z, hz, hr⟩ ↦ by
        dsimp only at hr; rw [← hr, hrot0]; exact hz₁ hz)
    have hmem := csInf_le (bddBelow_rot_image hKc 0) (mem_image_of_mem _ hz₁K)
    rwa [hrot0] at hmem
  · refine le_antisymm ?_ (le_csInf (hKne.image _) fun _ ⟨z, hz, hr⟩ ↦ by
        dsimp only at hr; rw [← hr, hrotpi2]; exact hz₂ hz)
    have hmem := csInf_le (bddBelow_rot_image hKc (Real.pi / 2)) (mem_image_of_mem _ hz₂K)
    rwa [hrotpi2] at hmem

/-- **Strict concavity of `complexAntiSupport K` on `[0, π / 2]`**. -/
theorem strictConcaveOn_complexAntiSupport_Icc {K : Set ℂ} (hKne : K.Nonempty)
    (hKc : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.re ∧ 0 < z.im) :
    StrictConcaveOn ℝ (Icc 0 (Real.pi / 2)) (complexAntiSupport K) := by
  obtain ⟨a₀, b₀, ha₀, hb₀, hle, -, -⟩ := sectorial_pos_lower_bounds hKne hKc hpos
  let c₀ : ℝ := min a₀ b₀
  have hc₀ : 0 < c₀ := lt_min ha₀ hb₀
  have hunif : ∀ z ∈ K, ∀ θ ∈ Icc 0 (Real.pi / 2),
      c₀ ≤ z.re * Real.cos θ + z.im * Real.sin θ := fun z hz θ hθ ↦ by
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have hsin := Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [Real.pi_pos, hθ.2]⟩
    have hcs1 : 1 ≤ Real.cos θ + Real.sin θ := by
      have hsq : 1 ≤ (Real.cos θ + Real.sin θ) ^ 2 := by
        calc 1 = Real.cos θ ^ 2 + Real.sin θ ^ 2 := (Real.cos_sq_add_sin_sq θ).symm
          _ ≤ Real.cos θ ^ 2 + Real.sin θ ^ 2 + 2 * (Real.cos θ * Real.sin θ) := by
            linarith [mul_nonneg hcos hsin]
          _ = (Real.cos θ + Real.sin θ) ^ 2 := by ring
      nlinarith [add_nonneg hcos hsin]
    calc c₀ ≤ c₀ * Real.cos θ + c₀ * Real.sin θ := by nlinarith
      _ ≤ z.re * Real.cos θ + z.im * Real.sin θ := add_le_add
          (mul_le_mul_of_nonneg_right ((min_le_left a₀ b₀).trans (hle z hz).1) hcos)
          (mul_le_mul_of_nonneg_right ((min_le_right a₀ b₀).trans (hle z hz).2) hsin)
  have hconcave_z : ∀ z ∈ K, ConcaveOn ℝ (Icc 0 (Real.pi / 2))
      (fun θ : ℝ ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * z).re + (c₀ / 2) * θ ^ 2) := by
    intro z hz
    let g : ℝ → ℝ := fun θ ↦ z.re * Real.cos θ + z.im * Real.sin θ + (c₀ / 2) * θ ^ 2
    let g' : ℝ → ℝ := fun θ ↦ -z.re * Real.sin θ + z.im * Real.cos θ + c₀ * θ
    let g'' : ℝ → ℝ := fun θ ↦ -(z.re * Real.cos θ + z.im * Real.sin θ) + c₀
    rw [show (fun θ : ℝ ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * z).re + (c₀ / 2) * θ ^ 2) = g
      from funext fun θ ↦ by rw [re_exp_neg_mul_I_mul]]
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := g') (f'' := g'') (convex_Icc _ _)
      (Continuous.continuousOn (by fun_prop))
      (fun θ _ ↦ ((((Real.hasDerivAt_cos θ).const_mul z.re).fun_add
        ((Real.hasDerivAt_sin θ).const_mul z.im)).fun_add
        ((hasDerivAt_pow 2 θ).const_mul (c₀ / 2))).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring) |>.hasDerivWithinAt)
      (fun θ _ ↦ ((((Real.hasDerivAt_sin θ).const_mul (-z.re)).fun_add
        ((Real.hasDerivAt_cos θ).const_mul z.im)).fun_add
        ((hasDerivAt_id θ).const_mul c₀)).congr_deriv (by ring) |>.hasDerivWithinAt)
      (fun θ hθ ↦ by dsimp only [g'']; linarith [hunif z hz θ (interior_subset hθ)])
  have hstrong : StrongConcaveOn (Icc 0 (Real.pi / 2)) c₀ (complexAntiSupport K) := by
    refine ⟨convex_Icc _ _, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ le_csInf (hKne.image _) ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hcz := (hconcave_z z hz).2 hθ₁ hθ₂ ha hb hab
    have hm₁ : complexAntiSupport K θ₁ ≤ (Complex.exp (-(θ₁ : ℂ) * Complex.I) * z).re :=
      csInf_le (bddBelow_rot_image hKc θ₁) (mem_image_of_mem _ hz)
    have hm₂ : complexAntiSupport K θ₂ ≤ (Complex.exp (-(θ₂ : ℂ) * Complex.I) * z).re :=
      csInf_le (bddBelow_rot_image hKc θ₂) (mem_image_of_mem _ hz)
    have hquad : a * θ₁ ^ 2 + b * θ₂ ^ 2 - (a * θ₁ + b * θ₂) ^ 2 = a * b * (θ₁ - θ₂) ^ 2 := by
      have ha' : a = 1 - b := eq_sub_of_add_eq hab; subst ha'; ring
    have hnorm_sq : ‖θ₁ - θ₂‖ ^ 2 = (θ₁ - θ₂) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    simp only [smul_eq_mul, hnorm_sq] at hcz ⊢
    nlinarith [mul_le_mul_of_nonneg_left hm₁ ha, mul_le_mul_of_nonneg_left hm₂ hb]
  exact hstrong.strictConcaveOn hc₀

/-- Unique global maximizer of `complexAntiSupport K` on `Icc 0 (Real.pi / 2)`. -/
theorem existsUnique_isMaxOn_complexAntiSupport_Icc {K : Set ℂ} (hKne : K.Nonempty)
    (hKc : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.re ∧ 0 < z.im) :
    ∃! θ₁ ∈ Icc 0 (Real.pi / 2),
      IsMaxOn (complexAntiSupport K) (Icc 0 (Real.pi / 2)) θ₁ := by
  have hne : (Icc (0 : ℝ) (Real.pi / 2)).Nonempty := ⟨0, le_rfl, Real.pi_div_two_pos.le⟩
  obtain ⟨θ₁, hθ₁, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_complexAntiSupport hKne hKc).continuousOn
  have hstrict := strictConcaveOn_complexAntiSupport_Icc hKne hKc hpos
  exact ⟨θ₁, ⟨hθ₁, hmax⟩, fun θ' ⟨hθ', hmax'⟩ ↦ hstrict.eq_of_isMaxOn hmax' hmax hθ' hθ₁⟩

private lemma exists_pos_lt_linear_trig (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ t ∈ Ioo 0 (Real.pi / 2), p < p * Real.cos t + q * Real.sin t := by
  let g : ℝ → ℝ := fun t ↦ p * Real.cos t + q * Real.sin t
  have hd : HasDerivAt g q 0 := by
    simpa [g] using
      ((Real.hasDerivAt_cos 0).const_mul p).fun_add ((Real.hasDerivAt_sin 0).const_mul q)
  have htend : Tendsto (fun t ↦ (g t - g 0) / t) (𝓝[>] 0) (𝓝 q) :=
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (s := Ioi 0) 0 fun _ ht ↦ ne_of_gt ht)).congr'
      (Eventually.of_forall fun t ↦ by simp [slope_def_field])
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g 0 < g t := by
    filter_upwards [htend.eventually (lt_mem_nhds hq), self_mem_nhdsWithin] with t hlt ht
    have hdiff_pos : 0 < g t - g 0 := (div_pos_iff_of_pos_right (mem_Ioi.mp ht)).mp hlt
    linarith
  obtain ⟨t, hgt, htIoo⟩ := (hev.and (Ioo_mem_nhdsGT Real.pi_div_two_pos)).exists
  exact ⟨t, htIoo, by simpa [g] using hgt⟩

/-- Any maximizer of `complexAntiSupport K` on `[0, π / 2]` lies in `(0, π / 2)`. -/
theorem mem_Ioo_of_isMaxOn_complexAntiSupport_Icc {K : Set ℂ} (hKne : K.Nonempty)
    (hKc : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.re ∧ 0 < z.im) {θ₁ : ℝ}
    (hθ₁ : θ₁ ∈ Icc 0 (Real.pi / 2))
    (hmax : IsMaxOn (complexAntiSupport K) (Icc 0 (Real.pi / 2)) θ₁) :
    θ₁ ∈ Ioo 0 (Real.pi / 2) := by
  obtain ⟨a₀, b₀, ha₀, hb₀, hle, hm0, hmpi2⟩ := sectorial_pos_lower_bounds hKne hKc hpos
  have hne0 : θ₁ ≠ 0 := by
    rintro rfl
    obtain ⟨t, htIoo, hgt⟩ := exists_pos_lt_linear_trig a₀ hb₀
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, htIoo.1], htIoo.2.le⟩
    have hsin := Real.sin_nonneg_of_mem_Icc ⟨htIoo.1.le, by linarith [Real.pi_pos, htIoo.2]⟩
    have hmt : a₀ * Real.cos t + b₀ * Real.sin t ≤ complexAntiSupport K t := by
      refine le_csInf (hKne.image _) fun _ ⟨z, hz, hr⟩ ↦ ?_
      dsimp only at hr; rw [← hr, re_exp_neg_mul_I_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hle z hz).1 hcos)
        (mul_le_mul_of_nonneg_right (hle z hz).2 hsin)
    have hle_max : complexAntiSupport K t ≤ complexAntiSupport K 0 :=
      hmax (Ioo_subset_Icc_self htIoo)
    linarith
  have hne_pi2 : θ₁ ≠ Real.pi / 2 := by
    intro hpi2; subst hpi2
    obtain ⟨s, hsIoo, hgt⟩ := exists_pos_lt_linear_trig b₀ ha₀
    have htIcc : Real.pi / 2 - s ∈ Icc 0 (Real.pi / 2) :=
      ⟨by linarith [hsIoo.2], by linarith [hsIoo.1]⟩
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hsIoo.1], hsIoo.2.le⟩
    have hsin := Real.sin_nonneg_of_mem_Icc ⟨hsIoo.1.le, by linarith [Real.pi_pos, hsIoo.2]⟩
    have hmt : b₀ * Real.cos s + a₀ * Real.sin s ≤ complexAntiSupport K (Real.pi / 2 - s) := by
      refine le_csInf (hKne.image _) fun _ ⟨z, hz, hr⟩ ↦ ?_
      dsimp only at hr
      rw [← hr, re_exp_neg_mul_I_mul, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      linarith [mul_le_mul_of_nonneg_right (hle z hz).1 hsin,
        mul_le_mul_of_nonneg_right (hle z hz).2 hcos]
    have hle_max : complexAntiSupport K (Real.pi / 2 - s) ≤ complexAntiSupport K (Real.pi / 2) :=
      hmax htIcc
    linarith
  exact ⟨lt_of_le_of_ne hθ₁.1 hne0.symm, lt_of_le_of_ne hθ₁.2 hne_pi2⟩

/-- Unique minimum-norm point of a nonempty compact convex set `K ⊆ ℂ`. -/
theorem existsUnique_min_norm_of_convex {K : Set ℂ} (hKconv : Convex ℝ K) (hKne : K.Nonempty)
    (hKc : IsCompact K) : ∃! z₀ ∈ K, ‖z₀‖ = sInf (norm '' K) := by
  obtain ⟨z₀, hz₀K, hz₀⟩ := hKc.exists_isMinOn hKne continuous_norm.continuousOn
  have hinf : ‖z₀‖ = sInf (norm '' K) :=
    le_antisymm (le_csInf (hKne.image _) fun _ ⟨w, hw, hr⟩ ↦ hr ▸ hz₀ hw)
      (csInf_le (hKc.image continuous_norm).bddBelow (mem_image_of_mem norm hz₀K))
  refine ⟨z₀, ⟨hz₀K, hinf⟩, fun z₁ ⟨hz₁K, hz₁_inf⟩ ↦ ?_⟩
  by_contra hne
  let w : ℂ := (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • z₁
  have hwK : w ∈ K := hKconv hz₀K hz₁K (by norm_num) (by norm_num) (by norm_num)
  have hnormsq_eq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hdiff : 0 < (z₀.re - z₁.re) ^ 2 + (z₀.im - z₁.im) ^ 2 := by
    rw [← Complex.sub_re, ← Complex.sub_im, ← hnormsq_eq]
    exact sq_pos_of_pos (norm_sub_pos_iff.mpr (Ne.symm hne))
  have hpara : ‖w‖ ^ 2 + ((z₀.re - z₁.re) ^ 2 + (z₀.im - z₁.im) ^ 2) / 4 =
      (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) / 2 := by
    rw [hnormsq_eq w, hnormsq_eq z₀, hnormsq_eq z₁]
    simp only [w, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]; ring
  have hz1sq : ‖z₁‖ ^ 2 = ‖z₀‖ ^ 2 := by rw [hz₁_inf.trans hinf.symm]
  have hw_lt : ‖w‖ < ‖z₀‖ := by nlinarith [norm_nonneg w, norm_nonneg z₀]
  have hmin_le : ‖z₀‖ ≤ ‖w‖ := hz₀ hwK
  linarith

/-- At the minimum-norm point `z₀ ∈ K` of a convex first-quadrant set `K`, `θ₁ := Complex.arg z₀`
belongs to `Ioo 0 (Real.pi / 2)`, satisfies `complexAntiSupport K θ₁ = ‖z₀‖`, and maximizes
`complexAntiSupport K` on `Icc 0 (Real.pi / 2)`. -/
theorem isMaxOn_complexAntiSupport_of_min_norm {K : Set ℂ} (hKconv : Convex ℝ K)
    (hKne : K.Nonempty) (hKc : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.re ∧ 0 < z.im)
    {z₀ : ℂ} (hz₀K : z₀ ∈ K) (hz₀_min : ‖z₀‖ = sInf (norm '' K)) :
    Complex.arg z₀ ∈ Ioo 0 (Real.pi / 2) ∧
      complexAntiSupport K (Complex.arg z₀) = ‖z₀‖ ∧
      IsMaxOn (complexAntiSupport K) (Icc 0 (Real.pi / 2)) (Complex.arg z₀) := by
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := (hpos z₀ hz₀K).1; simp [h0] at this
  have harg : Complex.arg z₀ ∈ Ioo 0 (Real.pi / 2) :=
    mem_Ioo_arg_of_pos_re_im (hpos z₀ hz₀K).1 (hpos z₀ hz₀K).2
  have hnormsq_eq : ∀ u : ℂ, ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := fun u ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hle_all : ∀ z ∈ K, ‖z₀‖ ≤ (Complex.exp (-(Complex.arg z₀ : ℂ) * Complex.I) * z).re := by
    intro z hzK
    let S : ℝ := z₀.re * (z.re - z₀.re) + z₀.im * (z.im - z₀.im)
    have hS_nonneg : 0 ≤ S := by
      by_contra hS_neg; push Not at hS_neg
      let t : ℝ := min 1 (-S / (‖z - z₀‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hS_neg) (by positivity))
      have hmin_w : ‖z₀‖ ≤ ‖(1 - t) • z₀ + t • z‖ :=
        hz₀_min ▸ csInf_le (hKc.image continuous_norm).bddBelow (mem_image_of_mem norm
          (hKconv hz₀K hzK (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (by ring)))
      have hsq_le : ‖z₀‖ ^ 2 ≤ ‖(1 - t) • z₀ + t • z‖ ^ 2 := by nlinarith [norm_nonneg z₀]
      have hexp : ‖(1 - t) • z₀ + t • z‖ ^ 2 = ‖z₀‖ ^ 2 + 2 * t * S + t ^ 2 * ‖z - z₀‖ ^ 2 := by
        rw [hnormsq_eq, hnormsq_eq z₀, hnormsq_eq (z - z₀)]
        simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, S]; ring
      have h1 : t * (‖z - z₀‖ ^ 2 + 1) ≤ -S :=
        (le_div_iff₀ (by positivity : 0 < ‖z - z₀‖ ^ 2 + 1)).mp (min_le_right _ _)
      nlinarith [ht_pos]
    have hdot : ‖z₀‖ ^ 2 ≤ z₀.re * z.re + z₀.im * z.im := by
      rw [hnormsq_eq z₀]; dsimp only [S] at hS_nonneg; linarith
    rw [re_exp_neg_mul_I_mul, ← mul_le_mul_iff_right₀ hz₀_pos]
    calc ‖z₀‖ * ‖z₀‖ = ‖z₀‖ ^ 2 := (sq ‖z₀‖).symm
      _ ≤ z₀.re * z.re + z₀.im * z.im := hdot
      _ = (‖z₀‖ * Real.cos (Complex.arg z₀)) * z.re +
            (‖z₀‖ * Real.sin (Complex.arg z₀)) * z.im := by
          rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      _ = ‖z₀‖ * (z.re * Real.cos (Complex.arg z₀) + z.im * Real.sin (Complex.arg z₀)) := by ring
  have hm_eq : complexAntiSupport K (Complex.arg z₀) = ‖z₀‖ := by
    refine le_antisymm ?_ (le_csInf (hKne.image _) fun _ ⟨z, hzK, hr⟩ ↦ hr ▸ hle_all z hzK)
    exact (by rw [re_exp_neg_mul_I_mul_eq_norm_cos, sub_self, Real.cos_zero, mul_one] :
        (Complex.exp (-(Complex.arg z₀ : ℂ) * Complex.I) * z₀).re = ‖z₀‖) ▸
      csInf_le (bddBelow_rot_image hKc _) (mem_image_of_mem _ hz₀K)
  refine ⟨harg, hm_eq, fun θ _ ↦ hm_eq ▸ ?_⟩
  exact (csInf_le (bddBelow_rot_image hKc θ) (mem_image_of_mem _ hz₀K)).trans
    (re_exp_neg_mul_I_mul_le_norm θ z₀)

/-- **Minimax norm identity for convex first-quadrant sets**. -/
theorem sInf_norm_eq_sSup_complexAntiSupport {K : Set ℂ} (hKconv : Convex ℝ K)
    (hKne : K.Nonempty) (hKc : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.re ∧ 0 < z.im) :
    sInf (norm '' K) = sSup (complexAntiSupport K '' Icc 0 (Real.pi / 2)) := by
  obtain ⟨z₀, ⟨hz₀K, hz₀_min⟩, -⟩ := existsUnique_min_norm_of_convex hKconv hKne hKc
  obtain ⟨harg, hm_eq, hmax⟩ :=
    isMaxOn_complexAntiSupport_of_min_norm hKconv hKne hKc hpos hz₀K hz₀_min
  refine le_antisymm ?_ (csSup_le ⟨_, 0, ⟨le_rfl, Real.pi_div_two_pos.le⟩, rfl⟩ ?_)
  · rw [← hz₀_min, ← hm_eq]
    exact le_csSup (isCompact_Icc.image (continuous_complexAntiSupport hKne hKc)).bddAbove
      (mem_image_of_mem _ (Ioo_subset_Icc_self harg))
  · rintro _ ⟨θ, hθ, rfl⟩
    have hle : complexAntiSupport K θ ≤ complexAntiSupport K (Complex.arg z₀) := hmax hθ
    linarith [hz₀_min, hm_eq]

/-- **Maximax norm identity for compact first-quadrant sets**. -/
theorem sSup_norm_eq_sSup_complexSupport {K : Set ℂ} (hKne : K.Nonempty) (hKc : IsCompact K)
    (hpos : ∀ z ∈ K, 0 < z.re ∧ 0 < z.im) :
    sSup (norm '' K) = sSup (complexSupport K '' Icc 0 (Real.pi / 2)) := by
  obtain ⟨z_max, hzK, hz_max⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
  have hsup_eq : ‖z_max‖ = sSup (norm '' K) :=
    le_antisymm (le_csSup (hKc.image continuous_norm).bddAbove (mem_image_of_mem norm hzK))
      (csSup_le (hKne.image _) fun _ ⟨w, hw, hr⟩ ↦ hr ▸ hz_max hw)
  have harg : Complex.arg z_max ∈ Ioo 0 (Real.pi / 2) :=
    mem_Ioo_arg_of_pos_re_im (hpos z_max hzK).1 (hpos z_max hzK).2
  have hatt : sSup (norm '' K) ≤ complexSupport K (Complex.arg z_max) := by
    rw [← hsup_eq]
    have hrot : (Complex.exp (-(Complex.arg z_max : ℂ) * Complex.I) * z_max).re = ‖z_max‖ := by
      rw [re_exp_neg_mul_I_mul_eq_norm_cos, sub_self, Real.cos_zero, mul_one]
    exact hrot ▸ le_csSup (bddAbove_rot_image hKc _) (mem_image_of_mem _ hzK)
  refine le_antisymm ?_ (csSup_le ⟨complexSupport K 0, 0, ⟨le_rfl, Real.pi_div_two_pos.le⟩, rfl⟩ ?_)
  · exact hatt.trans (le_csSup (isCompact_Icc.image (continuous_complexSupport hKne hKc)).bddAbove
      (mem_image_of_mem _ (Ioo_subset_Icc_self harg)))
  · rintro _ ⟨θ, _, rfl⟩
    refine csSup_le (hKne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (re_exp_neg_mul_I_mul_le_norm θ z).trans
      (le_csSup (hKc.image continuous_norm).bddAbove (mem_image_of_mem norm hz))

/-- Maximizers `θ₂ ∈ Icc 0 (Real.pi / 2)` of `complexSupport K` lie in `Ioo 0 (Real.pi / 2)`,
attain `sSup (norm '' K)`, and any `z ∈ K` attaining the support value at `θ₂` satisfies
`‖z‖ = sSup (norm '' K)` and `Complex.arg z = θ₂`. -/
theorem isMaxOn_complexSupport_Icc_props {K : Set ℂ} (hKne : K.Nonempty) (hKc : IsCompact K)
    (hpos : ∀ z ∈ K, 0 < z.re ∧ 0 < z.im) {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Icc 0 (Real.pi / 2))
    (hmax : IsMaxOn (complexSupport K) (Icc 0 (Real.pi / 2)) θ₂) :
    θ₂ ∈ Ioo 0 (Real.pi / 2) ∧ complexSupport K θ₂ = sSup (norm '' K) ∧
      ∀ z ∈ K, (Complex.exp (-(θ₂ : ℂ) * Complex.I) * z).re = complexSupport K θ₂ →
        ‖z‖ = sSup (norm '' K) ∧ Complex.arg z = θ₂ := by
  have hval_eq : complexSupport K θ₂ = sSup (norm '' K) := by
    rw [sSup_norm_eq_sSup_complexSupport hKne hKc hpos]
    refine le_antisymm (le_csSup (isCompact_Icc.image (continuous_complexSupport hKne hKc)).bddAbove
      (mem_image_of_mem _ hθ₂)) (csSup_le ⟨complexSupport K θ₂, θ₂, hθ₂, rfl⟩ ?_)
    rintro _ ⟨θ, hθ, rfl⟩; exact hmax hθ
  have hpoint : ∀ z ∈ K, (Complex.exp (-(θ₂ : ℂ) * Complex.I) * z).re = complexSupport K θ₂ →
      ‖z‖ = sSup (norm '' K) ∧ Complex.arg z = θ₂ := by
    intro z hzK hz_att
    have hz_le : ‖z‖ ≤ sSup (norm '' K) :=
      le_csSup (hKc.image continuous_norm).bddAbove (mem_image_of_mem norm hzK)
    have hcos_le := re_exp_neg_mul_I_mul_le_norm θ₂ z
    have hnorm_eq : ‖z‖ = sSup (norm '' K) := le_antisymm hz_le (by linarith [hval_eq, hz_att])
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := (hpos z hzK).1; simp [h0] at this
    have hcos_eq : Real.cos (θ₂ - Complex.arg z) = 1 := mul_left_cancel₀ hz_pos.ne' <| by
      rw [← re_exp_neg_mul_I_mul_eq_norm_cos, hz_att, hval_eq, hnorm_eq, mul_one]
    have harg_z := mem_Ioo_arg_of_pos_re_im (hpos z hzK).1 (hpos z hzK).2
    have hdiff_lt : -(2 * Real.pi) < θ₂ - Complex.arg z ∧ θ₂ - Complex.arg z < 2 * Real.pi :=
      ⟨by linarith [hθ₂.1, harg_z.2, Real.pi_pos], by linarith [hθ₂.2, harg_z.1, Real.pi_pos]⟩
    have hdiff0 := (Real.cos_eq_one_iff_of_lt_of_lt hdiff_lt.1 hdiff_lt.2).mp hcos_eq
    exact ⟨hnorm_eq, by linarith⟩
  obtain ⟨z_att, hz_attK, hz_att⟩ := exists_rot_mem_eq_complexSupport hKne hKc θ₂
  obtain ⟨_, harg_eq⟩ := hpoint z_att hz_attK hz_att
  exact ⟨harg_eq ▸ mem_Ioo_arg_of_pos_re_im (hpos z_att hz_attK).1 (hpos z_att hz_attK).2,
    hval_eq, hpoint⟩

end PlanarSectorial

/-! ### 4. Subspace Stationarity, Ky Fan Sectorial Envelopes, and Witnesses -/

section SubspaceAndKyFan

/-- The rotated Hermitian pencil `exp (-θ * I) • A + exp (θ * I) • Aᴴ`. -/
def sectorialPencilHerm {ι : Type*} (A : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  Complex.exp (-(θ : ℂ) * Complex.I) • A + Complex.exp ((θ : ℂ) * Complex.I) • Aᴴ

/-- Definitional expansion of `Matrix.sectorialPencilHerm`. -/
theorem sectorialPencilHerm_def {ι : Type*} (A : Matrix ι ι ℂ) (θ : ℝ) :
    A.sectorialPencilHerm θ =
      Complex.exp (-(θ : ℂ) * Complex.I) • A + Complex.exp ((θ : ℂ) * Complex.I) • Aᴴ := rfl

/-- Entrywise expansion of `Matrix.sectorialPencilHerm`. -/
@[simp, grind =]
theorem sectorialPencilHerm_apply {ι : Type*} (A : Matrix ι ι ℂ) (θ : ℝ) (i j : ι) :
    A.sectorialPencilHerm θ i j = Complex.exp (-(θ : ℂ) * Complex.I) * A i j +
      Complex.exp ((θ : ℂ) * Complex.I) * star (A j i) := by simp [sectorialPencilHerm]

/-- At angle `θ = 0`, `Matrix.sectorialPencilHerm A 0 = A + Aᴴ`. -/
@[simp]
theorem sectorialPencilHerm_zero {ι : Type*} (A : Matrix ι ι ℂ) :
    A.sectorialPencilHerm 0 = A + Aᴴ := by simp [sectorialPencilHerm]

/-- `Matrix.sectorialPencilHerm A θ` is Hermitian for every `A` and `θ : ℝ`. -/
theorem isHermitian_sectorialPencilHerm {ι : Type*} (A : Matrix ι ι ℂ) (θ : ℝ) :
    (A.sectorialPencilHerm θ).IsHermitian := by
  have hc1 : star (Complex.exp (-(θ : ℂ) * Complex.I)) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [RCLike.star_def, ← Complex.exp_conj]; simp [map_neg, map_mul]
  have hc2 : star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [RCLike.star_def, ← Complex.exp_conj]; simp [map_mul]
  rw [IsHermitian, sectorialPencilHerm, conjTranspose_add, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_conjTranspose, hc1, hc2, add_comm]

/-- Compression of `sectorialPencilHerm` by any frame `V`. -/
theorem conjTranspose_mul_sectorialPencilHerm_mul {ι κ : Type*} [Fintype ι]
    (V : Matrix ι κ ℂ) (A : Matrix ι ι ℂ) (θ : ℝ) :
    Vᴴ * A.sectorialPencilHerm θ * V = (Vᴴ * A * V).sectorialPencilHerm θ := by
  simp only [sectorialPencilHerm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Exact real-part identity connecting `(exp (-θ * I) * tr(Xᴴ A X)).re` and
`(1 / 2) * tr(Xᴴ * sectorialPencilHerm A θ * X).re`. -/
theorem re_exp_neg_mul_I_trace_eq_half_re_trace_sectorialPencilHerm {ι κ : Type*} [Fintype ι]
    [Fintype κ] (A : Matrix ι ι ℂ) (θ : ℝ) (X : Matrix ι κ ℂ) :
    (Complex.exp (-(θ : ℂ) * Complex.I) * (Xᴴ * A * X).trace).re =
      (1 / 2 : ℝ) * (Xᴴ * A.sectorialPencilHerm θ * X).trace.re := by
  have hc : Complex.exp ((θ : ℂ) * Complex.I) = star (Complex.exp (-(θ : ℂ) * Complex.I)) := by
    rw [RCLike.star_def, ← Complex.exp_conj]; simp [map_neg, map_mul]
  have htr : (Xᴴ * A.sectorialPencilHerm θ * X).trace =
      Complex.exp (-(θ : ℂ) * Complex.I) * (Xᴴ * A * X).trace +
        star (Complex.exp (-(θ : ℂ) * Complex.I) * (Xᴴ * A * X).trace) := by
    rw [sectorialPencilHerm, Matrix.mul_add, Matrix.add_mul, trace_add, Matrix.mul_smul,
      Matrix.smul_mul, trace_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      smul_eq_mul, hc, star_mul, mul_comm (star (Complex.exp _))]
    congr 1
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [htr, Complex.add_re, RCLike.star_def, Complex.conj_re]; ring

/-- **First-order Riemannian stationarity on `subspaceWeightedStiefelSet`**. -/
theorem subspace_weighted_stationarity_of_isLocalExtr {ι : Type*} [Fintype ι]
    {d m : ℕ} {S : Submodule ℂ (EuclideanSpace ℂ ι)} {B : Matrix ι ι ℂ} (hB : B.PosDef)
    (A : Matrix ι ι ℂ) {V : Matrix ι (Fin d) ℂ} (hV : V ∈ stiefelSet ι (Fin d) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin = S) {X₀ : Matrix ι (Fin m) ℂ}
    (hX₀ : X₀ ∈ subspaceWeightedStiefelSet S B (Fin m))
    (hextr : IsLocalExtrOn (fun X : Matrix ι (Fin m) ℂ ↦ ‖(Xᴴ * A * X).trace‖)
      (subspaceWeightedStiefelSet S B (Fin m)) X₀) :
    let P := V * Vᴴ
    let H := star (X₀ᴴ * A * X₀).trace • A + (X₀ᴴ * A * X₀).trace • Aᴴ
    P * (H * X₀ - B * X₀ * (X₀ᴴ * H * X₀)) = 0 ∧
      ∃ Q ∈ unitaryGroup (Fin m) ℂ, ∃ lam : Fin m → ℝ,
        let X₁ := X₀ * Q
        X₁ ∈ subspaceWeightedStiefelSet S B (Fin m) ∧
          P * (H * X₁ - B * X₁ * diagonal (fun j ↦ (lam j : ℂ))) = 0 := by
  classical
  intro P H
  let e := subspaceWeightedStiefelHomeomorph (κ := Fin m) B hV hrange
  let Y₀ : Matrix (Fin d) (Fin m) ℂ := (e.symm ⟨X₀, hX₀⟩).val
  have hY₀ : Y₀ ∈ weightedComplexStiefelSet (Vᴴ * B * V) (Fin m) := (e.symm ⟨X₀, hX₀⟩).property
  have hVY₀ : V * Y₀ = X₀ := congrArg Subtype.val (e.right_inv ⟨X₀, hX₀⟩)
  let A' : Matrix (Fin d) (Fin d) ℂ := Vᴴ * A * V
  let B' : Matrix (Fin d) (Fin d) ℂ := Vᴴ * B * V
  have hextr' : IsLocalExtrOn (fun Y : Matrix (Fin d) (Fin m) ℂ ↦ ‖(Yᴴ * A' * Y).trace‖)
      (weightedComplexStiefelSet B' (Fin m)) Y₀ := by
    let φ : Matrix (Fin d) (Fin m) ℂ → Matrix ι (Fin m) ℂ := fun Y ↦ V * Y
    have hpull := IsLocalExtrOn.comp_continuousOn (s := weightedComplexStiefelSet B' (Fin m))
      (t := subspaceWeightedStiefelSet S B (Fin m)) φ (b := Y₀)
      (by simpa [φ, hVY₀] using hextr) (fun Y hY ↦ (e ⟨Y, hY⟩).property)
      (continuous_const.matrix_mul continuous_id).continuousOn hY₀
    rwa [show ((fun X : Matrix ι (Fin m) ℂ ↦ ‖(Xᴴ * A * X).trace‖) ∘ φ) =
        fun Y : Matrix (Fin d) (Fin m) ℂ ↦ ‖(Yᴴ * A' * Y).trace‖ from funext fun Y ↦ by
      simp only [Function.comp_apply, φ, A', conjTranspose_mul, Matrix.mul_assoc]] at hpull
  obtain ⟨hstatY, Q, hQ_mem, lam, hY₁, hdiagY⟩ := weighted_stationarity_of_isLocalExtr
    (posDef_conjTranspose_mul_mul_stiefel hB hV) A' hY₀ hextr'
  have htr_eq : (Y₀ᴴ * A' * Y₀).trace = (X₀ᴴ * A * X₀).trace := by
    rw [← hVY₀]; simp only [A', conjTranspose_mul, Matrix.mul_assoc]
  let H' : Matrix (Fin d) (Fin d) ℂ := star (Y₀ᴴ * A' * Y₀).trace • A' + (Y₀ᴴ * A' * Y₀).trace • A'ᴴ
  have hH'_eq : H' = Vᴴ * H * V := by
    dsimp only [H', H, A']
    rw [htr_eq, show (Vᴴ * A * V)ᴴ = Vᴴ * Aᴴ * V by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc],
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hY₀H'Y₀ : Y₀ᴴ * H' * Y₀ = X₀ᴴ * H * X₀ := by
    rw [hH'_eq, ← hVY₀]; simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hlift : ∀ (M : Matrix ι (Fin m) ℂ), Vᴴ * M = 0 → P * M = 0 := fun M hM ↦ by
    dsimp only [P]; rw [Matrix.mul_assoc, hM, Matrix.mul_zero]
  refine ⟨hlift _ ?_, Q, hQ_mem, lam, (show X₀ * Q = V * (Y₀ * Q) by
      rw [← hVY₀, Matrix.mul_assoc]) ▸ (e ⟨Y₀ * Q, hY₁⟩).property, hlift _ ?_⟩
  · change H' * Y₀ = B' * Y₀ * (Y₀ᴴ * H' * Y₀) at hstatY
    rw [hY₀H'Y₀, hH'_eq] at hstatY; rw [Matrix.mul_sub, sub_eq_zero]
    calc Vᴴ * (H * X₀) = (Vᴴ * H * V) * Y₀ := by rw [← hVY₀]; simp only [Matrix.mul_assoc]
      _ = B' * Y₀ * (X₀ᴴ * H * X₀) := hstatY
      _ = Vᴴ * (B * X₀ * (X₀ᴴ * H * X₀)) := by rw [← hVY₀]; simp only [B', Matrix.mul_assoc]
  · change H' * (Y₀ * Q) = B' * (Y₀ * Q) * diagonal (fun j ↦ (lam j : ℂ)) at hdiagY
    rw [hH'_eq] at hdiagY; rw [Matrix.mul_sub, sub_eq_zero]
    calc Vᴴ * (H * (X₀ * Q)) = (Vᴴ * H * V) * (Y₀ * Q) := by
          rw [← hVY₀]; simp only [Matrix.mul_assoc]
      _ = B' * (Y₀ * Q) * diagonal (fun j ↦ (lam j : ℂ)) := hdiagY
      _ = Vᴴ * (B * (X₀ * Q) * diagonal (fun j ↦ (lam j : ℂ))) := by
          rw [← hVY₀]; simp only [B', Matrix.mul_assoc]

/-- **Weighted Ky Fan support bridge**. -/
theorem complexSupport_weightedKNumericalRange_eq_half_sum_eigenvalues₀ {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.PosDef) {k : ℕ}
    (hk : k ≤ Fintype.card ι) (θ : ℝ) :
    complexSupport (weightedKNumericalRange A B k) θ =
      (1 / 2 : ℝ) * ∑ i : Fin k,
        (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
          (isHermitian_sectorialPencilHerm A θ) B).eigenvalues₀ (Fin.castLE hk i) := by
  have hH := isHermitian_sectorialPencilHerm A θ
  have hne := (weightedKNumericalRange_nonempty_iff A hB k).mpr hk
  obtain ⟨X_att, hX_att, htr_att⟩ :=
    hB.exists_pencil_conjTranspose_mul_eq_one_re_trace_eq_sum_eigenvalues₀ hH hk
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    dsimp only
    rw [re_exp_neg_mul_I_trace_eq_half_re_trace_sectorialPencilHerm, ← RCLike.re_eq_complex_re]
    exact mul_le_mul_of_nonneg_left
      (hB.re_trace_pencil_le_sum_eigenvalues₀ hH hk (mem_weightedComplexStiefelSet_iff.mp hX))
      (by norm_num)
  · have hmem : (1 / 2 : ℝ) * RCLike.re (X_attᴴ * A.sectorialPencilHerm θ * X_att).trace ∈
        (fun z : ℂ ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * z).re) ''
          weightedKNumericalRange A B k :=
      ⟨(X_attᴴ * A * X_att).trace, ⟨X_att, mem_weightedComplexStiefelSet_iff.mpr hX_att, rfl⟩,
        by simp only [RCLike.re_eq_complex_re,
          re_exp_neg_mul_I_trace_eq_half_re_trace_sectorialPencilHerm]⟩
    rw [← htr_att]
    exact le_csSup (bddAbove_rot_image (isCompact_weightedKNumericalRange A hB k) θ) hmem

/-- **Weighted Ky Fan anti-support bridge**. -/
theorem complexAntiSupport_weightedKNumericalRange_eq_half_sum_rev_eigenvalues₀ {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.PosDef) {k : ℕ}
    (hk : k ≤ Fintype.card ι) (θ : ℝ) :
    complexAntiSupport (weightedKNumericalRange A B k) θ =
      (1 / 2 : ℝ) * ∑ i : Fin k,
        (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
          (isHermitian_sectorialPencilHerm A θ) B).eigenvalues₀ ((Fin.castLE hk i).rev) := by
  have hH := isHermitian_sectorialPencilHerm A θ
  have hne := (weightedKNumericalRange_nonempty_iff A hB k).mpr hk
  obtain ⟨X_att, hX_att, htr_att⟩ :=
    hB.exists_pencil_conjTranspose_mul_eq_one_re_trace_eq_sum_rev_eigenvalues₀ hH hk
  refine le_antisymm ?_ ?_
  · have hmem : (1 / 2 : ℝ) * RCLike.re (X_attᴴ * A.sectorialPencilHerm θ * X_att).trace ∈
        (fun z : ℂ ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * z).re) ''
          weightedKNumericalRange A B k :=
      ⟨(X_attᴴ * A * X_att).trace, ⟨X_att, mem_weightedComplexStiefelSet_iff.mpr hX_att, rfl⟩,
        by simp only [RCLike.re_eq_complex_re,
          re_exp_neg_mul_I_trace_eq_half_re_trace_sectorialPencilHerm]⟩
    rw [← htr_att]
    exact csInf_le (bddBelow_rot_image (isCompact_weightedKNumericalRange A hB k) θ) hmem
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    dsimp only
    rw [re_exp_neg_mul_I_trace_eq_half_re_trace_sectorialPencilHerm, ← RCLike.re_eq_complex_re]
    exact mul_le_mul_of_nonneg_left
      (hB.sum_rev_eigenvalues₀_le_re_trace_pencil hH hk (mem_weightedComplexStiefelSet_iff.mp hX))
      (by norm_num)

/-- **Subspace Ky Fan support bridge** along an isometric frame `V` spanning `S`. -/
theorem complexSupport_subspaceWeightedKNumericalRange_eq_half_sum_eigenvalues₀ {ι : Type*}
    [Fintype ι] {d k : ℕ} {S : Submodule ℂ (EuclideanSpace ℂ ι)} (A : Matrix ι ι ℂ)
    {B : Matrix ι ι ℂ} (hB : B.PosDef) {V : Matrix ι (Fin d) ℂ}
    (hV : V ∈ stiefelSet ι (Fin d) ℂ) (hrange : LinearMap.range V.toEuclideanLin = S)
    (hk : k ≤ d) (θ : ℝ) :
    complexSupport (subspaceWeightedKNumericalRange S A B k) θ =
      (1 / 2 : ℝ) * ∑ i : Fin k,
        (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
          (isHermitian_sectorialPencilHerm (Vᴴ * A * V) θ) (Vᴴ * B * V)).eigenvalues₀
          (Fin.castLE (by simpa using hk) i) := by
  rw [subspaceWeightedKNumericalRange_eq_weightedKNumericalRange_frame A B k hV hrange]
  exact complexSupport_weightedKNumericalRange_eq_half_sum_eigenvalues₀ (Vᴴ * A * V)
    (posDef_conjTranspose_mul_mul_stiefel hB hV) (by simpa using hk) θ

/-- **Subspace Ky Fan anti-support bridge** along an isometric frame `V` spanning `S`. -/
theorem complexAntiSupport_subspaceWeightedKNumericalRange_eq_half_sum_rev_eigenvalues₀ {ι : Type*}
    [Fintype ι] {d k : ℕ} {S : Submodule ℂ (EuclideanSpace ℂ ι)} (A : Matrix ι ι ℂ)
    {B : Matrix ι ι ℂ} (hB : B.PosDef) {V : Matrix ι (Fin d) ℂ}
    (hV : V ∈ stiefelSet ι (Fin d) ℂ) (hrange : LinearMap.range V.toEuclideanLin = S)
    (hk : k ≤ d) (θ : ℝ) :
    complexAntiSupport (subspaceWeightedKNumericalRange S A B k) θ =
      (1 / 2 : ℝ) * ∑ i : Fin k,
        (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
          (isHermitian_sectorialPencilHerm (Vᴴ * A * V) θ) (Vᴴ * B * V)).eigenvalues₀
          ((Fin.castLE (by simpa using hk) i).rev) := by
  rw [subspaceWeightedKNumericalRange_eq_weightedKNumericalRange_frame A B k hV hrange]
  exact complexAntiSupport_weightedKNumericalRange_eq_half_sum_rev_eigenvalues₀ (Vᴴ * A * V)
    (posDef_conjTranspose_mul_mul_stiefel hB hV) (by simpa using hk) θ

private lemma sSup_image_congr {α : Type*} {s : Set α} {f g : α → ℝ} (h : ∀ x, f x = g x) :
    sSup (f '' s) = sSup (g '' s) := by
  congr 1; ext r; simp only [mem_image]
  exact ⟨fun ⟨x, hx, heq⟩ ↦ ⟨x, hx, (h x).symm.trans heq⟩,
    fun ⟨x, hx, heq⟩ ↦ ⟨x, hx, (h x).trans heq⟩⟩

/-- **Weighted minimum-norm sectorial minimax theorem**. -/
theorem weighted_min_norm_eq_max_kyFan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.PosDef) {k : ℕ} (hk : k ≤ Fintype.card ι)
    (hsec : ∀ z ∈ weightedKNumericalRange A B k, 0 < z.re ∧ 0 < z.im) :
    sInf (norm '' weightedKNumericalRange A B k) =
      sSup ((fun θ : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin k,
        (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
          (isHermitian_sectorialPencilHerm A θ) B).eigenvalues₀
          ((Fin.castLE hk i).rev)) '' Icc 0 (Real.pi / 2)) := by
  rw [sInf_norm_eq_sSup_complexAntiSupport (convex_weightedKNumericalRange hB A k)
    ((weightedKNumericalRange_nonempty_iff A hB k).mpr hk)
    (isCompact_weightedKNumericalRange A hB k) hsec]
  exact sSup_image_congr
    (complexAntiSupport_weightedKNumericalRange_eq_half_sum_rev_eigenvalues₀ A hB hk)

/-- **Weighted maximum-norm sectorial maximax theorem**. -/
theorem weighted_max_norm_eq_max_kyFan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.PosDef) {k : ℕ} (hk : k ≤ Fintype.card ι)
    (hsec : ∀ z ∈ weightedKNumericalRange A B k, 0 < z.re ∧ 0 < z.im) :
    sSup (norm '' weightedKNumericalRange A B k) =
      sSup ((fun θ : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin k,
        (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
          (isHermitian_sectorialPencilHerm A θ) B).eigenvalues₀
          (Fin.castLE hk i)) '' Icc 0 (Real.pi / 2)) := by
  rw [sSup_norm_eq_sSup_complexSupport ((weightedKNumericalRange_nonempty_iff A hB k).mpr hk)
    (isCompact_weightedKNumericalRange A hB k) hsec]
  exact sSup_image_congr (complexSupport_weightedKNumericalRange_eq_half_sum_eigenvalues₀ A hB hk)

/-- **Subspace-restricted weighted minimum-norm minimax theorem**. -/
theorem subspaceWeighted_min_norm_eq_max_kyFan {ι : Type*} [Fintype ι] {d k : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.PosDef)
    {V : Matrix ι (Fin d) ℂ} (hV : V ∈ stiefelSet ι (Fin d) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin = S) (hk : k ≤ d)
    (hsec : ∀ z ∈ subspaceWeightedKNumericalRange S A B k, 0 < z.re ∧ 0 < z.im) :
    sInf (norm '' subspaceWeightedKNumericalRange S A B k) =
      sSup ((fun θ : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin k,
        (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
          (isHermitian_sectorialPencilHerm (Vᴴ * A * V) θ) (Vᴴ * B * V)).eigenvalues₀
          ((Fin.castLE (by simpa using hk) i).rev)) '' Icc 0 (Real.pi / 2)) := by
  rw [subspaceWeightedKNumericalRange_eq_weightedKNumericalRange_frame A B k hV hrange] at hsec ⊢
  exact weighted_min_norm_eq_max_kyFan (Vᴴ * A * V)
    (posDef_conjTranspose_mul_mul_stiefel hB hV) (by simpa using hk) hsec

/-- **Subspace-restricted weighted maximum-norm maximax theorem**. -/
theorem subspaceWeighted_max_norm_eq_max_kyFan {ι : Type*} [Fintype ι] {d k : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.PosDef)
    {V : Matrix ι (Fin d) ℂ} (hV : V ∈ stiefelSet ι (Fin d) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin = S) (hk : k ≤ d)
    (hsec : ∀ z ∈ subspaceWeightedKNumericalRange S A B k, 0 < z.re ∧ 0 < z.im) :
    sSup (norm '' subspaceWeightedKNumericalRange S A B k) =
      sSup ((fun θ : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin k,
        (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
          (isHermitian_sectorialPencilHerm (Vᴴ * A * V) θ) (Vᴴ * B * V)).eigenvalues₀
          (Fin.castLE (by simpa using hk) i)) '' Icc 0 (Real.pi / 2)) := by
  rw [subspaceWeightedKNumericalRange_eq_weightedKNumericalRange_frame A B k hV hrange] at hsec ⊢
  exact weighted_max_norm_eq_max_kyFan (Vᴴ * A * V)
    (posDef_conjTranspose_mul_mul_stiefel hB hV) (by simpa using hk) hsec

/-- Open-first-quadrant membership of `weightedKNumericalRange A B k` forces `0 < k`. -/
theorem pos_of_forall_mem_weightedKNumericalRange_pos {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) {k : ℕ}
    (hsec : ∀ z ∈ weightedKNumericalRange A B k, 0 < z.re ∧ 0 < z.im) : 0 < k := by
  by_contra hk0
  obtain rfl : k = 0 := Nat.eq_zero_of_not_pos hk0
  have h0_mem : (0 : ℂ) ∈ weightedKNumericalRange A B 0 :=
    ⟨(0 : Matrix ι (Fin 0) ℂ), by rw [mem_weightedComplexStiefelSet_iff]; ext i; exact i.elim0,
      by simp [Matrix.trace]⟩
  simpa using (hsec 0 h0_mem).1

/-- **Spectral-gap uniqueness for weighted sectorial minimum-norm optimizers**. -/
theorem exists_unitaryGroup_mul_eq_of_weighted_min_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.PosDef) {k : ℕ} (hklt : k < Fintype.card ι)
    (hsec : ∀ z ∈ weightedKNumericalRange A B k, 0 < z.re ∧ 0 < z.im)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc 0 (Real.pi / 2))
    (hmax : IsMaxOn (fun θ : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin k,
      (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (isHermitian_sectorialPencilHerm A θ) B).eigenvalues₀
        ((Fin.castLE hklt.le i).rev)) (Icc 0 (Real.pi / 2)) θ₁)
    (hgap : (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (isHermitian_sectorialPencilHerm A θ₁) B).eigenvalues₀
        ⟨Fintype.card ι - k, Nat.sub_lt (Nat.lt_trans
          (pos_of_forall_mem_weightedKNumericalRange_pos A B hsec) hklt)
          (pos_of_forall_mem_weightedKNumericalRange_pos A B hsec)⟩ <
      (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (isHermitian_sectorialPencilHerm A θ₁) B).eigenvalues₀
        ⟨Fintype.card ι - k - 1, by
          have := pos_of_forall_mem_weightedKNumericalRange_pos A B hsec; omega⟩)
    {X₁ X₂ : Matrix ι (Fin k) ℂ}
    (hX₁ : X₁ ∈ weightedComplexStiefelSet B (Fin k))
    (hX₂ : X₂ ∈ weightedComplexStiefelSet B (Fin k))
    (hmin₁ : ‖(X₁ᴴ * A * X₁).trace‖ = sInf (norm '' weightedKNumericalRange A B k))
    (hmin₂ : ‖(X₂ᴴ * A * X₂).trace‖ = sInf (norm '' weightedKNumericalRange A B k)) :
    ∃ Q ∈ unitaryGroup (Fin k) ℂ, X₂ = X₁ * Q := by
  have hkpos := pos_of_forall_mem_weightedKNumericalRange_pos A B hsec
  have hconv := convex_weightedKNumericalRange hB A k
  have hne := (weightedKNumericalRange_nonempty_iff A hB k).mpr hklt.le
  have hcomp := isCompact_weightedKNumericalRange A hB k
  obtain ⟨z₀, hz₀_prop, hz₀_uniq⟩ := existsUnique_min_norm_of_convex hconv hne hcomp
  have hz₁_eq : (X₁ᴴ * A * X₁).trace = z₀ := hz₀_uniq _ ⟨⟨X₁, hX₁, rfl⟩, hmin₁⟩
  have hz₂_eq : (X₂ᴴ * A * X₂).trace = z₀ := hz₀_uniq _ ⟨⟨X₂, hX₂, rfl⟩, hmin₂⟩
  obtain ⟨harg_mem, hm_eq, harg_max⟩ :=
    isMaxOn_complexAntiSupport_of_min_norm hconv hne hcomp hsec hz₀_prop.1 hz₀_prop.2
  have hθ₁_eq : θ₁ = Complex.arg z₀ :=
    (strictConcaveOn_complexAntiSupport_Icc hne hcomp hsec).eq_of_isMaxOn (fun θ hθ ↦ by
      change complexAntiSupport (weightedKNumericalRange A B k) θ ≤
        complexAntiSupport (weightedKNumericalRange A B k) θ₁
      rw [complexAntiSupport_weightedKNumericalRange_eq_half_sum_rev_eigenvalues₀ A hB hklt.le θ,
        complexAntiSupport_weightedKNumericalRange_eq_half_sum_rev_eigenvalues₀ A hB hklt.le θ₁]
      exact hmax hθ) harg_max hθ₁ (Ioo_subset_Icc_self harg_mem)
  have htr_of : ∀ {X : Matrix ι (Fin k) ℂ}, (Xᴴ * A * X).trace = z₀ →
      RCLike.re (Xᴴ * A.sectorialPencilHerm θ₁ * X).trace =
        ∑ i : Fin k, (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
          (isHermitian_sectorialPencilHerm A θ₁) B).eigenvalues₀ ((Fin.castLE hklt.le i).rev) := by
    intro X hX_eq
    have hhalf : (1 / 2 : ℝ) * (Xᴴ * A.sectorialPencilHerm θ₁ * X).trace.re =
        (1 / 2 : ℝ) * ∑ i : Fin k, (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
          (isHermitian_sectorialPencilHerm A θ₁) B).eigenvalues₀ ((Fin.castLE hklt.le i).rev) := by
      rw [← re_exp_neg_mul_I_trace_eq_half_re_trace_sectorialPencilHerm, hX_eq, hθ₁_eq,
        re_exp_neg_mul_I_mul_eq_norm_cos, sub_self, Real.cos_zero, mul_one, ← hm_eq,
        complexAntiSupport_weightedKNumericalRange_eq_half_sum_rev_eigenvalues₀ A hB hklt.le]
    rw [RCLike.re_eq_complex_re]; linarith
  exact hB.exists_unitaryGroup_mul_eq_of_re_trace_pencil_eq_sum_rev_eigenvalues₀
    (isHermitian_sectorialPencilHerm A θ₁) hkpos hklt hgap
    (mem_weightedComplexStiefelSet_iff.mp hX₁) (mem_weightedComplexStiefelSet_iff.mp hX₂)
    (htr_of hz₁_eq) (htr_of hz₂_eq)

/-- **Spectral-gap uniqueness for weighted sectorial maximum-norm optimizers**. -/
theorem exists_unitaryGroup_mul_eq_of_weighted_max_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.PosDef) {k : ℕ} (hklt : k < Fintype.card ι)
    (hsec : ∀ z ∈ weightedKNumericalRange A B k, 0 < z.re ∧ 0 < z.im)
    {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Icc 0 (Real.pi / 2))
    (hmax : IsMaxOn (fun θ : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin k,
      (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (isHermitian_sectorialPencilHerm A θ) B).eigenvalues₀
        (Fin.castLE hklt.le i)) (Icc 0 (Real.pi / 2)) θ₂)
    (hgap : (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (isHermitian_sectorialPencilHerm A θ₂) B).eigenvalues₀ ⟨k, hklt⟩ <
      (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (isHermitian_sectorialPencilHerm A θ₂) B).eigenvalues₀
        ⟨k - 1, Nat.lt_trans (Nat.sub_lt
          (pos_of_forall_mem_weightedKNumericalRange_pos A B hsec) Nat.one_pos) hklt⟩)
    {X₁ X₂ : Matrix ι (Fin k) ℂ}
    (hX₁ : X₁ ∈ weightedComplexStiefelSet B (Fin k))
    (hX₂ : X₂ ∈ weightedComplexStiefelSet B (Fin k))
    (hmax₁ : ‖(X₁ᴴ * A * X₁).trace‖ = sSup (norm '' weightedKNumericalRange A B k))
    (hmax₂ : ‖(X₂ᴴ * A * X₂).trace‖ = sSup (norm '' weightedKNumericalRange A B k))
    (harg₁ : Complex.arg (X₁ᴴ * A * X₁).trace = θ₂)
    (harg₂ : Complex.arg (X₂ᴴ * A * X₂).trace = θ₂) :
    ∃ Q ∈ unitaryGroup (Fin k) ℂ, X₂ = X₁ * Q := by
  have hkpos := pos_of_forall_mem_weightedKNumericalRange_pos A B hsec
  have hne := (weightedKNumericalRange_nonempty_iff A hB k).mpr hklt.le
  have hcomp := isCompact_weightedKNumericalRange A hB k
  have hval := (isMaxOn_complexSupport_Icc_props hne hcomp hsec hθ₂ fun θ hθ ↦ by
    change complexSupport (weightedKNumericalRange A B k) θ ≤
      complexSupport (weightedKNumericalRange A B k) θ₂
    rw [complexSupport_weightedKNumericalRange_eq_half_sum_eigenvalues₀ A hB hklt.le θ,
      complexSupport_weightedKNumericalRange_eq_half_sum_eigenvalues₀ A hB hklt.le θ₂]
    exact hmax hθ).2.1
  have htr_of : ∀ {X : Matrix ι (Fin k) ℂ},
      ‖(Xᴴ * A * X).trace‖ = sSup (norm '' weightedKNumericalRange A B k) →
      Complex.arg (Xᴴ * A * X).trace = θ₂ →
      RCLike.re (Xᴴ * A.sectorialPencilHerm θ₂ * X).trace =
        ∑ i : Fin k, (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
          (isHermitian_sectorialPencilHerm A θ₂) B).eigenvalues₀ (Fin.castLE hklt.le i) := by
    intro X hnorm harg
    have h1 : (1 / 2 : ℝ) * (Xᴴ * A.sectorialPencilHerm θ₂ * X).trace.re =
        (1 / 2 : ℝ) * ∑ i : Fin k, (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
          (isHermitian_sectorialPencilHerm A θ₂) B).eigenvalues₀ (Fin.castLE hklt.le i) := by
      rw [← re_exp_neg_mul_I_trace_eq_half_re_trace_sectorialPencilHerm,
        re_exp_neg_mul_I_mul_eq_norm_cos, harg, sub_self, Real.cos_zero, mul_one, hnorm, ← hval,
        complexSupport_weightedKNumericalRange_eq_half_sum_eigenvalues₀ A hB hklt.le θ₂]
    rw [RCLike.re_eq_complex_re]; linarith
  exact hB.exists_unitaryGroup_mul_eq_of_re_trace_pencil_eq_sum_eigenvalues₀
    (isHermitian_sectorialPencilHerm A θ₂) hkpos hklt hgap
    (mem_weightedComplexStiefelSet_iff.mp hX₁) (mem_weightedComplexStiefelSet_iff.mp hX₂)
    (htr_of hmax₁ harg₁) (htr_of hmax₂ harg₂)

/-- **Subspace-restricted spectral-gap uniqueness for minimum-norm optimizers**. -/
theorem exists_unitaryGroup_mul_eq_of_subspaceWeighted_min_norm {ι : Type*} [Fintype ι] {d k : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.PosDef)
    {V : Matrix ι (Fin d) ℂ} (hV : V ∈ stiefelSet ι (Fin d) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin = S) (hklt : k < d)
    (hsec : ∀ z ∈ subspaceWeightedKNumericalRange S A B k, 0 < z.re ∧ 0 < z.im)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc 0 (Real.pi / 2))
    (hmax : IsMaxOn (fun θ : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin k,
      (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (isHermitian_sectorialPencilHerm (Vᴴ * A * V) θ) (Vᴴ * B * V)).eigenvalues₀
        ((Fin.castLE (by simpa using hklt.le) i).rev)) (Icc 0 (Real.pi / 2)) θ₁)
    (hkpos : 0 < k := pos_of_forall_mem_weightedKNumericalRange_pos (Vᴴ * A * V) (Vᴴ * B * V)
      (by rwa [← subspaceWeightedKNumericalRange_eq_weightedKNumericalRange_frame A B k hV hrange]))
    (hgap : (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (isHermitian_sectorialPencilHerm (Vᴴ * A * V) θ₁) (Vᴴ * B * V)).eigenvalues₀
        ⟨Fintype.card (Fin d) - k, Nat.sub_lt (Nat.lt_trans hkpos (by simpa using hklt)) hkpos⟩ <
      (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (isHermitian_sectorialPencilHerm (Vᴴ * A * V) θ₁) (Vᴴ * B * V)).eigenvalues₀
        ⟨Fintype.card (Fin d) - k - 1, by simp only [Fintype.card_fin]; omega⟩)
    {X₁ X₂ : Matrix ι (Fin k) ℂ}
    (hX₁ : X₁ ∈ subspaceWeightedStiefelSet S B (Fin k))
    (hX₂ : X₂ ∈ subspaceWeightedStiefelSet S B (Fin k))
    (hmin₁ : ‖(X₁ᴴ * A * X₁).trace‖ = sInf (norm '' subspaceWeightedKNumericalRange S A B k))
    (hmin₂ : ‖(X₂ᴴ * A * X₂).trace‖ = sInf (norm '' subspaceWeightedKNumericalRange S A B k)) :
    ∃ Q ∈ unitaryGroup (Fin k) ℂ, X₂ = X₁ * Q := by
  let e := subspaceWeightedStiefelHomeomorph (κ := Fin k) B hV hrange
  let Y₁ := e.symm ⟨X₁, hX₁⟩; let Y₂ := e.symm ⟨X₂, hX₂⟩
  have hVY₁ : V * Y₁.val = X₁ := congrArg Subtype.val (e.right_inv ⟨X₁, hX₁⟩)
  have hVY₂ : V * Y₂.val = X₂ := congrArg Subtype.val (e.right_inv ⟨X₂, hX₂⟩)
  rw [subspaceWeightedKNumericalRange_eq_weightedKNumericalRange_frame A B k hV hrange]
    at hsec hmin₁ hmin₂
  obtain ⟨Q, hQ, hYQ⟩ := exists_unitaryGroup_mul_eq_of_weighted_min_norm (Vᴴ * A * V)
    (posDef_conjTranspose_mul_mul_stiefel hB hV) (by simpa using hklt) hsec hθ₁ hmax hgap
    Y₁.property Y₂.property (by rw [← conjTranspose_mul_mul_frame_mul, hVY₁, hmin₁])
    (by rw [← conjTranspose_mul_mul_frame_mul, hVY₂, hmin₂])
  exact ⟨Q, hQ, by rw [← hVY₂, hYQ, ← Matrix.mul_assoc, hVY₁]⟩

/-- **Subspace-restricted spectral-gap uniqueness for maximum-norm optimizers**. -/
theorem exists_unitaryGroup_mul_eq_of_subspaceWeighted_max_norm {ι : Type*} [Fintype ι] {d k : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.PosDef)
    {V : Matrix ι (Fin d) ℂ} (hV : V ∈ stiefelSet ι (Fin d) ℂ)
    (hrange : LinearMap.range V.toEuclideanLin = S) (hklt : k < d)
    (hsec : ∀ z ∈ subspaceWeightedKNumericalRange S A B k, 0 < z.re ∧ 0 < z.im)
    {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Icc 0 (Real.pi / 2))
    (hmax : IsMaxOn (fun θ : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin k,
      (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (isHermitian_sectorialPencilHerm (Vᴴ * A * V) θ) (Vᴴ * B * V)).eigenvalues₀
        (Fin.castLE (by simpa using hklt.le) i)) (Icc 0 (Real.pi / 2)) θ₂)
    (hkpos : 0 < k := pos_of_forall_mem_weightedKNumericalRange_pos (Vᴴ * A * V) (Vᴴ * B * V)
      (by rwa [← subspaceWeightedKNumericalRange_eq_weightedKNumericalRange_frame A B k hV hrange]))
    (hgap : (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (isHermitian_sectorialPencilHerm (Vᴴ * A * V) θ₂) (Vᴴ * B * V)).eigenvalues₀
        ⟨k, by simpa using hklt⟩ <
      (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt
        (isHermitian_sectorialPencilHerm (Vᴴ * A * V) θ₂) (Vᴴ * B * V)).eigenvalues₀
        ⟨k - 1, Nat.lt_trans (Nat.sub_lt hkpos Nat.one_pos) (by simpa using hklt)⟩)
    {X₁ X₂ : Matrix ι (Fin k) ℂ}
    (hX₁ : X₁ ∈ subspaceWeightedStiefelSet S B (Fin k))
    (hX₂ : X₂ ∈ subspaceWeightedStiefelSet S B (Fin k))
    (hmax₁ : ‖(X₁ᴴ * A * X₁).trace‖ = sSup (norm '' subspaceWeightedKNumericalRange S A B k))
    (hmax₂ : ‖(X₂ᴴ * A * X₂).trace‖ = sSup (norm '' subspaceWeightedKNumericalRange S A B k))
    (harg₁ : Complex.arg (X₁ᴴ * A * X₁).trace = θ₂)
    (harg₂ : Complex.arg (X₂ᴴ * A * X₂).trace = θ₂) :
    ∃ Q ∈ unitaryGroup (Fin k) ℂ, X₂ = X₁ * Q := by
  let e := subspaceWeightedStiefelHomeomorph (κ := Fin k) B hV hrange
  let Y₁ := e.symm ⟨X₁, hX₁⟩; let Y₂ := e.symm ⟨X₂, hX₂⟩
  have hVY₁ : V * Y₁.val = X₁ := congrArg Subtype.val (e.right_inv ⟨X₁, hX₁⟩)
  have hVY₂ : V * Y₂.val = X₂ := congrArg Subtype.val (e.right_inv ⟨X₂, hX₂⟩)
  rw [subspaceWeightedKNumericalRange_eq_weightedKNumericalRange_frame A B k hV hrange]
    at hsec hmax₁ hmax₂
  obtain ⟨Q, hQ, hYQ⟩ := exists_unitaryGroup_mul_eq_of_weighted_max_norm (Vᴴ * A * V)
    (posDef_conjTranspose_mul_mul_stiefel hB hV) (by simpa using hklt) hsec hθ₂ hmax hgap
    Y₁.property Y₂.property (by rw [← conjTranspose_mul_mul_frame_mul, hVY₁, hmax₁])
    (by rw [← conjTranspose_mul_mul_frame_mul, hVY₂, hmax₂])
    (by rwa [← conjTranspose_mul_mul_frame_mul, hVY₁])
    (by rwa [← conjTranspose_mul_mul_frame_mul, hVY₂])
  exact ⟨Q, hQ, by rw [← hVY₂, hYQ, ← Matrix.mul_assoc, hVY₁]⟩

/-- **Concrete `Fin 3` non-vacuity and separation witness**. -/
theorem exists_sectorial_kNumericalRange_witness_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ,
      (A.kNumericalRange 2).Nonempty ∧ IsCompact (A.kNumericalRange 2) ∧
      Convex ℝ (A.kNumericalRange 2) ∧
      (∀ z ∈ A.kNumericalRange 2, 0 < z.re ∧ 0 < z.im) ∧
      A.kNumericalRange 2 ≠ A.numericalRange ∧
      sInf (norm '' A.kNumericalRange 2) < sSup (norm '' A.kNumericalRange 2) := by
  let d : Fin 3 → ℂ := ![1 + 2 * Complex.I, 2 + Complex.I, 3 + 3 * Complex.I]
  let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal d
  have htr_diag : ∀ {k : ℕ} (U : Matrix (Fin 3) (Fin k) ℂ),
      (Uᴴ * A * U).trace = ∑ i : Fin 3, ((∑ r : Fin k, ‖U i r‖ ^ 2 : ℝ) : ℂ) * d i := by
    intro k U
    simp only [A, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [RCLike.star_def, _root_.mul_comm (starRingEnd ℂ (U i r)) (d i),
        _root_.mul_assoc (d i), _root_.mul_comm (starRingEnd ℂ (U i r)) (U i r),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, _root_.mul_comm (d i)]
  have hw_sum : ∀ {k : ℕ} {U : Matrix (Fin 3) (Fin k) ℂ}, Uᴴ * U = 1 →
      ∑ i : Fin 3, (∑ r : Fin k, ‖U i r‖ ^ 2) = k := fun {k} {U} hU ↦
    Finset.sum_comm.trans <| by
      simp [fun r : Fin k ↦ by
        have hr := congr_arg Complex.re (congr_fun (congr_fun hU r) r)
        simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
          Complex.re_sum, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re] using hr]
  have hsec : ∀ z ∈ A.kNumericalRange 2, 0 < z.re ∧ 0 < z.im := by
    rintro _ ⟨U, hU, rfl⟩; rw [htr_diag]
    have hsum2 := hw_sum (mem_stiefelSet_iff.mp hU)
    have hre_ge : ∀ i : Fin 3, 1 ≤ (d i).re := fun i ↦ by fin_cases i <;> norm_num [d]
    have him_ge : ∀ i : Fin 3, 1 ≤ (d i).im := fun i ↦ by fin_cases i <;> norm_num [d]
    have hw_nn : ∀ i : Fin 3, 0 ≤ ∑ r : Fin 2, ‖U i r‖ ^ 2 :=
      fun i ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have hpos2 : (0 : ℝ) < ∑ i : Fin 3, (∑ r : Fin 2, ‖U i r‖ ^ 2) * 1 := by
      simp only [mul_one, Nat.cast_ofNat] at hsum2 ⊢; linarith
    exact ⟨hpos2.trans_le
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hre_ge i) (hw_nn i)),
      hpos2.trans_le
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (him_ge i) (hw_nn i))⟩
  have h54 : (5 + 4 * Complex.I) ∈ A.kNumericalRange 2 :=
    ⟨Matrix.of fun i j ↦ if i.val = j.val + 1 then (1 : ℂ) else 0, by
        rw [mem_stiefelSet_iff]; ext a b; fin_cases a <;>
        fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
      by rw [htr_diag]; simp only [Fin.sum_univ_three, Fin.sum_univ_two, d]
         norm_num; apply Complex.ext <;> simp <;> ring⟩
  have h54_not : (5 + 4 * Complex.I) ∉ A.numericalRange := by
    rw [← kNumericalRange_one_eq_numericalRange]; rintro ⟨U, hU, htr⟩
    have hsum1 : ∑ i : Fin 3, ∑ r : Fin 1, ‖U i r‖ ^ 2 = 1 := by
      simpa using hw_sum (mem_stiefelSet_iff.mp hU)
    have hre_le : ∀ i : Fin 3, (d i).re ≤ 3 := fun i ↦ by fin_cases i <;> norm_num [d]
    have hre := congr_arg Complex.re htr; rw [htr_diag] at hre
    simp only [Complex.re_sum, Complex.re_ofReal_mul] at hre
    have hle3 : ∑ i : Fin 3, (∑ r : Fin 1, ‖U i r‖ ^ 2) * (d i).re ≤ 3 :=
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hre_le i)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
        (by rw [← Finset.sum_mul, hsum1, one_mul])
    linarith [show (5 + 4 * Complex.I).re = 5 by simp]
  have h33 : (3 + 3 * Complex.I) ∈ A.kNumericalRange 2 :=
    ⟨Matrix.of fun i j ↦ if i.val = j.val then (1 : ℂ) else 0, by
        rw [mem_stiefelSet_iff]; ext a b; fin_cases a <;>
        fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
      by rw [htr_diag]; simp only [Fin.sum_univ_three, Fin.sum_univ_two, d]
         norm_num; apply Complex.ext <;> simp <;> ring⟩
  have hlt_norm : ‖(3 + 3 * Complex.I : ℂ)‖ < ‖(5 + 4 * Complex.I : ℂ)‖ := by
    have hsq : ‖(3 + 3 * Complex.I : ℂ)‖ ^ 2 < ‖(5 + 4 * Complex.I : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im]; norm_num
    nlinarith [norm_nonneg (3 + 3 * Complex.I : ℂ), norm_nonneg (5 + 4 * Complex.I : ℂ)]
  have hcomp := isCompact_kNumericalRange A 2
  have hinf_le := csInf_le (hcomp.image continuous_norm).bddBelow (mem_image_of_mem norm h33)
  have hle_sup := le_csSup (hcomp.image continuous_norm).bddAbove (mem_image_of_mem norm h54)
  refine ⟨A, (A.kNumericalRange_nonempty_iff 2).mpr (by decide), hcomp,
    convex_kNumericalRange A 2, hsec, fun heq ↦ h54_not (heq ▸ h54), by linarith⟩
end SubspaceAndKyFan
end Matrix
