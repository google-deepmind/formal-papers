module

public import PaperLib.Analysis.Spectral.NormalMultiplicity.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Unitary Equivalence Bridges, Convex-Combination Compressions, and Continuous Dilations

This module develops Hilbert-space operator compression and continuous dilation infrastructure
using the canonical unitary equivalence predicate `ContinuousLinearMap.IsUnitarilyEquiv` from
`PaperLib.Analysis.Spectral.NormalMultiplicity.Basic`:

1. **Unitary equivalence compression bridges and isometric subspace compressions**: compression,
   scalar, and adjoint compatibility bridges for `ContinuousLinearMap.IsUnitarilyEquiv`,
   equivalence between subspace compressions (inside an ambient subspace `L`) and isometric
   compressions, closedness of isometric ranges, and isometric embeddings of separable Hilbert
   spaces into infinite-dimensional Hilbert spaces.
2. **Finite `PiLp 2` direct sums and Pokrzywa's convex-combination lemma**: the finite orthogonal
   direct sum `ContinuousLinearMap.piLpDirectSum` and the realization of any convex combination of
   operators unitarily equivalent to `A j` as an isometric (and subspace) compression of
   `piLpDirectSum A`.
3. **Bilateral shifts of infinite multiplicity and continuous Sz.-Nagy–Schäffer compression**: the
   predicate `ContinuousLinearMap.IsBilateralShiftOfInfiniteMultiplicity`, its canonical model
   `ContinuousLinearMap.bilateralShiftInfMult` on `ℓ²(ℤ × ℕ, ℂ)`, and continuous isometric
   compression of any compact family of strict contractions on a separable complex Hilbert space
   onto any bilateral shift of infinite multiplicity.
4. **Two-scalar-block self-adjoint continuous compression**: spectral-interval Loewner bounds and
   continuous isometric compression of any continuous family of self-adjoint operators with
   spectrum in `[a, b]` into the orthogonal sum of two infinite-dimensional scalar blocks with
   levels `a < b`.
5. **Non-vacuity witnesses**: positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)` and
   `ℓ²(ℤ × ℕ, ℂ)`.

## Main declarations

- `ContinuousLinearMap.isUnitarilyEquiv_iff_compression`,
  `ContinuousLinearMap.IsUnitarilyEquiv.smul`,
  `ContinuousLinearMap.IsUnitarilyEquiv.adjoint`: compression, scalar, and adjoint bridges for
  `ContinuousLinearMap.IsUnitarilyEquiv`.
- `ContinuousLinearMap.isClosed_range_of_isometry`,
  `ContinuousLinearMap.exists_subspace_compression_isUnitarilyEquiv_iff_exists_isometry`,
  `ContinuousLinearMap.exists_subspace_compression_isUnitarilyEquiv_iff`,
  `ContinuousLinearMap.exists_linearIsometry_of_separable`: subspace/isometry compression
  correspondence and separable Hilbert-space isometric embeddings.
- `ContinuousLinearMap.piLpDirectSum`, `ContinuousLinearMap.piLpDirectSum_def`,
  `ContinuousLinearMap.piLpDirectSum_apply`, `ContinuousLinearMap.norm_piLpDirectSum_le`,
  `ContinuousLinearMap.adjoint_piLpDirectSum`,
  `ContinuousLinearMap.exists_isometry_compression_convexComb`,
  `ContinuousLinearMap.exists_subspace_compression_convexComb`: finite `PiLp 2` direct sums and
  Pokrzywa's convex-combination compression lemma.
- `ContinuousLinearMap.IsBilateralShiftOfInfiniteMultiplicity`,
  `ContinuousLinearMap.isBilateralShiftOfInfiniteMultiplicity_def`,
  `ContinuousLinearMap.IsBilateralShiftOfInfiniteMultiplicity.of_isUnitarilyEquiv`,
  `ContinuousLinearMap.bilateralShiftInfMultEquiv`, `ContinuousLinearMap.bilateralShiftInfMult`,
  `ContinuousLinearMap.isBilateralShiftOfInfiniteMultiplicity_bilateralShiftInfMult`,
  `ContinuousLinearMap.not_finiteDimensional_lp_int_nat`,
  `ContinuousLinearMap.separableSpace_lp_int_nat`,
  `ContinuousLinearMap.exists_continuous_isometry_compression_bilateralShift`,
  `ContinuousLinearMap.exists_isometry_compression_bilateralShift`: bilateral shifts of infinite
  multiplicity and continuous Sz.-Nagy–Schäffer compressions.
- `ContinuousLinearMap.spectrum_real_subset_Icc_iff_nonneg`,
  `ContinuousLinearMap.spectrum_complex_subset_ofReal_Icc_iff`,
  `ContinuousLinearMap.exists_continuous_isometry_compression_twoScalarBlock`: spectral interval
  bounds and continuous two-scalar-block self-adjoint compressions.
- `ContinuousLinearMap.exists_isUnitarilyEquiv_ne_euclideanFinTwo`,
  `ContinuousLinearMap.not_isUnitarilyEquiv_zero_one_euclideanFinTwo`,
  `ContinuousLinearMap.not_isBilateralShiftOfInfiniteMultiplicity_one`,
  `ContinuousLinearMap.not_isBilateralShiftOfInfiniteMultiplicity_one_euclideanFinTwo`:
  concrete non-vacuity witnesses.

## References

* Vladimir Müller, Yuri Tomilov, *On regularity of compressions and diagonals of operator
  functions*, arXiv:2512.15467 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace Topology

namespace ContinuousLinearMap

/-! ### Section 1: Unitary Equivalence Bridges, Isometric Compressions, and Separable Embeddings -/

section UnitaryEquivBridges

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Unitary equivalence is preserved by scalar multiplication. -/
theorem IsUnitarilyEquiv.smul {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (h : A.IsUnitarilyEquiv B) (c : ℂ) : (c • A).IsUnitarilyEquiv (c • B) := by
  rw [isUnitarilyEquiv_iff] at h ⊢
  obtain ⟨U, hU⟩ := h
  exact ⟨U, fun x ↦ by simp [map_smul, hU x]⟩

variable [CompleteSpace E] [CompleteSpace F]

/-- On complex Hilbert spaces, `A.IsUnitarilyEquiv B` holds if and only if `B` equals the
compression `A.compression (U : F →L[ℂ] E)` for a linear isometric equivalence
`U : F ≃ₗᵢ[ℂ] E`. -/
theorem isUnitarilyEquiv_iff_compression (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    A.IsUnitarilyEquiv B ↔ ∃ U : F ≃ₗᵢ[ℂ] E, A.compression (U : F →L[ℂ] E) = B := by
  rw [isUnitarilyEquiv_iff]
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨U.symm, ?_⟩
    ext y
    rw [compression_def, LinearIsometryEquiv.adjoint_eq_symm]
    simpa using hU (U.symm y)
  · rintro ⟨U, rfl⟩
    refine ⟨U.symm, fun x ↦ ?_⟩
    rw [compression_def, LinearIsometryEquiv.adjoint_eq_symm]
    simp

/-- Unitary equivalence is preserved by taking Hilbert-space adjoints. -/
theorem IsUnitarilyEquiv.adjoint {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (h : A.IsUnitarilyEquiv B) :
    (ContinuousLinearMap.adjoint A).IsUnitarilyEquiv (ContinuousLinearMap.adjoint B) := by
  obtain ⟨U, rfl⟩ := (isUnitarilyEquiv_iff_compression A B).mp h
  exact (isUnitarilyEquiv_iff_compression _ _).mpr
    ⟨U, (adjoint_compression A (U : F →L[ℂ] E)).symm⟩

end UnitaryEquivBridges

section SubspaceCompression

variable {𝕜 X H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The range of an isometric continuous linear map out of a complete Hilbert space is closed. -/
theorem isClosed_range_of_isometry {V : X →L[𝕜] H} (hV : Isometry V) :
    IsClosed (LinearMap.range (V : X →ₗ[𝕜] H) : Set H) := by
  have heq : (LinearMap.range (V : X →ₗ[𝕜] H) : Set H) = Set.range V := by
    ext y; simp
  rw [heq]
  exact hV.isClosedEmbedding.isClosed_range

end SubspaceCompression

section SubspaceCompressionℂ

variable {X H : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator `D` on `X` is unitarily equivalent to the compression of `A : H →L[ℂ] H`
to a closed subspace `M ≤ L` if and only if `D = A.compression V` for an isometry `V : X →L[ℂ] H`
whose range lies in `L`. -/
theorem exists_subspace_compression_isUnitarilyEquiv_iff_exists_isometry
    (A : H →L[ℂ] H) (D : X →L[ℂ] X) (L : Submodule ℂ H) :
    (∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
        M ≤ L ∧
          (have : CompleteSpace M := hM.completeSpace_coe
           (A.compression M.subtypeL).IsUnitarilyEquiv D)) ↔
      ∃ V : X →L[ℂ] H, Isometry V ∧ (∀ x, V x ∈ L) ∧ A.compression V = D := by
  constructor
  · rintro ⟨M, hM, hML, hEq⟩
    have : CompleteSpace M := hM.completeSpace_coe
    obtain ⟨U, hU⟩ := (isUnitarilyEquiv_iff_compression (A.compression M.subtypeL) D).mp hEq
    refine ⟨M.subtypeL ∘L (U : X →L[ℂ] M), M.subtypeₗᵢ.isometry.comp U.isometry,
      fun x ↦ hML (U x).property, ?_⟩
    rw [compression_comp]
    exact hU
  · rintro ⟨V, hV, hVL, hVD⟩
    let M : Submodule ℂ H := LinearMap.range (V : X →ₗ[ℂ] H)
    have hM : IsClosed (M : Set H) := isClosed_range_of_isometry hV
    have hML : M ≤ L := by rintro _ ⟨x, rfl⟩; exact hVL x
    have : CompleteSpace M := hM.completeSpace_coe
    refine ⟨M, hM, hML, ?_⟩
    let U : X ≃ₗᵢ[ℂ] M :=
      { LinearEquiv.ofInjective (V : X →ₗ[ℂ] H) hV.injective with
        norm_map' := fun x ↦ (AddMonoidHomClass.isometry_iff_norm V).mp hV x }
    refine (isUnitarilyEquiv_iff_compression (A.compression M.subtypeL) D).mpr ⟨U, ?_⟩
    rw [← compression_comp]
    have hcomp : M.subtypeL ∘L (U : X →L[ℂ] M) = V := by ext x; rfl
    rw [hcomp, hVD]

/-- A bounded operator `D` on `X` is unitarily equivalent to the compression of `A : H →L[ℂ] H`
to some closed subspace `M` if and only if `D = A.compression V` for an isometry
`V : X →L[ℂ] H`. -/
theorem exists_subspace_compression_isUnitarilyEquiv_iff
    (A : H →L[ℂ] H) (D : X →L[ℂ] X) :
    (∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
        have : CompleteSpace M := hM.completeSpace_coe
        (A.compression M.subtypeL).IsUnitarilyEquiv D) ↔
      ∃ V : X →L[ℂ] H, Isometry V ∧ A.compression V = D := by
  simpa using exists_subspace_compression_isUnitarilyEquiv_iff_exists_isometry A D ⊤

end SubspaceCompressionℂ

section SeparableEmbedding

private theorem countable_of_orthonormal_of_separableSpace {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [TopologicalSpace.SeparableSpace E]
    {v : ι → E} (hv : Orthonormal 𝕜 v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i ↦ Metric.ball (v i) (1 / 2)) ?_
    (fun _ ↦ Metric.isOpen_ball)
    (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  intro i j hij
  change Disjoint (Metric.ball (v i) (1 / 2)) (Metric.ball (v j) (1 / 2))
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hdist_lt : dist (v i) (v j) < 1 := by
    calc dist (v i) (v j) ≤ dist (v i) z + dist z (v j) := dist_triangle _ _ _
      _ = dist z (v i) + dist z (v j) := by rw [dist_comm]
      _ < 1 / 2 + 1 / 2 := add_lt_add hzi hzj
      _ = 1 := by norm_num
  have hdist_sq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) (v i) (-v j)
        (by rw [inner_neg_right, hv.2 hij, neg_zero]),
      norm_neg, hv.1 i, hv.1 j]
    norm_num
  nlinarith [dist_nonneg (x := v i) (y := v j)]

private theorem infinite_of_hilbertBasis_of_not_finite {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (b : HilbertBasis ι 𝕜 E) (hinf : ¬ FiniteDimensional 𝕜 E) : Infinite ι := by
  refine not_finite_iff_infinite.mp fun hfin ↦ hinf ?_
  have : Fintype ι := Fintype.ofFinite ι
  let f : E →ₗ[𝕜] (ι → 𝕜) :=
    { toFun := fun x i ↦ b.repr x i
      map_add' := fun x y ↦ funext fun i ↦ by simp
      map_smul' := fun c x ↦ funext fun i ↦ by simp }
  have hf : Function.Injective f := fun x y h ↦
    b.repr.injective (lp.ext (funext fun i ↦ congrFun h i))
  exact Module.Finite.of_injective f hf

/-- Every separable Hilbert space `X` (finite- or infinite-dimensional) admits a linear isometry
into any infinite-dimensional Hilbert space `Z` over the same scalar field `𝕜`. -/
theorem exists_linearIsometry_of_separable {𝕜 X Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]
    (hZ : ¬ FiniteDimensional 𝕜 Z) :
    Nonempty (X →ₗᵢ[𝕜] Z) := by
  obtain ⟨ιX, bX, -⟩ := exists_hilbertBasis 𝕜 X
  obtain ⟨ιZ, bZ, -⟩ := exists_hilbertBasis 𝕜 Z
  have hcount : Countable ιX := countable_of_orthonormal_of_separableSpace bX.orthonormal
  have hinfZ : Infinite ιZ := infinite_of_hilbertBasis_of_not_finite bZ hZ
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ιX
  let f : ιX ↪ ιZ := (⟨g, hg⟩ : ιX ↪ ℕ).trans (Infinite.natEmbedding ιZ)
  have horth : Orthonormal 𝕜 (fun i : ιX ↦ bZ (f i)) := bZ.orthonormal.comp f f.injective
  exact ⟨horth.orthogonalFamily.linearIsometry.comp bX.repr.toLinearIsometry⟩

end SeparableEmbedding

/-! ### Section 2: Finite `PiLp 2` Direct Sum and Pokrzywa's Compression Lemma -/

section PiLpDirectSum

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι]

/-- Finite `ℓ²`-direct sum of bounded operators `A : ι → (H →L[𝕜] H)` acting coordinatewise on
`PiLp 2 (fun _ : ι ↦ H)`. -/
def piLpDirectSum (A : ι → (H →L[𝕜] H)) :
    PiLp 2 (fun _ : ι ↦ H) →L[𝕜] PiLp 2 (fun _ : ι ↦ H) :=
  let C : NNReal := Finset.univ.sup fun i ↦ ‖A i‖₊
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ A i (x i))
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        ext i
        exact map_add (A i) (x i) (y i)
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective 2
        ext i
        exact map_smul (A i) c (x i) }
    (C : ℝ)
    fun x ↦ by
      have hle : ∀ i, ‖A i‖ ≤ (C : ℝ) := fun i ↦ by
        exact_mod_cast Finset.le_sup (f := fun j ↦ ‖A j‖₊) (Finset.mem_univ i)
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg C.coe_nonneg (norm_nonneg _)),
        mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖A i (x i)‖ ^ 2 ≤ (C : ℝ) ^ 2 * ‖x i‖ ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((A i).le_opNorm (x i) |>.trans (mul_le_mul_of_nonneg_right (hle i) (norm_nonneg _))) 2

/-- Unfolding lemma for `ContinuousLinearMap.piLpDirectSum`. -/
theorem piLpDirectSum_def (A : ι → (H →L[𝕜] H)) (x : PiLp 2 (fun _ : ι ↦ H)) :
    piLpDirectSum A x = WithLp.toLp 2 (fun i ↦ A i (x i)) := by
  rfl

/-- Coordinate evaluation of `ContinuousLinearMap.piLpDirectSum`. -/
@[simp, grind =]
theorem piLpDirectSum_apply (A : ι → (H →L[𝕜] H)) (x : PiLp 2 (fun _ : ι ↦ H)) (i : ι) :
    piLpDirectSum A x i = A i (x i) := by
  rfl

/-- Operator norm bound for `ContinuousLinearMap.piLpDirectSum` from a uniform coordinatewise
bound. -/
theorem norm_piLpDirectSum_le (A : ι → (H →L[𝕜] H)) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i, ‖A i‖ ≤ C) :
    ‖piLpDirectSum A‖ ≤ C := by
  refine opNorm_le_bound _ hC fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)),
    mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [piLpDirectSum_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((A i).le_opNorm (x i) |>.trans (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))) 2

/-- The Hilbert-space adjoint of `ContinuousLinearMap.piLpDirectSum A` is the direct sum of the
coordinate adjoints. -/
@[simp, grind =]
theorem adjoint_piLpDirectSum [CompleteSpace H] (A : ι → (H →L[𝕜] H)) :
    ContinuousLinearMap.adjoint (piLpDirectSum A) =
      piLpDirectSum (fun i ↦ ContinuousLinearMap.adjoint (A i)) := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp only [PiLp.inner_apply, piLpDirectSum_apply, adjoint_inner_left]

end PiLpDirectSum

section Pokrzywa

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Pokrzywa's convex-combination compression lemma (isometry form).**
Given bounded operators `A, A' : Fin n → (H →L[ℂ] H)` with `(A j).IsUnitarilyEquiv (A' j)`
for each `j`, and convex weights `α : Fin n → ℝ` with `0 ≤ α j` and `∑ j, α j = 1`, there exists
an isometry `V : H →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H)` such that
`(piLpDirectSum A).compression V = ∑ j, (α j : ℂ) • A' j`. -/
theorem exists_isometry_compression_convexComb {n : ℕ}
    (A A' : Fin n → (H →L[ℂ] H)) (hEq : ∀ j, (A j).IsUnitarilyEquiv (A' j))
    (α : Fin n → ℝ) (hα_nonneg : ∀ j, 0 ≤ α j) (hα_sum : ∑ j, α j = 1) :
    ∃ V : H →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H),
      Isometry V ∧ (piLpDirectSum A).compression V = ∑ j, (α j : ℂ) • A' j := by
  have hEq' : ∀ j, ∃ U : H ≃ₗᵢ[ℂ] H, (A j).compression (U : H →L[ℂ] H) = A' j :=
    fun j ↦ (isUnitarilyEquiv_iff_compression (A j) (A' j)).mp (hEq j)
  choose U hU using hEq'
  let Vlin : H →ₗ[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ (Real.sqrt (α j) : ℂ) • U j x)
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2; ext j
        change (Real.sqrt (α j) : ℂ) • U j (x + y) =
          (Real.sqrt (α j) : ℂ) • U j x + (Real.sqrt (α j) : ℂ) • U j y
        rw [map_add, smul_add]
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective 2; ext j
        change (Real.sqrt (α j) : ℂ) • U j (c • x) = c • ((Real.sqrt (α j) : ℂ) • U j x)
        rw [map_smul, smul_comm] }
  have hnorm : ∀ x : H, ‖Vlin x‖ = ‖x‖ := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    change ∑ j : Fin n, ‖(Real.sqrt (α j) : ℂ) • U j x‖ ^ 2 = ‖x‖ ^ 2
    have hterm : ∀ j : Fin n, ‖(Real.sqrt (α j) : ℂ) • U j x‖ ^ 2 = α j * ‖x‖ ^ 2 := fun j ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hα_nonneg j), LinearIsometryEquiv.norm_map]
    simp_rw [hterm, ← Finset.sum_mul, hα_sum, one_mul]
  let V : H →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
    Vlin.mkContinuous 1 fun x ↦ by rw [one_mul, hnorm x]
  refine ⟨V, (AddMonoidHomClass.isometry_iff_norm V).mpr hnorm, ?_⟩
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [inner_compression_apply, PiLp.inner_apply, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ⟪(Real.sqrt (α j) : ℂ) • U j y, A j ((Real.sqrt (α j) : ℂ) • U j x)⟫_ℂ =
    ⟪y, ((α j : ℂ) • A' j) x⟫_ℂ
  have hcomp_j : ⟪U j y, A j (U j x)⟫_ℂ = ⟪y, A' j x⟫_ℂ := by
    rw [← hU j, inner_compression_apply]; rfl
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (hα_nonneg j), hcomp_j, smul_apply, inner_smul_right]

/-- **Pokrzywa's convex-combination compression lemma (subspace form).**
Any convex combination `∑ j, (α j : ℂ) • A' j` of operators unitarily equivalent to `A j` is
unitarily equivalent to the compression of `piLpDirectSum A` to a closed subspace of
`PiLp 2 (fun _ : Fin n ↦ H)`. -/
theorem exists_subspace_compression_convexComb {n : ℕ}
    (A A' : Fin n → (H →L[ℂ] H)) (hEq : ∀ j, (A j).IsUnitarilyEquiv (A' j))
    (α : Fin n → ℝ) (hα_nonneg : ∀ j, 0 ≤ α j) (hα_sum : ∑ j, α j = 1) :
    ∃ (M : Submodule ℂ (PiLp 2 (fun _ : Fin n ↦ H)))
      (hM : IsClosed (M : Set (PiLp 2 (fun _ : Fin n ↦ H)))),
      have : CompleteSpace M := hM.completeSpace_coe
      ((piLpDirectSum A).compression M.subtypeL).IsUnitarilyEquiv
        (∑ j, (α j : ℂ) • A' j) :=
  (exists_subspace_compression_isUnitarilyEquiv_iff (piLpDirectSum A)
      (∑ j, (α j : ℂ) • A' j)).mpr
    (exists_isometry_compression_convexComb A A' hEq α hα_nonneg hα_sum)

end Pokrzywa

/-! ### Section 3: Bilateral Shifts and Continuous Sz.-Nagy–Schäffer Compression -/

section BilateralShift

/-- A bounded operator `U : Y →L[ℂ] Y` on a complex inner product space is a *bilateral shift of
infinite multiplicity* if `U` is implemented by a unitary operator `Ue : Y ≃ₗᵢ[ℂ] Y` possessing a
closed infinite-dimensional wandering subspace `Z` whose translates `Ue ^ j (Z)` (`j : ℤ`) are
pairwise orthogonal and span a dense subspace of `Y`. -/
def IsBilateralShiftOfInfiniteMultiplicity {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] (U : Y →L[ℂ] Y) : Prop :=
  ∃ (Ue : Y ≃ₗᵢ[ℂ] Y) (Z : Submodule ℂ Y),
    (Ue : Y →L[ℂ] Y) = U ∧
    IsClosed (Z : Set Y) ∧
    ¬ FiniteDimensional ℂ Z ∧
    (Pairwise fun j k : ℤ ↦
      Submodule.IsOrtho (Z.map (Ue ^ j).toLinearMap) (Z.map (Ue ^ k).toLinearMap)) ∧
    (⨆ j : ℤ, Z.map (Ue ^ j).toLinearMap).topologicalClosure = ⊤

/-- Unfolding lemma for `ContinuousLinearMap.IsBilateralShiftOfInfiniteMultiplicity`. -/
theorem isBilateralShiftOfInfiniteMultiplicity_def {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] (U : Y →L[ℂ] Y) :
    IsBilateralShiftOfInfiniteMultiplicity U ↔
      ∃ (Ue : Y ≃ₗᵢ[ℂ] Y) (Z : Submodule ℂ Y),
        (Ue : Y →L[ℂ] Y) = U ∧
        IsClosed (Z : Set Y) ∧
        ¬ FiniteDimensional ℂ Z ∧
        (Pairwise fun j k : ℤ ↦
          Submodule.IsOrtho (Z.map (Ue ^ j).toLinearMap) (Z.map (Ue ^ k).toLinearMap)) ∧
        (⨆ j : ℤ, Z.map (Ue ^ j).toLinearMap).topologicalClosure = ⊤ :=
  Iff.rfl

/-- Any complex inner product space carrying a bilateral shift of infinite multiplicity is
infinite-dimensional. -/
theorem IsBilateralShiftOfInfiniteMultiplicity.not_finiteDimensional {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {U : Y →L[ℂ] Y}
    (hU : IsBilateralShiftOfInfiniteMultiplicity U) : ¬ FiniteDimensional ℂ Y := by
  obtain ⟨_, Z, -, -, hZinf, -, -⟩ := hU
  intro hYfin
  exact hZinf inferInstance

private lemma linearIsometryEquiv_conj_zpow {Y Y' : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y']
    (Ue : Y ≃ₗᵢ[ℂ] Y) (V : Y' ≃ₗᵢ[ℂ] Y) (j : ℤ) :
    (V.trans (Ue.trans V.symm)) ^ j = V.trans ((Ue ^ j).trans V.symm) := by
  induction j using Int.induction_on with
  | zero => ext x; simp
  | succ n ih =>
    rw [zpow_add_one, ih]; ext x; simp [LinearIsometryEquiv.coe_mul, zpow_add_one]
  | pred n ih =>
    rw [zpow_sub_one, ih]; ext x; simp [LinearIsometryEquiv.coe_mul, zpow_sub_one]

/-- Being a bilateral shift of infinite multiplicity is preserved under unitary equivalence. -/
theorem IsBilateralShiftOfInfiniteMultiplicity.of_isUnitarilyEquiv {Y Y' : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y']
    {U : Y →L[ℂ] Y} {U' : Y' →L[ℂ] Y'}
    (hU : IsBilateralShiftOfInfiniteMultiplicity U) (hEq : U.IsUnitarilyEquiv U') :
    IsBilateralShiftOfInfiniteMultiplicity U' := by
  obtain ⟨Ue, Z, hUe, hZcl, hZinf, horth, hdense⟩ := hU
  rw [isUnitarilyEquiv_iff] at hEq
  obtain ⟨W, hW⟩ := hEq
  let V : Y' ≃ₗᵢ[ℂ] Y := W.symm
  let Ue' : Y' ≃ₗᵢ[ℂ] Y' := V.trans (Ue.trans V.symm)
  let Z' : Submodule ℂ Y' := Z.map V.symm.toLinearMap
  have hmap_eq : ∀ j : ℤ,
      Z'.map (Ue' ^ j).toLinearMap = (Z.map (Ue ^ j).toLinearMap).map V.symm.toLinearMap := by
    intro j
    rw [linearIsometryEquiv_conj_zpow]
    ext y'
    simp only [Z', Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(Ue ^ j) z, ⟨z, hz, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨V.symm z, ⟨z, hz, rfl⟩, by simp⟩
  refine ⟨Ue', Z', ?_, ?_, ?_, ?_, ?_⟩
  · ext y'
    have hy' : Ue (W.symm y') = U (W.symm y') := DFunLike.congr_fun hUe (W.symm y')
    simp [Ue', V, hy', hW (W.symm y')]
  · have hset : (Z' : Set Y') = V ⁻¹' (Z : Set Y) := by
      ext y'
      simp only [Z', SetLike.mem_coe, Submodule.mem_map, Set.mem_preimage,
        LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy, V.apply_symm_apply]; exact hz,
        fun hy ↦ ⟨V y', hy, V.symm_apply_apply y'⟩⟩
    rw [hset]
    exact hZcl.preimage V.continuous
  · intro hZ'fin
    apply hZinf
    let eZ : Z ≃ₗ[ℂ] Z' :=
      LinearEquiv.ofBijective
        ((V.symm.toLinearMap.domRestrict Z).codRestrict Z' fun z ↦ ⟨z.val, z.property, rfl⟩)
        ⟨fun z₁ z₂ h ↦ Subtype.ext (V.symm.injective (congrArg Subtype.val h)),
          fun ⟨_, z, hz, rfl⟩ ↦ ⟨⟨z, hz⟩, rfl⟩⟩
    exact Module.Finite.equiv eZ.symm
  · intro j k hjk u hu v hv
    rw [hmap_eq j] at hu
    rw [hmap_eq k] at hv
    obtain ⟨u₀, hu₀, rfl⟩ := Submodule.mem_map.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Submodule.mem_map.mp hv
    simpa only [LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.inner_map_map] using (horth hjk).symm.inner_eq hv₀ hu₀
  · rw [eq_top_iff]
    intro y' _
    have hy : V y' ∈ closure ((⨆ j : ℤ, Z.map (Ue ^ j).toLinearMap : Submodule ℂ Y) : Set Y) := by
      rw [← Submodule.topologicalClosure_coe, hdense]; trivial
    rw [mem_closure_iff] at hy
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff]
    intro Uopen hUopen hy'U
    obtain ⟨w, hwU, hwS⟩ := hy (V.symm ⁻¹' Uopen) (hUopen.preimage V.symm.continuous)
      (by simpa using hy'U)
    refine ⟨V.symm w, hwU, ?_⟩
    have hle : (⨆ j : ℤ, Z.map (Ue ^ j).toLinearMap).map V.symm.toLinearMap ≤
        ⨆ j : ℤ, Z'.map (Ue' ^ j).toLinearMap := by
      rw [Submodule.map_iSup]
      refine iSup_le fun j ↦ ?_
      rw [← hmap_eq j]
      exact le_iSup (fun m : ℤ ↦ Z'.map (Ue' ^ m).toLinearMap) j
    exact hle ⟨w, hwS, rfl⟩

private lemma memℓp_shift_int_nat (x : lp (fun _ : ℤ × ℕ ↦ ℂ) 2) (d : ℤ) :
    Memℓp (fun p : ℤ × ℕ ↦ x (p.1 + d, p.2)) 2 := by
  have h := (lp.memℓp x).indicator_comp (s := Set.univ) (g := fun p : ℤ × ℕ ↦ (p.1 + d, p.2))
    fun p₁ _ p₂ _ h ↦ Prod.ext (add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2
  rwa [Set.indicator_univ] at h

/-- Canonical unitary bilateral right-shift of infinite multiplicity on `ℓ²(ℤ × ℕ, ℂ)`, acting by
`(bilateralShiftInfMultEquiv x) (j, k) = x (j - 1, k)`. -/
def bilateralShiftInfMultEquiv :
    lp (fun _ : ℤ × ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ × ℕ ↦ ℂ) 2 :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x ↦ ⟨fun p ↦ x (p.1 - 1, p.2), by
        change Memℓp (fun p : ℤ × ℕ ↦ x (p.1 - 1, p.2)) 2
        simpa only [sub_eq_add_neg] using memℓp_shift_int_nat x (-1)⟩
      invFun := fun x ↦ ⟨fun p ↦ x (p.1 + 1, p.2), memℓp_shift_int_nat x 1⟩
      left_inv := fun x ↦ by ext ⟨j, k⟩; simp
      right_inv := fun x ↦ by ext ⟨j, k⟩; simp
      map_add' := fun x y ↦ by ext ⟨j, k⟩; rfl
      map_smul' := fun c x ↦ by ext ⟨j, k⟩; rfl }
    (fun x ↦ lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := fun p : ℤ × ℕ ↦ (p.1 - 1, p.2))
      (fun _ _ _ _ h ↦ Prod.ext (sub_left_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      fun _ ↦ by simp)
    (fun x ↦ lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := fun p : ℤ × ℕ ↦ (p.1 + 1, p.2))
      (fun _ _ _ _ h ↦ Prod.ext (add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      fun _ ↦ by simp)

/-- Coordinate evaluation of `ContinuousLinearMap.bilateralShiftInfMultEquiv`. -/
@[simp, grind =]
theorem bilateralShiftInfMultEquiv_apply (x : lp (fun _ : ℤ × ℕ ↦ ℂ) 2) (j : ℤ) (k : ℕ) :
    bilateralShiftInfMultEquiv x (j, k) = x (j - 1, k) := by
  rfl

/-- Coordinate evaluation of the inverse of `ContinuousLinearMap.bilateralShiftInfMultEquiv`. -/
@[simp, grind =]
theorem bilateralShiftInfMultEquiv_symm_apply (x : lp (fun _ : ℤ × ℕ ↦ ℂ) 2) (j : ℤ) (k : ℕ) :
    bilateralShiftInfMultEquiv.symm x (j, k) = x (j + 1, k) := by
  rfl

/-- Canonical bounded bilateral shift of infinite multiplicity on `ℓ²(ℤ × ℕ, ℂ)`. -/
def bilateralShiftInfMult :
    lp (fun _ : ℤ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℕ ↦ ℂ) 2 :=
  (bilateralShiftInfMultEquiv : lp (fun _ : ℤ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℕ ↦ ℂ) 2)

/-- Unfolding lemma for `ContinuousLinearMap.bilateralShiftInfMult`. -/
theorem bilateralShiftInfMult_def :
    bilateralShiftInfMult =
      (bilateralShiftInfMultEquiv : lp (fun _ : ℤ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℕ ↦ ℂ) 2) := by
  rfl

/-- Coordinate evaluation of `ContinuousLinearMap.bilateralShiftInfMult`. -/
@[simp, grind =]
theorem bilateralShiftInfMult_apply (x : lp (fun _ : ℤ × ℕ ↦ ℂ) 2) (j : ℤ) (k : ℕ) :
    bilateralShiftInfMult x (j, k) = x (j - 1, k) := by
  rfl

private lemma bilateralShiftInfMultEquiv_zpow_apply (m : ℤ) (x : lp (fun _ : ℤ × ℕ ↦ ℂ) 2)
    (j : ℤ) (k : ℕ) :
    (bilateralShiftInfMultEquiv ^ m) x (j, k) = x (j - m, k) := by
  induction m using Int.induction_on generalizing x j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, LinearIsometryEquiv.coe_mul, Function.comp_apply, ih,
      bilateralShiftInfMultEquiv_apply, show j - (n : ℤ) - 1 = j - ((n : ℤ) + 1) by omega]
  | pred n ih =>
    rw [zpow_sub_one, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      LinearIsometryEquiv.coe_inv, ih, bilateralShiftInfMultEquiv_symm_apply,
      show j - -(n : ℤ) + 1 = j - (-(n : ℤ) - 1) by omega]

/-- The canonical operator `bilateralShiftInfMult` on `ℓ²(ℤ × ℕ, ℂ)` is a bilateral shift of
infinite multiplicity. -/
theorem isBilateralShiftOfInfiniteMultiplicity_bilateralShiftInfMult :
    IsBilateralShiftOfInfiniteMultiplicity bilateralShiftInfMult := by
  let Z : Submodule ℂ (lp (fun _ : ℤ × ℕ ↦ ℂ) 2) :=
    { carrier := {x | ∀ p : ℤ × ℕ, p.1 ≠ 0 → x p = 0}
      add_mem' := fun {x y} hx hy p hp ↦ by simp [hx p hp, hy p hp]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c {x} hx p hp ↦ by simp [hx p hp] }
  refine ⟨bilateralShiftInfMultEquiv, Z, rfl, ?_, ?_, ?_, ?_⟩
  · have hset : (Z : Set (lp (fun _ : ℤ × ℕ ↦ ℂ) 2)) =
        ⋂ p : {q : ℤ × ℕ // q.1 ≠ 0},
          (lp.evalCLM ℂ (fun _ : ℤ × ℕ ↦ ℂ) 2 p.val) ⁻¹' {0} := by
      ext x; simp [Z]
    rw [hset]
    exact isClosed_iInter fun p ↦ isClosed_singleton.preimage (lp.evalCLM ℂ _ 2 p.val).continuous
  · intro hZfin
    let e : ℕ → Z := fun k ↦ ⟨lp.single 2 (0, k) (1 : ℂ), fun p hp ↦ by
      rw [lp.single_apply]
      exact Pi.single_eq_of_ne (fun h ↦ hp (congrArg Prod.fst h)) _⟩
    have he_li : LinearIndependent ℂ e := by
      have hcomp : Z.subtype ∘ e = fun k : ℕ ↦ lp.single 2 (0, k) (1 : ℂ) := rfl
      refine LinearIndependent.of_comp Z.subtype ?_
      rw [hcomp]
      exact (lp.linearIndependent_single_one (ι := ℤ × ℕ) (𝕜 := ℂ) (p := 2)).comp
        (fun k : ℕ ↦ ((0 : ℤ), k)) fun k₁ k₂ h ↦ congrArg Prod.snd h
    have : Finite ℕ := he_li.finite
    exact not_finite ℕ
  · intro j k hjk u hu v hv
    obtain ⟨u₀, hu₀, rfl⟩ := Submodule.mem_map.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Submodule.mem_map.mp hv
    rw [lp.inner_eq_tsum]
    have hterm : ∀ p : ℤ × ℕ,
        ⟪(bilateralShiftInfMultEquiv ^ k).toLinearMap v₀ p,
          (bilateralShiftInfMultEquiv ^ j).toLinearMap u₀ p⟫_ℂ = 0 := by
      rintro ⟨i, n⟩
      change ⟪(bilateralShiftInfMultEquiv ^ k) v₀ (i, n),
        (bilateralShiftInfMultEquiv ^ j) u₀ (i, n)⟫_ℂ = 0
      rw [bilateralShiftInfMultEquiv_zpow_apply, bilateralShiftInfMultEquiv_zpow_apply]
      by_cases hij : i = j
      · subst hij
        rw [hv₀ (i - k, n) (sub_ne_zero.mpr hjk), inner_zero_left]
      · rw [hu₀ (i - j, n) (sub_ne_zero.mpr hij), inner_zero_right]
    simp_rw [hterm]
    exact tsum_zero
  · rw [eq_top_iff]
    intro x _
    have hsingle_mem : ∀ (p : ℤ × ℕ) (c : ℂ),
        lp.single 2 p c ∈ ⨆ j : ℤ, Z.map (bilateralShiftInfMultEquiv ^ j).toLinearMap := by
      intro ⟨j, k⟩ c
      refine Submodule.mem_iSup_of_mem j ?_
      refine ⟨lp.single 2 (0, k) c, fun q hq ↦ ?_, ?_⟩
      · rw [lp.single_apply]
        exact Pi.single_eq_of_ne (fun h ↦ hq (congrArg Prod.fst h)) _
      · ext ⟨i, n⟩
        change (bilateralShiftInfMultEquiv ^ j) (lp.single 2 (0, k) c) (i, n) =
          (lp.single (E := fun _ : ℤ × ℕ ↦ ℂ) 2 (j, k) c) (i, n)
        rw [bilateralShiftInfMultEquiv_zpow_apply, lp.single_apply, lp.single_apply]
        by_cases h : (i, n) = (j, k)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          simp
        · have h' : (i - j, n) ≠ (0, k) := fun h0 ↦
            h (Prod.ext (sub_eq_zero.mp (Prod.mk.inj h0).1) (Prod.mk.inj h0).2)
          rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h]
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff]
    intro U hU hxU
    have hlim : Filter.Tendsto (fun s : Finset (ℤ × ℕ) ↦ ∑ p ∈ s, lp.single 2 p (x p))
        Filter.atTop (𝓝 x) := lp.hasSum_single (by norm_num) x
    obtain ⟨s, hs⟩ := (hlim.eventually (hU.mem_nhds hxU)).exists
    exact ⟨∑ p ∈ s, lp.single 2 p (x p), hs, Submodule.sum_mem _ fun p _ ↦ hsingle_mem p (x p)⟩

/-- The complex Hilbert space `ℓ²(ℤ × ℕ, ℂ)` is infinite-dimensional. -/
theorem not_finiteDimensional_lp_int_nat :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℤ × ℕ ↦ ℂ) 2) :=
  isBilateralShiftOfInfiniteMultiplicity_bilateralShiftInfMult.not_finiteDimensional

/-- The complex Hilbert space `ℓ²(ℤ × ℕ, ℂ)` is separable. -/
theorem separableSpace_lp_int_nat :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℤ × ℕ ↦ ℂ) 2) :=
  lp.separableSpace (by norm_num)

private lemma defect_nonneg_of_norm_le_one {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] {T : X →L[ℂ] X} (hT : ‖T‖ ≤ 1) :
    0 ≤ (1 : X →L[ℂ] X) - star T * T := by
  rw [nonneg_iff_isPositive]
  refine ⟨isSelfAdjoint_iff_isSymmetric.mp ?_, fun x ↦ ?_⟩
  · change star ((1 : X →L[ℂ] X) - star T * T) = 1 - star T * T
    rw [star_sub, star_one, star_mul, star_star]
  · change 0 ≤ RCLike.re ⟪((1 : X →L[ℂ] X) - star T * T) x, x⟫_ℂ
    rw [sub_apply, one_apply_eq_self, mul_apply_eq_comp, inner_sub_left, star_eq_adjoint,
      adjoint_inner_left, map_sub, inner_self_eq_norm_sq, inner_self_eq_norm_sq, sub_nonneg]
    have hx : ‖T x‖ ≤ ‖x‖ := (T.le_opNorm x).trans
      (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg x))
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2

private lemma norm_sqrt_defect_le_one {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] {T : X →L[ℂ] X} (hT : ‖T‖ ≤ 1) :
    ‖CFC.sqrt ((1 : X →L[ℂ] X) - star T * T)‖ ≤ 1 := by
  have hpos : 0 ≤ (1 : X →L[ℂ] X) - star T * T := defect_nonneg_of_norm_le_one hT
  let Δ := CFC.sqrt ((1 : X →L[ℂ] X) - star T * T)
  have hΔ_sa : IsSelfAdjoint Δ := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hΔ_sq : Δ * Δ = 1 - star T * T := CFC.sqrt_mul_sqrt_self _ hpos
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hnorm_sq : ‖Δ x‖ ^ 2 = ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by
    have hre : RCLike.re ⟪Δ x, Δ x⟫_ℂ = RCLike.re ⟪x, ((1 : X →L[ℂ] X) - star T * T) x⟫_ℂ := by
      rw [← hΔ_sq, mul_apply_eq_comp, ← adjoint_inner_right Δ x (Δ x), ← star_eq_adjoint,
        hΔ_sa.star_eq]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hre, sub_apply, one_apply_eq_self, mul_apply_eq_comp,
      inner_sub_right, star_eq_adjoint, adjoint_inner_right, map_sub,
      inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖T x‖]

private lemma norm_pow_le_of_norm_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] {T : X →L[ℂ] X} {r : ℝ}
    (hr : 0 ≤ r) (hT : ‖T‖ ≤ r) (j : ℕ) : ‖T ^ j‖ ≤ r ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hT (norm_nonneg _) (pow_nonneg hr _))

private lemma defect_inner_eq {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {W₀ : X →L[ℂ] Y} (hW₀ : Isometry W₀) {D : X →L[ℂ] X} (hD : ‖D‖ ≤ 1) (u v : X) :
    ⟪W₀ (CFC.sqrt ((1 : X →L[ℂ] X) - star D * D) u),
      W₀ (CFC.sqrt ((1 : X →L[ℂ] X) - star D * D) v)⟫_ℂ = ⟪u, v⟫_ℂ - ⟪D u, D v⟫_ℂ := by
  let Δ := CFC.sqrt ((1 : X →L[ℂ] X) - star D * D)
  have hΔ_sa : IsSelfAdjoint Δ := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hΔ_sq : Δ * Δ = 1 - star D * D := CFC.sqrt_mul_sqrt_self _ (defect_nonneg_of_norm_le_one hD)
  rw [(LinearMap.norm_map_iff_inner_map_map W₀).mp
      ((AddMonoidHomClass.isometry_iff_norm W₀).mp hW₀) (Δ u) (Δ v),
    ← adjoint_inner_right Δ u (Δ v), ← star_eq_adjoint, hΔ_sa.star_eq,
    ← mul_apply_eq_comp, hΔ_sq, sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    inner_sub_right, star_eq_adjoint, adjoint_inner_right]

private lemma tendsto_inner_pow_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] {D : X →L[ℂ] X} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hDr : ‖D‖ ≤ r) (u v : X) :
    Filter.Tendsto (fun N : ℕ ↦ ⟪(D ^ N) u, (D ^ N) v⟫_ℂ) Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (show Filter.Tendsto (fun N : ℕ ↦ (r ^ N * ‖u‖) * (r ^ N * ‖v‖)) Filter.atTop (𝓝 0) by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ‖u‖).mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ‖v‖))
  calc ‖⟪(D ^ N) u, (D ^ N) v⟫_ℂ‖ ≤ ‖(D ^ N) u‖ * ‖(D ^ N) v‖ := norm_inner_le_norm _ _
    _ ≤ (‖D ^ N‖ * ‖u‖) * (‖D ^ N‖ * ‖v‖) :=
        mul_le_mul ((D ^ N).le_opNorm u) ((D ^ N).le_opNorm v) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (r ^ N * ‖u‖) * (r ^ N * ‖v‖) := by
        gcongr
        · exact norm_pow_le_of_norm_le hr0 hDr N
        · exact norm_pow_le_of_norm_le hr0 hDr N

private lemma szNagy_isometry_and_compression {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {Ue : Y ≃ₗᵢ[ℂ] Y} {Z : Submodule ℂ Y} {U : Y →L[ℂ] Y} (hUe : (Ue : Y →L[ℂ] Y) = U)
    (horth : Pairwise fun j k : ℤ ↦
      Submodule.IsOrtho (Z.map (Ue ^ j).toLinearMap) (Z.map (Ue ^ k).toLinearMap))
    {W₀ : X →L[ℂ] Y} (hW₀_iso : Isometry W₀) (hW₀_mem : ∀ x, W₀ x ∈ Z)
    {D : X →L[ℂ] X} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hDr : ‖D‖ ≤ r)
    (hsum : Summable fun j : ℕ ↦
      (((Ue ^ (-(j : ℤ)) : Y ≃ₗᵢ[ℂ] Y) : Y →L[ℂ] Y) ∘L W₀) ∘L
        (CFC.sqrt ((1 : X →L[ℂ] X) - star D * D) * D ^ j)) :
    let W := ∑' j : ℕ, (((Ue ^ (-(j : ℤ)) : Y ≃ₗᵢ[ℂ] Y) : Y →L[ℂ] Y) ∘L W₀) ∘L
      (CFC.sqrt ((1 : X →L[ℂ] X) - star D * D) * D ^ j)
    Isometry W ∧ U.compression W = D := by
  have hD1 : ‖D‖ ≤ 1 := hDr.trans hr1.le
  let Δ := CFC.sqrt ((1 : X →L[ℂ] X) - star D * D)
  let term : ℕ → (X →L[ℂ] Y) := fun j ↦
    (((Ue ^ (-(j : ℤ)) : Y ≃ₗᵢ[ℂ] Y) : Y →L[ℂ] Y) ∘L W₀) ∘L (Δ * D ^ j)
  let W := ∑' j : ℕ, term j
  have hmem : ∀ (j : ℕ) (x : X), term j x ∈ Z.map (Ue ^ (-(j : ℤ))).toLinearMap := fun j x ↦
    ⟨W₀ ((Δ * D ^ j) x), hW₀_mem _, rfl⟩
  have hUterm : ∀ (k : ℕ) (y : X), U (term k y) = (Ue ^ (1 - (k : ℤ))) (W₀ ((Δ * D ^ k) y)) :=
    fun k y ↦ by
      have hpow : Ue * Ue ^ (-(k : ℤ)) = Ue ^ (1 - (k : ℤ)) := by
        rw [← zpow_one_add, sub_eq_add_neg]
      calc U (term k y) = Ue ((Ue ^ (-(k : ℤ))) (W₀ ((Δ * D ^ k) y))) := by rw [← hUe]; rfl
        _ = (Ue * Ue ^ (-(k : ℤ))) (W₀ ((Δ * D ^ k) y)) := rfl
        _ = (Ue ^ (1 - (k : ℤ))) (W₀ ((Δ * D ^ k) y)) := by rw [hpow]
  have hlim : ∀ x : X, Filter.Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, term j x)
      Filter.atTop (𝓝 (W x)) := fun x ↦
    ((ContinuousLinearMap.apply ℂ Y x).hasSum hsum.hasSum).tendsto_sum_nat
  refine ⟨(AddMonoidHomClass.isometry_iff_norm W).mpr fun x ↦ ?_, ?_⟩
  · have hpartial : ∀ N : ℕ,
        ⟪∑ j ∈ Finset.range N, term j x, ∑ k ∈ Finset.range N, term k x⟫_ℂ =
          ⟪x, x⟫_ℂ - ⟪(D ^ N) x, (D ^ N) x⟫_ℂ := fun N ↦ by
      rw [sum_inner]
      have hrow : ∀ j ∈ Finset.range N,
          ⟪term j x, ∑ k ∈ Finset.range N, term k x⟫_ℂ =
            ⟪(D ^ j) x, (D ^ j) x⟫_ℂ - ⟪(D ^ (j + 1)) x, (D ^ (j + 1)) x⟫_ℂ := fun j hj ↦ by
        rw [inner_sum, Finset.sum_eq_single j]
        · change ⟪(Ue ^ (-(j : ℤ))) (W₀ (Δ ((D ^ j) x))),
              (Ue ^ (-(j : ℤ))) (W₀ (Δ ((D ^ j) x)))⟫_ℂ = _
          rw [LinearIsometryEquiv.inner_map_map, defect_inner_eq hW₀_iso hD1]
          simp [pow_succ']
        · exact fun k _ hkj ↦
            (horth (show -(j : ℤ) ≠ -(k : ℤ) by omega)).inner_eq (hmem j x) (hmem k x)
        · exact fun hjn ↦ absurd hj hjn
      rw [Finset.sum_congr rfl hrow]
      simpa using Finset.sum_range_sub' (fun j : ℕ ↦ ⟪(D ^ j) x, (D ^ j) x⟫_ℂ) N
    have hlim_rhs : Filter.Tendsto (fun N : ℕ ↦ ⟪x, x⟫_ℂ - ⟪(D ^ N) x, (D ^ N) x⟫_ℂ)
        Filter.atTop (𝓝 ⟪x, x⟫_ℂ) := by
      simpa using tendsto_const_nhds.sub (tendsto_inner_pow_zero hr0 hr1 hDr x x)
    have hinner_eq : ⟪W x, W x⟫_ℂ = ⟪x, x⟫_ℂ :=
      tendsto_nhds_unique ((hlim x).inner (hlim x)) (by simpa only [← hpartial] using hlim_rhs)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner_eq]
  · ext y
    refine ext_inner_left ℂ fun x ↦ ?_
    rw [inner_compression_apply]
    have hlim_Uy : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), U (term k y))
        Filter.atTop (𝓝 (U (W y))) :=
      ((U.hasSum ((ContinuousLinearMap.apply ℂ Y y).hasSum hsum.hasSum)).tendsto_sum_nat).comp
        (Filter.tendsto_add_atTop_nat 1)
    have hpartial : ∀ N : ℕ,
        ⟪∑ j ∈ Finset.range N, term j x, ∑ k ∈ Finset.range (N + 1), U (term k y)⟫_ℂ =
          ⟪x, D y⟫_ℂ - ⟪(D ^ N) x, (D ^ N) (D y)⟫_ℂ := fun N ↦ by
      rw [sum_inner]
      have hrow : ∀ j ∈ Finset.range N,
          ⟪term j x, ∑ k ∈ Finset.range (N + 1), U (term k y)⟫_ℂ =
            ⟪(D ^ j) x, (D ^ j) (D y)⟫_ℂ - ⟪(D ^ (j + 1)) x, (D ^ (j + 1)) (D y)⟫_ℂ := fun j hj ↦ by
        rw [inner_sum, Finset.sum_eq_single (j + 1)]
        · rw [hUterm (j + 1) y, show (1 : ℤ) - ((j + 1 : ℕ) : ℤ) = -(j : ℤ) by omega]
          change ⟪(Ue ^ (-(j : ℤ))) (W₀ (Δ ((D ^ j) x))),
              (Ue ^ (-(j : ℤ))) (W₀ (Δ ((D ^ (j + 1)) y)))⟫_ℂ = _
          rw [LinearIsometryEquiv.inner_map_map, defect_inner_eq hW₀_iso hD1]
          have h1 : (D ^ (j + 1)) y = (D ^ j) (D y) := by rw [pow_succ, mul_apply_eq_comp]
          have h2 : D ((D ^ j) (D y)) = (D ^ (j + 1)) (D y) := by
            rw [← mul_apply_eq_comp, ← pow_succ']
          have h3 : D ((D ^ j) x) = (D ^ (j + 1)) x := by rw [← mul_apply_eq_comp, ← pow_succ']
          rw [h1, h2, h3]
        · intro k _ hkj
          have hmk : U (term k y) ∈ Z.map (Ue ^ (1 - (k : ℤ))).toLinearMap := by
            rw [hUterm k y]; exact ⟨W₀ ((Δ * D ^ k) y), hW₀_mem _, rfl⟩
          exact (horth (show -(j : ℤ) ≠ 1 - (k : ℤ) by omega)).inner_eq (hmem j x) hmk
        · exact fun hj1 ↦
            absurd (Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hj) 1)) hj1
      rw [Finset.sum_congr rfl hrow]
      simpa using Finset.sum_range_sub' (fun j : ℕ ↦ ⟪(D ^ j) x, (D ^ j) (D y)⟫_ℂ) N
    have hlim_rhs : Filter.Tendsto (fun N : ℕ ↦ ⟪x, D y⟫_ℂ - ⟪(D ^ N) x, (D ^ N) (D y)⟫_ℂ)
        Filter.atTop (𝓝 ⟪x, D y⟫_ℂ) := by
      simpa using tendsto_const_nhds.sub (tendsto_inner_pow_zero hr0 hr1 hDr x (D y))
    exact tendsto_nhds_unique ((hlim x).inner hlim_Uy) (by simpa only [← hpartial] using hlim_rhs)

/-- **Continuous Sz.-Nagy–Schäffer compression onto a bilateral shift of infinite multiplicity.**
Let `K` be a compact topological space, `X` a separable complex Hilbert space (finite- or
infinite-dimensional), `U : Y →L[ℂ] Y` a bilateral shift of infinite multiplicity, and
`D : C(K, X →L[ℂ] X)` a continuous family of strict contractions (`‖D t‖ < 1` for all `t : K`).
Then there exists a continuous family of isometries `W : C(K, X →L[ℂ] Y)` such that
`U.compression (W t) = D t` for all `t : K`. -/
theorem exists_continuous_isometry_compression_bilateralShift
    {K X Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {U : Y →L[ℂ] Y} (hU : IsBilateralShiftOfInfiniteMultiplicity U)
    (D : C(K, X →L[ℂ] X)) (hD : ∀ t : K, ‖D t‖ < 1) :
    ∃ W : C(K, X →L[ℂ] Y), (∀ t : K, Isometry (W t)) ∧ (∀ t : K, U.compression (W t) = D t) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · exact ⟨ContinuousMap.const K 0, fun t ↦ IsEmpty.elim hK t, fun t ↦ IsEmpty.elim hK t⟩
  obtain ⟨Ue, Z, hUe, hZcl, hZinf, horth, -⟩ := hU
  have : CompleteSpace Z := hZcl.completeSpace_coe
  obtain ⟨W₀_sub⟩ := exists_linearIsometry_of_separable (𝕜 := ℂ) (X := X) (Z := Z) hZinf
  let W₀ : X →L[ℂ] Y := Z.subtypeL ∘L W₀_sub.toContinuousLinearMap
  have hW₀_iso : Isometry W₀ := Z.subtypeₗᵢ.isometry.comp W₀_sub.isometry
  have hW₀_norm : ‖W₀‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, (AddMonoidHomClass.isometry_iff_norm W₀).mp hW₀_iso x]
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    D.continuous.norm.continuousOn
  let r : ℝ := ‖D t₀‖
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have hr_lt : r < 1 := hD t₀
  have hDr : ∀ t : K, ‖D t‖ ≤ r := fun t ↦ ht₀ (Set.mem_univ t)
  let Δ : K → (X →L[ℂ] X) := fun t ↦ CFC.sqrt ((1 : X →L[ℂ] X) - star (D t) * D t)
  have hΔ_cont : Continuous Δ :=
    CFC.continuousOn_sqrt.comp_continuous
      (continuous_const.sub (D.continuous.star.mul D.continuous))
      fun t ↦ defect_nonneg_of_norm_le_one (hD t).le
  let Wterm : ℕ → K → (X →L[ℂ] Y) := fun j t ↦
    ((((Ue ^ (-(j : ℤ)) : Y ≃ₗᵢ[ℂ] Y) : Y →L[ℂ] Y) ∘L W₀) ∘L (Δ t * D t ^ j))
  have hWterm_cont : ∀ j : ℕ, Continuous (Wterm j) := fun j ↦
    (compL ℂ X X Y (((Ue ^ (-(j : ℤ)) : Y ≃ₗᵢ[ℂ] Y) : Y →L[ℂ] Y) ∘L W₀)).continuous.comp
      (hΔ_cont.mul (D.continuous.pow j))
  have hWterm_norm : ∀ j : ℕ, ∀ t : K, ‖Wterm j t‖ ≤ r ^ j := fun j t ↦ by
    have hshift_le : ‖((Ue ^ (-(j : ℤ)) : Y ≃ₗᵢ[ℂ] Y) : Y →L[ℂ] Y)‖ ≤ 1 :=
      (Ue ^ (-(j : ℤ))).toLinearIsometry.norm_toContinuousLinearMap_le
    have hΔ_le : ‖Δ t‖ ≤ 1 := norm_sqrt_defect_le_one (hD t).le
    have hpow_le : ‖D t ^ j‖ ≤ r ^ j := norm_pow_le_of_norm_le hr_nonneg (hDr t) j
    calc ‖Wterm j t‖ ≤ ‖((Ue ^ (-(j : ℤ)) : Y ≃ₗᵢ[ℂ] Y) : Y →L[ℂ] Y) ∘L W₀‖ * ‖Δ t * D t ^ j‖ :=
          opNorm_comp_le _ _
      _ ≤ (‖((Ue ^ (-(j : ℤ)) : Y ≃ₗᵢ[ℂ] Y) : Y →L[ℂ] Y)‖ * ‖W₀‖) * (‖Δ t‖ * ‖D t ^ j‖) :=
          mul_le_mul (opNorm_comp_le _ _) (norm_mul_le _ _) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (1 * 1) * (1 * r ^ j) := by gcongr
      _ = r ^ j := by ring
  have hgeom : Summable (fun j : ℕ ↦ r ^ j) := summable_geometric_of_lt_one hr_nonneg hr_lt
  let W : C(K, X →L[ℂ] Y) :=
    ⟨fun t ↦ ∑' j : ℕ, Wterm j t, continuous_tsum hWterm_cont hgeom hWterm_norm⟩
  have hpt : ∀ t : K, Isometry (W t) ∧ U.compression (W t) = D t := fun t ↦
    szNagy_isometry_and_compression hUe horth hW₀_iso (fun x ↦ (W₀_sub x).property) hr_nonneg hr_lt
      (hDr t) (Summable.of_norm_bounded hgeom fun j ↦ hWterm_norm j t)
  exact ⟨W, fun t ↦ (hpt t).1, fun t ↦ (hpt t).2⟩

/-- **Single-operator Sz.-Nagy–Schäffer compression onto a bilateral shift of infinite
multiplicity.** Every strict contraction `D : X →L[ℂ] X` (`‖D‖ < 1`) on a separable complex Hilbert
space is an isometric compression of any bilateral shift of infinite multiplicity. -/
theorem exists_isometry_compression_bilateralShift
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {U : Y →L[ℂ] Y} (hU : IsBilateralShiftOfInfiniteMultiplicity U)
    (D : X →L[ℂ] X) (hD : ‖D‖ < 1) :
    ∃ W : X →L[ℂ] Y, Isometry W ∧ U.compression W = D := by
  obtain ⟨W, hWiso, hWcomp⟩ := exists_continuous_isometry_compression_bilateralShift hU
    (ContinuousMap.const Unit D) (fun _ ↦ hD)
  exact ⟨W (), hWiso (), hWcomp ()⟩

end BilateralShift

/-! ### Section 4: Two-Scalar-Block Self-Adjoint Continuous Compressions -/

section TwoScalarBlock

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

/-- For a self-adjoint operator `T` on a complex Hilbert space, its real spectrum lies in `[a, b]`
if and only if `0 ≤ b • 1 - T` and `0 ≤ T - a • 1` in the Loewner order. -/
theorem spectrum_real_subset_Icc_iff_nonneg {T : Z →L[ℂ] Z} (hT : IsSelfAdjoint T) (a b : ℝ) :
    spectrum ℝ T ⊆ Set.Icc a b ↔
      0 ≤ b • (1 : Z →L[ℂ] Z) - T ∧ 0 ≤ T - a • (1 : Z →L[ℂ] Z) := by
  rw [sub_nonneg, sub_nonneg, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
    le_algebraMap_iff_spectrum_le hT, algebraMap_le_iff_le_spectrum hT]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h hx).2, fun x hx ↦ (h hx).1⟩,
    fun ⟨hb, ha⟩ x hx ↦ ⟨ha x hx, hb x hx⟩⟩

/-- For a self-adjoint operator `T` on a complex Hilbert space, its complex spectrum lies in the
real interval `((↑) : ℝ → ℂ) '' Set.Icc a b` if and only if its real spectrum lies in
`Set.Icc a b`. -/
theorem spectrum_complex_subset_ofReal_Icc_iff {T : Z →L[ℂ] Z} (hT : IsSelfAdjoint T) (a b : ℝ) :
    spectrum ℂ T ⊆ ((↑) : ℝ → ℂ) '' Set.Icc a b ↔ spectrum ℝ T ⊆ Set.Icc a b := by
  have himg : ((↑) : ℝ → ℂ) '' spectrum ℝ T = spectrum ℂ T := by
    simpa [RCLike.algebraMap_eq_ofReal] using hT.spectrumRestricts.algebraMap_image
  rw [← himg, Set.image_subset_image_iff Complex.ofReal_injective]

/-- **Continuous two-scalar-block self-adjoint compression.**
Let `A : H →L[ℂ] H` act as scalar multiplication by `a` on a closed infinite-dimensional subspace
`H_a`, as scalar multiplication by `b > a` on a closed infinite-dimensional subspace `H_b ⊥ H_a`,
and with vanishing cross-forms between `H_a` and `H_b`. Then for any topological space `K`, any
separable complex Hilbert space `Z`, and any continuous family `D : C(K, Z →L[ℂ] Z)` of
self-adjoint operators with `spectrum ℝ (D t) ⊆ Set.Icc a b`, there exists a continuous family of
isometries `W : C(K, Z →L[ℂ] H)` into `H_a ⊔ H_b` satisfying `A.compression (W t) = D t` for all
`t : K`. -/
theorem exists_continuous_isometry_compression_twoScalarBlock
    {K H : Type*} [TopologicalSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace Z]
    (A : H →L[ℂ] H) {a b : ℝ} (hab : a < b)
    (H_a H_b : Submodule ℂ H)
    (hHa_closed : IsClosed (H_a : Set H)) (hHb_closed : IsClosed (H_b : Set H))
    (h_ortho : H_a.IsOrtho H_b)
    (hHa_inf : ¬ FiniteDimensional ℂ H_a) (hHb_inf : ¬ FiniteDimensional ℂ H_b)
    (hAa : ∀ x ∈ H_a, ∀ y ∈ H_a, ⟪x, A y⟫_ℂ = (a : ℂ) * ⟪x, y⟫_ℂ)
    (hAb : ∀ x ∈ H_b, ∀ y ∈ H_b, ⟪x, A y⟫_ℂ = (b : ℂ) * ⟪x, y⟫_ℂ)
    (hAab : ∀ x ∈ H_a, ∀ y ∈ H_b, ⟪x, A y⟫_ℂ = 0 ∧ ⟪y, A x⟫_ℂ = 0)
    (D : C(K, Z →L[ℂ] Z))
    (hD_sa : ∀ t : K, IsSelfAdjoint (D t))
    (hD_spec : ∀ t : K, spectrum ℝ (D t) ⊆ Set.Icc a b) :
    ∃ W : C(K, Z →L[ℂ] H),
      (∀ t : K, Isometry (W t)) ∧
      (∀ t : K, ∀ x : Z, W t x ∈ H_a ⊔ H_b) ∧
      (∀ t : K, A.compression (W t) = D t) := by
  have : CompleteSpace H_a := hHa_closed.completeSpace_coe
  have : CompleteSpace H_b := hHb_closed.completeSpace_coe
  obtain ⟨Wa₀⟩ := exists_linearIsometry_of_separable (𝕜 := ℂ) (X := Z) (Z := H_a) hHa_inf
  obtain ⟨Wb₀⟩ := exists_linearIsometry_of_separable (𝕜 := ℂ) (X := Z) (Z := H_b) hHb_inf
  let Wa : Z →L[ℂ] H := H_a.subtypeL ∘L Wa₀.toContinuousLinearMap
  let Wb : Z →L[ℂ] H := H_b.subtypeL ∘L Wb₀.toContinuousLinearMap
  have hWa_mem : ∀ z : Z, Wa z ∈ H_a := fun z ↦ (Wa₀ z).property
  have hWb_mem : ∀ z : Z, Wb z ∈ H_b := fun z ↦ (Wb₀ z).property
  have hWa_inner : ∀ u v : Z, ⟪Wa u, Wa v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v ↦
    (LinearMap.norm_map_iff_inner_map_map Wa).mp
      ((AddMonoidHomClass.isometry_iff_norm Wa).mp (H_a.subtypeₗᵢ.isometry.comp Wa₀.isometry)) u v
  have hWb_inner : ∀ u v : Z, ⟪Wb u, Wb v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v ↦
    (LinearMap.norm_map_iff_inner_map_map Wb).mp
      ((AddMonoidHomClass.isometry_iff_norm Wb).mp (H_b.subtypeₗᵢ.isometry.comp Wb₀.isometry)) u v
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hpos : ∀ t : K,
      0 ≤ b • (1 : Z →L[ℂ] Z) - D t ∧ 0 ≤ D t - a • (1 : Z →L[ℂ] Z) := fun t ↦
    (spectrum_real_subset_Icc_iff_nonneg (hD_sa t) a b).mp (hD_spec t)
  let Sa : K → (Z →L[ℂ] Z) := fun t ↦ CFC.sqrt (b • (1 : Z →L[ℂ] Z) - D t)
  let Sb : K → (Z →L[ℂ] Z) := fun t ↦ CFC.sqrt (D t - a • (1 : Z →L[ℂ] Z))
  have hSa_cont : Continuous Sa :=
    CFC.continuousOn_sqrt.comp_continuous (continuous_const.sub D.continuous) fun t ↦ (hpos t).1
  have hSb_cont : Continuous Sb :=
    CFC.continuousOn_sqrt.comp_continuous (D.continuous.sub continuous_const) fun t ↦ (hpos t).2
  have hSa_inner : ∀ (t : K) (u v : Z),
      ⟪Sa t u, Sa t v⟫_ℂ = (b : ℂ) * ⟪u, v⟫_ℂ - ⟪u, D t v⟫_ℂ := fun t u v ↦ by
    have hsa : IsSelfAdjoint (Sa t) := (CFC.sqrt_nonneg _).isSelfAdjoint
    have hsq : Sa t * Sa t = b • (1 : Z →L[ℂ] Z) - D t := CFC.sqrt_mul_sqrt_self _ (hpos t).1
    rw [← adjoint_inner_right (Sa t) u (Sa t v), ← star_eq_adjoint, hsa.star_eq,
      ← mul_apply_eq_comp, hsq, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
      ← Complex.coe_smul, inner_smul_right]
  have hSb_inner : ∀ (t : K) (u v : Z),
      ⟪Sb t u, Sb t v⟫_ℂ = ⟪u, D t v⟫_ℂ - (a : ℂ) * ⟪u, v⟫_ℂ := fun t u v ↦ by
    have hsa : IsSelfAdjoint (Sb t) := (CFC.sqrt_nonneg _).isSelfAdjoint
    have hsq : Sb t * Sb t = D t - a • (1 : Z →L[ℂ] Z) := CFC.sqrt_mul_sqrt_self _ (hpos t).2
    rw [← adjoint_inner_right (Sb t) u (Sb t v), ← star_eq_adjoint, hsa.star_eq,
      ← mul_apply_eq_comp, hsq, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
      ← Complex.coe_smul, inner_smul_right]
  let c : ℂ := ((Real.sqrt (b - a) : ℝ) : ℂ)⁻¹
  have hc_mul : starRingEnd ℂ c * c = ((b - a : ℝ) : ℂ)⁻¹ := by
    simp only [c, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hba_pos.le]
  have hba_ne : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hba_pos.ne'
  have hW_cont : Continuous (fun t : K ↦ c • (Wa ∘L Sa t + Wb ∘L Sb t)) :=
    (((compL ℂ Z Z H Wa).continuous.comp hSa_cont).add
      ((compL ℂ Z Z H Wb).continuous.comp hSb_cont)).const_smul c
  let W : C(K, Z →L[ℂ] H) := ⟨fun t ↦ c • (Wa ∘L Sa t + Wb ∘L Sb t), hW_cont⟩
  refine ⟨W, ?_, ?_, ?_⟩
  · intro t
    refine (AddMonoidHomClass.isometry_iff_norm (W t)).mpr fun x ↦ ?_
    have hinner : ⟪W t x, W t x⟫_ℂ = ⟪x, x⟫_ℂ := by
      change ⟪c • (Wa (Sa t x) + Wb (Sb t x)), c • (Wa (Sa t x) + Wb (Sb t x))⟫_ℂ = ⟪x, x⟫_ℂ
      rw [inner_smul_left, inner_smul_right, ← mul_assoc, hc_mul,
        inner_add_left, inner_add_right, inner_add_right,
        h_ortho.inner_eq (hWa_mem _) (hWb_mem _), h_ortho.symm.inner_eq (hWb_mem _) (hWa_mem _),
        add_zero, zero_add, hWa_inner, hWb_inner, hSa_inner, hSb_inner]
      have hcomb : ((b : ℂ) * ⟪x, x⟫_ℂ - ⟪x, D t x⟫_ℂ) + (⟪x, D t x⟫_ℂ - (a : ℂ) * ⟪x, x⟫_ℂ) =
          ((b - a : ℝ) : ℂ) * ⟪x, x⟫_ℂ := by push_cast; ring
      rw [hcomb, ← mul_assoc, inv_mul_cancel₀ hba_ne, one_mul]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
  · intro t x
    change c • (Wa (Sa t x) + Wb (Sb t x)) ∈ H_a ⊔ H_b
    exact Submodule.smul_mem _ c (Submodule.add_mem_sup (hWa_mem _) (hWb_mem _))
  · intro t
    ext y
    refine ext_inner_left ℂ fun x ↦ ?_
    rw [inner_compression_apply]
    change ⟪c • (Wa (Sa t x) + Wb (Sb t x)), A (c • (Wa (Sa t y) + Wb (Sb t y)))⟫_ℂ =
      ⟪x, D t y⟫_ℂ
    rw [map_smul, map_add, inner_smul_left, inner_smul_right, ← mul_assoc, hc_mul,
      inner_add_left, inner_add_right, inner_add_right,
      (hAab _ (hWa_mem _) _ (hWb_mem _)).1, (hAab _ (hWa_mem _) _ (hWb_mem _)).2,
      add_zero, zero_add, hAa _ (hWa_mem _) _ (hWa_mem _), hAb _ (hWb_mem _) _ (hWb_mem _),
      hWa_inner, hWb_inner, hSa_inner, hSb_inner]
    have hcomb : (a : ℂ) * ((b : ℂ) * ⟪x, y⟫_ℂ - ⟪x, D t y⟫_ℂ) +
        (b : ℂ) * (⟪x, D t y⟫_ℂ - (a : ℂ) * ⟪x, y⟫_ℂ) =
        ((b - a : ℝ) : ℂ) * ⟪x, D t y⟫_ℂ := by push_cast; ring
    rw [hcomb, ← mul_assoc, inv_mul_cancel₀ hba_ne, one_mul]

end TwoScalarBlock

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

/-- Positive non-vacuity witness for `IsUnitarilyEquiv`: there exist distinct bounded
operators on `EuclideanSpace ℂ (Fin 2)` that are unitarily equivalent (the two coordinate
projections conjugated by the coordinate swap). -/
theorem exists_isUnitarilyEquiv_ne_euclideanFinTwo :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A ≠ B ∧ A.IsUnitarilyEquiv B := by
  let swapE : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearIsometryEquiv.ofBounds
      { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ x (1 - i))
        invFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ x (1 - i))
        left_inv := fun x ↦ by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl
        right_inv := fun x ↦ by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl
        map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; ext i; rfl
        map_smul' := fun c x ↦ by apply WithLp.ofLp_injective 2; ext i; rfl }
      (fun x ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        change ‖x 1‖ ^ 2 + ‖x 0‖ ^ 2 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
        linarith)
      (fun x ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        change ‖x 1‖ ^ 2 + ‖x 0‖ ^ 2 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
        linarith)
  let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ EuclideanSpace.single 0 (x 0)
        map_add' := fun x y ↦ by
          apply WithLp.ofLp_injective 2; ext i
          fin_cases i <;> simp [EuclideanSpace.single]
        map_smul' := fun c x ↦ by
          apply WithLp.ofLp_injective 2; ext i
          fin_cases i <;> simp [EuclideanSpace.single] }
      1 fun x ↦ by
        rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [EuclideanSpace.single]
  let P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    P₀.compression (swapE : _ →L[ℂ] _)
  refine ⟨P₀, P₁, ?_, (isUnitarilyEquiv_iff_compression P₀ P₁).mpr ⟨swapE, rfl⟩⟩
  intro hEq
  have h0_coord := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T (EuclideanSpace.single 0 (1 : ℂ)) 0) hEq
  have hP0 : P₀ (EuclideanSpace.single 0 (1 : ℂ)) 0 = 1 := by
    change EuclideanSpace.single (𝕜 := ℂ) (0 : Fin 2)
      ((EuclideanSpace.single (𝕜 := ℂ) (0 : Fin 2) (1 : ℂ)) 0) 0 = 1
    simp [EuclideanSpace.single]
  have hP1 : P₁ (EuclideanSpace.single 0 (1 : ℂ)) 0 = 0 := by
    have hcomp : P₁ = (swapE.symm : _ →L[ℂ] _) ∘L P₀ ∘L (swapE : _ →L[ℂ] _) := by
      simp [P₁, compression_def]
    rw [hcomp, comp_apply, comp_apply]
    change (EuclideanSpace.single (𝕜 := ℂ) (0 : Fin 2)
      ((swapE (EuclideanSpace.single (𝕜 := ℂ) (0 : Fin 2) (1 : ℂ))) 0)) 1 = 0
    simp [EuclideanSpace.single]
  rw [hP0, hP1] at h0_coord
  exact one_ne_zero h0_coord

/-- Negative non-vacuity witness for `IsUnitarilyEquiv`: `0` and `1` on
`EuclideanSpace ℂ (Fin 2)` are not unitarily equivalent. -/
theorem not_isUnitarilyEquiv_zero_one_euclideanFinTwo :
    ¬ ContinuousLinearMap.IsUnitarilyEquiv
        (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  intro h
  have hnorm := h.norm_eq
  have h1 : ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = 1 := by
    have : Nontrivial (EuclideanSpace ℂ (Fin 2)) :=
      ⟨EuclideanSpace.single 0 (1 : ℂ), 0, fun h0 ↦ by
        have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
        simp [EuclideanSpace.single] at this⟩
    exact ContinuousLinearMap.norm_id
  rw [norm_zero, h1] at hnorm
  exact zero_ne_one hnorm

/-- The identity operator on any complex inner product space is never a bilateral shift of infinite
multiplicity. -/
theorem not_isBilateralShiftOfInfiniteMultiplicity_one {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] :
    ¬ IsBilateralShiftOfInfiniteMultiplicity (1 : Y →L[ℂ] Y) := by
  rintro ⟨Ue, Z, hUe, -, hZinf, horth, -⟩
  have hUe_one : Ue = 1 := by
    ext y
    simpa using DFunLike.congr_fun hUe y
  have hZortho : Z.IsOrtho Z := by
    have h01 := horth (show (0 : ℤ) ≠ 1 by decide)
    simpa [hUe_one] using h01
  have hsub : Subsingleton Z := by
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
    change u = v
    have hu0 : u = 0 := inner_self_eq_zero.mp (hZortho.inner_eq hu hu)
    have hv0 : v = 0 := inner_self_eq_zero.mp (hZortho.inner_eq hv hv)
    rw [hu0, hv0]
  exact hZinf inferInstance

/-- Negative non-vacuity witness for `IsBilateralShiftOfInfiniteMultiplicity`: the identity
operator on `EuclideanSpace ℂ (Fin 2)` is not a bilateral shift of infinite multiplicity. -/
theorem not_isBilateralShiftOfInfiniteMultiplicity_one_euclideanFinTwo :
    ¬ IsBilateralShiftOfInfiniteMultiplicity
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  not_isBilateralShiftOfInfiniteMultiplicity_one

end Witnesses

end ContinuousLinearMap
