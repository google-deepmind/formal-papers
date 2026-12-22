module

public import PaperLib.Analysis.MetricGraph.MorseHopf
public import PaperLib.Analysis.Spectral.HilbertScale
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Diagonal Perturbations, Fredholmness, Spectral Gaps, and Variational Morse Index

Spectral perturbation theory for bounded diagonal operators on a real Hilbert space `H` with
respect to an arbitrary Hilbert basis `b : HilbertBasis ι ℝ H`, connecting TauCeti's
`lp.diagonalCLM` (`p = 2`), Fredholm index theory (`TauCeti.Analysis.Fredholm.CompactPerturbation`),
and the extended variational Morse index `Submodule.enatMorseIndex`
(`PaperLib.Analysis.MetricGraph.MorseHopf`).

## Main declarations

- **Bounded diagonal operators**: `HilbertBasis.diagonalCLM`, `HilbertBasis.diagonalCLM_def`,
  `HilbertBasis.repr_diagonalCLM_apply`, `HilbertBasis.diagonalCLM_basis`,
  `HilbertBasis.inner_diagonalCLM_eq_tsum`, `HilbertBasis.isSymmetric_diagonalCLM`,
  `HilbertBasis.isSelfAdjoint_diagonalCLM`, `HilbertBasis.diagonalCLM_one`,
  `HilbertBasis.diagonalCLM_comp`, `HilbertBasis.norm_diagonalCLM_le`,
  `HilbertBasis.abs_le_norm_diagonalCLM`, `HilbertBasis.norm_diagonalCLM_eq`.
- **Compactness & index-zero Fredholmness**: `HilbertBasis.bddAbove_abs_of_tendsto_cofinite_zero`,
  `HilbertBasis.isCompactOperator_diagonalCLM`,
  `ContinuousLinearMap.isFredholm_id_sub_of_isCompactOperator`,
  `ContinuousLinearMap.index_id_sub_of_isCompactOperator`,
  `HilbertBasis.isFredholm_id_sub_diagonalCLM`, `HilbertBasis.index_id_sub_diagonalCLM`.
- **Kernel, point spectrum, spectral gap, & restricted inverse**:
  `HilbertBasis.mem_ker_diagonalCLM_iff`, `HilbertBasis.ker_diagonalCLM_eq_span`,
  `HilbertBasis.finrank_ker_diagonalCLM`, `HilbertBasis.mem_orthogonal_ker_diagonalCLM_iff`,
  `HilbertBasis.hasEigenvalue_diagonalCLM_iff`, `HilbertBasis.pointSpectrum_diagonalCLM`,
  `HilbertBasis.mul_norm_le_norm_diagonalCLM_of_mem_orthogonal_ker`,
  `HilbertBasis.norm_le_inv_mul_norm_diagonalCLM_of_mem_orthogonal_ker`,
  `HilbertBasis.diagonalCLM_spectralGap_sharp`, `HilbertBasis.diagonalCLMOrthogonalEquiv`,
  `HilbertBasis.norm_diagonalCLMOrthogonalEquiv_symm_le`.
- **Exact variational Morse index & isometric transport**:
  `HilbertBasis.finite_lt_zero_of_one_sub_tendsto_cofinite_zero`,
  `HilbertBasis.enatMorseIndex_diagonalCLM`, `HilbertBasis.map`,
  `HilbertBasis.diagonalCLM_map`, `HilbertBasis.enatMorseIndex_diagonalCLM_map`.
- **Concrete nontrivial witnesses**: `HilbertBasis.twoDivSucc`, `HilbertBasis.oneSubTwoDivSucc`,
  `HilbertBasis.diagonalFredholm_stdL2_witness`,
  `HilbertBasis.not_isCompactOperator_diagonalCLM_one_stdL2`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal RealInnerProductSpace lp

/-! ### 1. General Fredholmness and Index Zero of `id - K` on Banach Spaces -/

namespace ContinuousLinearMap

section CompactIdSub

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- For any compact endomorphism `K` on a real or complex Banach space `E`, the perturbation
`ContinuousLinearMap.id 𝕜 E - K` is Fredholm. -/
theorem isFredholm_id_sub_of_isCompactOperator {K : E →L[𝕜] E} (hK : IsCompactOperator K) :
    (ContinuousLinearMap.id 𝕜 E - K).IsFredholm :=
  TauCeti.isFredholm_one_sub hK

/-- For any compact endomorphism `K` on a real or complex Banach space `E`, the integer Fredholm
index of `ContinuousLinearMap.id 𝕜 E - K` is `0`. -/
@[grind =]
theorem index_id_sub_of_isCompactOperator {K : E →L[𝕜] E} (hK : IsCompactOperator K) :
    LinearMap.index ((ContinuousLinearMap.id 𝕜 E - K : E →L[𝕜] E) : E →ₗ[𝕜] E) = 0 := by
  have h := ContinuousLinearMap.index_one_sub_eq_zero hK
  rw [ContinuousLinearMap.index_def] at h
  exact h

end CompactIdSub

end ContinuousLinearMap

/-! ### 2. Bounded Diagonal Operators Relative to a Real Hilbert Basis -/

namespace HilbertBasis

/-- A real family with bounded absolute values belongs to `ℓ^∞(ι, ℝ)`. -/
theorem memℓp_infty_of_bddAbove_abs {ι : Type*} {μ : ι → ℝ}
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) : Memℓp μ ∞ :=
  let ⟨C, hC⟩ := hμ; memℓp_infty ⟨C, by rintro _ ⟨i, rfl⟩; exact hC ⟨i, rfl⟩⟩

/-- A uniform upper bound `∀ i, |μ i| ≤ C` yields `BddAbove (Set.range fun i ↦ |μ i|)`. -/
theorem bddAbove_abs_of_forall_le {ι : Type*} {μ : ι → ℝ} {C : ℝ}
    (hC : ∀ i, |μ i| ≤ C) : BddAbove (Set.range fun i ↦ |μ i|) :=
  ⟨C, by rintro _ ⟨i, rfl⟩; exact hC i⟩

/-- Pointwise multiplication of two bounded real multipliers stays bounded. -/
theorem bddAbove_abs_mul {ι : Type*} {μ ν : ι → ℝ}
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (hν : BddAbove (Set.range fun i ↦ |ν i|)) :
    BddAbove (Set.range fun i ↦ |μ i * ν i|) := by
  obtain ⟨C₁, hC₁⟩ := hμ; obtain ⟨C₂, hC₂⟩ := hν
  refine ⟨max C₁ 0 * max C₂ 0, ?_⟩
  rintro _ ⟨i, rfl⟩; change |μ i * ν i| ≤ max C₁ 0 * max C₂ 0; rw [abs_mul]
  exact mul_le_mul ((hC₁ ⟨i, rfl⟩).trans (le_max_left _ _))
    ((hC₂ ⟨i, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)

/-- Shifting a bounded real multiplier `κ` to `i ↦ 1 - κ i` preserves boundedness. -/
theorem bddAbove_abs_one_sub {ι : Type*} {κ : ι → ℝ}
    (hκ : BddAbove (Set.range fun i ↦ |κ i|)) :
    BddAbove (Set.range fun i ↦ |1 - κ i|) := by
  obtain ⟨C, hC⟩ := hκ
  refine ⟨1 + C, ?_⟩; rintro _ ⟨i, rfl⟩; change |1 - κ i| ≤ 1 + C
  have hle : |1 - κ i| ≤ 1 + |κ i| := by simpa only [abs_one] using abs_sub (1 : ℝ) (κ i)
  have hki : |κ i| ≤ C := hC ⟨i, rfl⟩; linarith

section DiagonalOp

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bounded diagonal operator associated with a bounded real multiplier `μ : ι → ℝ` relative to a
real Hilbert basis `b : HilbertBasis ι ℝ H`, obtained by conjugating `lp.diagonalCLM` (`p = 2`)
by the canonical coordinate isometry `b.repr`. -/
noncomputable def diagonalCLM (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) : H →L[ℝ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := 2) ⟨μ, memℓp_infty_of_bddAbove_abs hμ⟩).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `HilbertBasis.diagonalCLM` as the `b.repr`-conjugate of
`lp.diagonalCLM`. -/
theorem diagonalCLM_def (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) :
    b.diagonalCLM μ hμ =
      b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((lp.diagonalCLM (p := 2) ⟨μ, memℓp_infty_of_bddAbove_abs hμ⟩).comp
          b.repr.toContinuousLinearEquiv.toContinuousLinearMap) := rfl

/-- Applying `b.repr` to `b.diagonalCLM μ hμ u` multiplies the `i`-th coordinate by `μ i`. -/
@[simp, grind =]
theorem repr_diagonalCLM_apply (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (u : H) (i : ι) :
    b.repr (b.diagonalCLM μ hμ u) i = μ i * b.repr u i := by simp [diagonalCLM_def]

/-- Two pointwise equal bounded multipliers define the same diagonal operator. -/
theorem diagonalCLM_congr (b : HilbertBasis ι ℝ H) {μ ν : ι → ℝ}
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (hν : BddAbove (Set.range fun i ↦ |ν i|))
    (h : ∀ i, μ i = ν i) : b.diagonalCLM μ hμ = b.diagonalCLM ν hν := by
  ext u; apply b.repr.injective; ext i; simp [h i]

/-- A diagonal operator scales each Hilbert basis vector `b i` by its multiplier `μ i`. -/
@[simp, grind =]
theorem diagonalCLM_basis (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (i : ι) :
    b.diagonalCLM μ hμ (b i) = μ i • b i := by
  classical
  apply b.repr.injective; ext j
  simp only [repr_diagonalCLM_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    b.repr_self, lp.single_apply, Pi.single_apply]
  by_cases h : j = i <;> simp [h]

/-- Series expansion of the inner product `⟪b.diagonalCLM μ hμ u, v⟫`. -/
theorem inner_diagonalCLM_eq_tsum (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (u v : H) :
    ⟪b.diagonalCLM μ hμ u, v⟫ = ∑' i, μ i * b.repr u i * b.repr v i := by
  rw [← (b.hasSum_inner_mul_inner (b.diagonalCLM μ hμ u) v).tsum_eq]
  refine tsum_congr fun i ↦ ?_
  rw [real_inner_comm (b i) (b.diagonalCLM μ hμ u), ← b.repr_apply_apply,
    ← b.repr_apply_apply, repr_diagonalCLM_apply]

/-- Summability of the coordinate series representing `⟪b.diagonalCLM μ hμ u, v⟫`. -/
theorem summable_inner_diagonalCLM (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (u v : H) :
    Summable fun i ↦ μ i * b.repr u i * b.repr v i := by
  refine (b.summable_inner_mul_inner (b.diagonalCLM μ hμ u) v).congr fun i ↦ ?_
  rw [real_inner_comm (b i) (b.diagonalCLM μ hμ u), ← b.repr_apply_apply,
    ← b.repr_apply_apply, repr_diagonalCLM_apply]

/-- Quadratic-form Parseval identity for `b.diagonalCLM μ hμ`. -/
theorem inner_diagonalCLM_self_eq_tsum (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (u : H) :
    ⟪b.diagonalCLM μ hμ u, u⟫ = ∑' i, μ i * (b.repr u i) ^ 2 := by
  rw [inner_diagonalCLM_eq_tsum]; exact tsum_congr fun i ↦ by ring

/-- Parseval identity for the squared norm of `b.diagonalCLM μ hμ u`. -/
theorem norm_sq_diagonalCLM_apply (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (u : H) :
    ‖b.diagonalCLM μ hμ u‖ ^ 2 = ∑' i, (μ i) ^ 2 * (b.repr u i) ^ 2 := by
  rw [← b.tsum_norm_inner_sq]
  exact tsum_congr fun i ↦ by
    rw [← b.repr_apply_apply, repr_diagonalCLM_apply, Real.norm_eq_abs, sq_abs, mul_pow]

/-- Symmetry of a real diagonal operator in the inner product. -/
theorem inner_diagonalCLM_symm (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (u v : H) :
    ⟪b.diagonalCLM μ hμ u, v⟫ = ⟪u, b.diagonalCLM μ hμ v⟫ := by
  rw [real_inner_comm (b.diagonalCLM μ hμ v) u, inner_diagonalCLM_eq_tsum,
    inner_diagonalCLM_eq_tsum]
  exact tsum_congr fun i ↦ by ring

/-- Every bounded real diagonal operator is symmetric as a linear map. -/
theorem isSymmetric_diagonalCLM (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) :
    ((b.diagonalCLM μ hμ : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric :=
  b.inner_diagonalCLM_symm μ hμ

/-- Every bounded real diagonal operator on a complete real Hilbert space is self-adjoint. -/
theorem isSelfAdjoint_diagonalCLM [CompleteSpace H] (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) : IsSelfAdjoint (b.diagonalCLM μ hμ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (b.isSymmetric_diagonalCLM μ hμ)

/-- The constant-one multiplier defines the identity operator. -/
@[simp]
theorem diagonalCLM_one (b : HilbertBasis ι ℝ H)
    (h1 : BddAbove (Set.range fun _ : ι ↦ |(1 : ℝ)|) := bddAbove_abs_of_forall_le fun _ ↦ le_rfl) :
    b.diagonalCLM (fun _ ↦ 1) h1 = ContinuousLinearMap.id ℝ H := by
  ext u; apply b.repr.injective; ext i; simp

/-- The constant-zero multiplier defines the zero operator. -/
@[simp]
theorem diagonalCLM_zero (b : HilbertBasis ι ℝ H)
    (h0 : BddAbove (Set.range fun _ : ι ↦ |(0 : ℝ)|) := bddAbove_abs_of_forall_le fun _ ↦ le_rfl) :
    b.diagonalCLM (fun _ ↦ 0) h0 = 0 := by
  ext u; apply b.repr.injective; ext i; simp

/-- Composition of diagonal operators multiplies their multipliers pointwise. -/
theorem diagonalCLM_comp (b : HilbertBasis ι ℝ H) {μ ν : ι → ℝ}
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (hν : BddAbove (Set.range fun i ↦ |ν i|))
    (hμν : BddAbove (Set.range fun i ↦ |μ i * ν i|) := bddAbove_abs_mul hμ hν) :
    (b.diagonalCLM μ hμ).comp (b.diagonalCLM ν hν) = b.diagonalCLM (fun i ↦ μ i * ν i) hμν := by
  ext u; apply b.repr.injective; ext i; simp [mul_assoc]

/-- Subtracting a diagonal operator from the identity gives the diagonal operator with multiplier
`i ↦ 1 - κ i`. -/
theorem id_sub_diagonalCLM (b : HilbertBasis ι ℝ H) {κ : ι → ℝ}
    (hκ : BddAbove (Set.range fun i ↦ |κ i|))
    (hν : BddAbove (Set.range fun i ↦ |1 - κ i|) := bddAbove_abs_one_sub hκ) :
    ContinuousLinearMap.id ℝ H - b.diagonalCLM κ hκ = b.diagonalCLM (fun i ↦ 1 - κ i) hν := by
  ext u; apply b.repr.injective; ext i; simp [sub_mul]

/-- Uniform bound on the multiplier bounds the operator norm of `b.diagonalCLM μ hμ`. -/
theorem norm_diagonalCLM_le (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, |μ i| ≤ C) :
    ‖b.diagonalCLM μ hμ‖ ≤ C := by
  let d : ℓ^∞(ι, ℝ) := ⟨μ, memℓp_infty_of_bddAbove_abs hμ⟩
  have hd : ‖d‖ ≤ C :=
    lp.norm_le_of_forall_le hC fun i ↦ by simpa [d, Real.norm_eq_abs] using hbound i
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  calc ‖b.diagonalCLM μ hμ u‖ = ‖lp.diagonalCLM (p := 2) d (b.repr u)‖ := by
        rw [diagonalCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        exact b.repr.symm.norm_map _
    _ ≤ ‖lp.diagonalCLM (p := 2) d‖ * ‖b.repr u‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖d‖ * ‖u‖ := by rw [lp.norm_diagonalCLM, b.repr.norm_map]
    _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg u)

/-- Every multiplier magnitude `|μ i|` is bounded above by `‖b.diagonalCLM μ hμ‖`. -/
theorem abs_le_norm_diagonalCLM (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) (i : ι) : |μ i| ≤ ‖b.diagonalCLM μ hμ‖ := by
  have hle := (b.diagonalCLM μ hμ).le_opNorm (b i)
  rwa [diagonalCLM_basis, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, mul_one] at hle

/-- If `|μ i| ≤ C` for all `i` and `|μ i₀| = C` at some index `i₀`, then the operator norm of
`b.diagonalCLM μ hμ` equals `C`. -/
theorem norm_diagonalCLM_eq (b : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) {C : ℝ} {i₀ : ι}
    (hbound : ∀ i, |μ i| ≤ C) (hattain : |μ i₀| = C) : ‖b.diagonalCLM μ hμ‖ = C :=
  le_antisymm (b.norm_diagonalCLM_le μ hμ (hattain ▸ abs_nonneg (μ i₀)) hbound)
    (hattain ▸ b.abs_le_norm_diagonalCLM μ hμ i₀)

end DiagonalOp

/-! ### 3. Compactness and Index-Zero Fredholmness of Diagonal Perturbations -/

section CompactAndFredholm

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real family tending to `0` along `Filter.cofinite` has bounded absolute values. -/
theorem bddAbove_abs_of_tendsto_cofinite_zero {μ : ι → ℝ} (hμ : Tendsto μ cofinite (𝓝 0)) :
    BddAbove (Set.range fun i ↦ |μ i|) := by
  have hfin : {i : ι | ¬ |μ i| < 1}.Finite := eventually_cofinite.mp <| by
    filter_upwards [hμ.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with i hi
    simpa [Real.dist_eq] using hi
  let s : Finset ι := hfin.toFinset
  by_cases hs : s.Nonempty
  · refine ⟨max 1 (s.sup' hs fun i ↦ |μ i|), ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ s
    · exact (Finset.le_sup' (fun j ↦ |μ j|) hi).trans (le_max_right _ _)
    · have hlt : |μ i| < 1 := by by_contra hnot; exact hi (hfin.mem_toFinset.mpr hnot)
      exact hlt.le.trans (le_max_left _ _)
  · refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hlt : |μ i| < 1 := by by_contra hnot; exact hs ⟨i, hfin.mem_toFinset.mpr hnot⟩
    exact hlt.le

/-- If `μ : ι → ℝ` tends to `0` along `Filter.cofinite`, then `b.diagonalCLM μ hbdd` is a compact
linear operator on `H`. -/
theorem isCompactOperator_diagonalCLM (b : HilbertBasis ι ℝ H) {μ : ι → ℝ}
    (hμ : Tendsto μ cofinite (𝓝 0))
    (hbdd : BddAbove (Set.range fun i ↦ |μ i|) := bddAbove_abs_of_tendsto_cofinite_zero hμ) :
    IsCompactOperator (b.diagonalCLM μ hbdd) := by
  let d : ℓ^∞(ι, ℝ) := ⟨μ, memℓp_infty_of_bddAbove_abs hbdd⟩
  have hcomp : IsCompactOperator (lp.diagonalCLM (p := 2) d) :=
    lp.isCompactOperator_diagonalCLM d (by simpa [d] using hμ.norm)
  rw [diagonalCLM_def]
  exact (hcomp.comp_clm b.repr.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- On a complete real Hilbert space `H`, if `κ : ι → ℝ` tends to `0` along `Filter.cofinite`,
then `id - b.diagonalCLM κ hbdd` is Fredholm. -/
theorem isFredholm_id_sub_diagonalCLM [CompleteSpace H] (b : HilbertBasis ι ℝ H) {κ : ι → ℝ}
    (hκ : Tendsto κ cofinite (𝓝 0))
    (hbdd : BddAbove (Set.range fun i ↦ |κ i|) := bddAbove_abs_of_tendsto_cofinite_zero hκ) :
    (ContinuousLinearMap.id ℝ H - b.diagonalCLM κ hbdd).IsFredholm :=
  ContinuousLinearMap.isFredholm_id_sub_of_isCompactOperator
    (b.isCompactOperator_diagonalCLM hκ hbdd)

/-- On a complete real Hilbert space `H`, if `κ : ι → ℝ` tends to `0` along `Filter.cofinite`,
then `id - b.diagonalCLM κ hbdd` has integer Fredholm index `0`. -/
@[grind =]
theorem index_id_sub_diagonalCLM [CompleteSpace H] (b : HilbertBasis ι ℝ H) {κ : ι → ℝ}
    (hκ : Tendsto κ cofinite (𝓝 0))
    (hbdd : BddAbove (Set.range fun i ↦ |κ i|) := bddAbove_abs_of_tendsto_cofinite_zero hκ) :
    LinearMap.index
        ((ContinuousLinearMap.id ℝ H - b.diagonalCLM κ hbdd : H →L[ℝ] H) : H →ₗ[ℝ] H) = 0 :=
  ContinuousLinearMap.index_id_sub_of_isCompactOperator (b.isCompactOperator_diagonalCLM hκ hbdd)

end CompactAndFredholm

/-! ### 4. Kernel, Point Spectrum, Orthogonal Spectral Gap, and Restricted Invertibility -/

section KernelSpectrumAndGap

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coordinate characterization of `ker (b.diagonalCLM ν hν)`: a vector lies in the kernel iff
every coordinate with `ν i ≠ 0` vanishes. -/
theorem mem_ker_diagonalCLM_iff (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) {u : H} :
    u ∈ LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H) ↔ ∀ i, ν i ≠ 0 → b.repr u i = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hu i hνi
    have hcoord := congrArg (fun x : lp (fun _ : ι ↦ ℝ) 2 ↦ x i) (congrArg b.repr hu)
    simp only [repr_diagonalCLM_apply, map_zero, FunLike.coe_zero, Pi.zero_apply] at hcoord
    exact (mul_eq_zero.mp hcoord).resolve_left hνi
  · intro h
    apply b.repr.injective; ext i
    simp only [repr_diagonalCLM_apply, map_zero, FunLike.coe_zero, Pi.zero_apply]
    by_cases hνi : ν i = 0 <;> simp [hνi, h]

/-- If the zero set `{i | ν i = 0}` is a finite set `s : Finset ι`, then
`ker (b.diagonalCLM ν hν)` equals the linear span of `{b i | i ∈ s}`. -/
theorem ker_diagonalCLM_eq_span (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) {s : Finset ι}
    (hs : ∀ i, i ∈ s ↔ ν i = 0) :
    LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H) = Submodule.span ℝ (b '' (s : Set ι)) := by
  apply le_antisymm
  · intro u hu
    have hcoord : ∀ i, ν i ≠ 0 → b.repr u i = 0 := (b.mem_ker_diagonalCLM_iff hν).mp hu
    have hsum : u = ∑ i ∈ s, b.repr u i • b i := by
      refine (b.hasSum_repr u).unique (hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_)
      simp [hcoord i (fun h0 ↦ hi ((hs i).mpr h0))]
    rw [hsum]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    change b.diagonalCLM ν hν (b i) = 0
    rw [diagonalCLM_basis, (hs i).mp hi, zero_smul]

/-- If the zero set `{i | ν i = 0}` is a finite set `s : Finset ι`, then the kernel of
`b.diagonalCLM ν hν` has finite dimension equal to `s.card`. -/
theorem finrank_ker_diagonalCLM (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) {s : Finset ι}
    (hs : ∀ i, i ∈ s ↔ ν i = 0) :
    Module.finrank ℝ (LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H)) = s.card := by
  rw [b.ker_diagonalCLM_eq_span hν hs]
  have hli : LinearIndependent ℝ (fun i : s ↦ b i.val) :=
    b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun i : s ↦ b i.val) = b '' (s : Set ι) := by ext x; simp
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- Coordinate characterization of `(ker (b.diagonalCLM ν hν))ᗮ`: a vector is orthogonal to the
kernel iff all coordinates at indices with `ν i = 0` vanish. -/
theorem mem_orthogonal_ker_diagonalCLM_iff_zero (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) {u : H} :
    u ∈ (LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H))ᗮ ↔ ∀ i, ν i = 0 → b.repr u i = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hu i hνi
    have hbi : b i ∈ LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H) := by
      change b.diagonalCLM ν hν (b i) = 0; rw [diagonalCLM_basis, hνi, zero_smul]
    rw [b.repr_apply_apply]; exact hu (b i) hbi
  · intro h v hv
    have hv_coord : ∀ i, ν i ≠ 0 → b.repr v i = 0 := (b.mem_ker_diagonalCLM_iff hν).mp hv
    rw [← b.tsum_inner_mul_inner v u]
    have hzero : (fun i ↦ ⟪v, b i⟫ * ⟪b i, u⟫) = fun _ ↦ (0 : ℝ) := by
      ext i
      by_cases hνi : ν i = 0
      · rw [← b.repr_apply_apply, h i hνi, mul_zero]
      · rw [real_inner_comm (b i) v, ← b.repr_apply_apply, hv_coord i hνi, zero_mul]
    rw [hzero, tsum_zero]

/-- Finite-zero-set coordinate characterization of `(ker (b.diagonalCLM ν hν))ᗮ`. -/
theorem mem_orthogonal_ker_diagonalCLM_iff (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) {s : Finset ι}
    (hs : ∀ i, i ∈ s ↔ ν i = 0) {u : H} :
    u ∈ (LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H))ᗮ ↔ ∀ i ∈ s, b.repr u i = 0 := by
  rw [b.mem_orthogonal_ker_diagonalCLM_iff_zero hν]
  exact ⟨fun h i hi ↦ h i ((hs i).mp hi), fun h i hνi ↦ h i ((hs i).mpr hνi)⟩

/-- Point spectrum characterization: `μ` is an eigenvalue of `b.diagonalCLM ν hν` iff
`μ ∈ Set.range ν`. -/
@[simp, grind =]
theorem hasEigenvalue_diagonalCLM_iff (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) (μ : ℝ) :
    Module.End.HasEigenvalue (b.diagonalCLM ν hν : Module.End ℝ H) μ ↔ μ ∈ Set.range ν := by
  constructor
  · intro hμ
    obtain ⟨u, hu_mem, hu_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe] at hu_mem
    have hnotall : ¬ ∀ i, b.repr u i = 0 := fun hall ↦
      hu_ne (b.repr.injective (by ext i; simp [hall i]))
    push Not at hnotall
    obtain ⟨i, hi⟩ := hnotall
    have hcoord := congrArg (fun x : lp (fun _ : ι ↦ ℝ) 2 ↦ x i) (congrArg b.repr hu_mem)
    simp only [repr_diagonalCLM_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hcoord
    exact ⟨i, mul_right_cancel₀ hi hcoord⟩
  · rintro ⟨i, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, b.orthonormal.ne_zero i⟩
    rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, diagonalCLM_basis]

/-- The point spectrum of `b.diagonalCLM ν hν` equals `Set.range ν`. -/
theorem pointSpectrum_diagonalCLM (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) :
    {μ : ℝ | ∃ u : H, u ≠ 0 ∧ b.diagonalCLM ν hν u = μ • u} = Set.range ν := by
  ext μ
  rw [← b.hasEigenvalue_diagonalCLM_iff hν μ]
  exact ⟨fun ⟨u, hne, heq⟩ ↦ Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr heq, hne⟩,
    fun hμ ↦ let ⟨u, hmem, hne⟩ := hμ.exists_hasEigenvector
      ⟨u, hne, Module.End.mem_eigenspace_iff.mp hmem⟩⟩

/-- Quantitative coercivity on `(ker (b.diagonalCLM ν hν))ᗮ`: if `0 < c` and `c ≤ |ν i|` whenever
`ν i ≠ 0`, then `c * ‖u‖ ≤ ‖b.diagonalCLM ν hν u‖` for every `u ∈ (ker (b.diagonalCLM ν hν))ᗮ`. -/
theorem mul_norm_le_norm_diagonalCLM_of_mem_orthogonal_ker (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i, ν i ≠ 0 → c ≤ |ν i|) {u : H}
    (hu : u ∈ (LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H))ᗮ) :
    c * ‖u‖ ≤ ‖b.diagonalCLM ν hν u‖ := by
  have hu_coord := (b.mem_orthogonal_ker_diagonalCLM_iff_zero hν).mp hu
  have hsum_u : Summable fun i ↦ (b.repr u i) ^ 2 := by
    simpa only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using b.summable_norm_inner_sq u
  have hsum_Tu : Summable fun i ↦ (ν i) ^ 2 * (b.repr u i) ^ 2 :=
    (b.summable_norm_inner_sq (b.diagonalCLM ν hν u)).congr fun i ↦ by
      rw [← b.repr_apply_apply, repr_diagonalCLM_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  have hsq_le : (c * ‖u‖) ^ 2 ≤ ‖b.diagonalCLM ν hν u‖ ^ 2 := by
    rw [mul_pow, b.norm_sq_diagonalCLM_apply ν hν u, ← b.tsum_norm_inner_sq u,
      show ∑' i, ‖⟪b i, u⟫‖ ^ 2 = ∑' i, (b.repr u i) ^ 2 from tsum_congr fun i ↦ by
        rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs], ← tsum_mul_left]
    refine (hsum_u.mul_left (c ^ 2)).tsum_le_tsum (fun i ↦ ?_) hsum_Tu
    by_cases hνi : ν i = 0
    · simp [hu_coord i hνi]
    · have hc2 : c ^ 2 ≤ (ν i) ^ 2 := by
        rw [← sq_abs (ν i)]; exact sq_le_sq' (by linarith [hgap i hνi]) (hgap i hνi)
      exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
  nlinarith [norm_nonneg u, norm_nonneg (b.diagonalCLM ν hν u)]

/-- Inverse-norm coercivity form on `(ker (b.diagonalCLM ν hν))ᗮ`: if `0 < c` and `c ≤ |ν i|`
whenever `ν i ≠ 0`, then `‖u‖ ≤ c⁻¹ * ‖b.diagonalCLM ν hν u‖` for every
`u ∈ (ker (b.diagonalCLM ν hν))ᗮ`. -/
theorem norm_le_inv_mul_norm_diagonalCLM_of_mem_orthogonal_ker (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i, ν i ≠ 0 → c ≤ |ν i|) {u : H}
    (hu : u ∈ (LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H))ᗮ) :
    ‖u‖ ≤ c⁻¹ * ‖b.diagonalCLM ν hν u‖ := by
  have hle := b.mul_norm_le_norm_diagonalCLM_of_mem_orthogonal_ker hν hc hgap hu
  calc ‖u‖ = c⁻¹ * (c * ‖u‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * ‖b.diagonalCLM ν hν u‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)

/-- Sharpness of the orthogonal spectral gap: if `ν i₀ ≠ 0` and `|ν i₀| = c`, then `b i₀` is a
nonzero vector in `(ker (b.diagonalCLM ν hν))ᗮ` attaining `‖T (b i₀)‖ = c * ‖b i₀‖`, so no
constant strictly greater than `c` can satisfy the coercivity bound on `(ker T)ᗮ`. -/
theorem diagonalCLM_spectralGap_sharp (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) {c : ℝ} {i₀ : ι}
    (hν0 : ν i₀ ≠ 0) (hattain : |ν i₀| = c) :
    b i₀ ∈ (LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H))ᗮ ∧ b i₀ ≠ 0 ∧
      ‖b.diagonalCLM ν hν (b i₀)‖ = c * ‖b i₀‖ ∧
      ∀ C : ℝ, (∀ u ∈ (LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H))ᗮ,
        C * ‖u‖ ≤ ‖b.diagonalCLM ν hν u‖) → C ≤ c := by
  have hmem : b i₀ ∈ (LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H))ᗮ := by
    classical
    rw [b.mem_orthogonal_ker_diagonalCLM_iff_zero hν]
    intro i hi
    have hne : i ≠ i₀ := fun h ↦ hν0 (h ▸ hi)
    simp [b.repr_self, lp.single_apply, Pi.single_eq_of_ne hne]
  have hnorm_eq : ‖b.diagonalCLM ν hν (b i₀)‖ = c * ‖b i₀‖ := by
    rw [diagonalCLM_basis, norm_smul, Real.norm_eq_abs, hattain]
  refine ⟨hmem, b.orthonormal.ne_zero i₀, hnorm_eq, fun C hC ↦ ?_⟩
  have hle := hC (b i₀) hmem
  rwa [hnorm_eq, b.orthonormal.1 i₀, mul_one, mul_one] at hle

/-- Under the spectral gap hypothesis `0 < c` and `∀ i, ν i ≠ 0 → c ≤ |ν i|`, `b.diagonalCLM ν hν`
restricts to a continuous linear equivalence of `(ker (b.diagonalCLM ν hν))ᗮ` onto itself, with
explicit inverse multiplier `i ↦ if ν i = 0 then 0 else (ν i)⁻¹`. -/
noncomputable def diagonalCLMOrthogonalEquiv (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i, ν i ≠ 0 → c ≤ |ν i|) :
    (LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H))ᗮ ≃L[ℝ]
      (LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H))ᗮ := by
  classical
  let νInv : ι → ℝ := fun i ↦ if ν i = 0 then 0 else (ν i)⁻¹
  have hνInv_bdd : BddAbove (Set.range fun i ↦ |νInv i|) :=
    bddAbove_abs_of_forall_le (C := c⁻¹) fun i ↦ by
      by_cases h0 : ν i = 0
      · simp [νInv, h0, inv_nonneg.mpr hc.le]
      · simp only [νInv, h0, ↓reduceIte, abs_inv]
        exact (inv_le_inv₀ (abs_pos.mpr h0) hc).mpr (hgap i h0)
  let T : H →L[ℝ] H := b.diagonalCLM ν hν
  let S : H →L[ℝ] H := b.diagonalCLM νInv hνInv_bdd
  have hT_maps : ∀ u ∈ (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ,
      T u ∈ (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ := fun u _ ↦ by
    rw [b.mem_orthogonal_ker_diagonalCLM_iff_zero hν]; intro i hi; simp [T, hi]
  have hS_maps : ∀ u ∈ (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ,
      S u ∈ (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ := fun u _ ↦ by
    rw [b.mem_orthogonal_ker_diagonalCLM_iff_zero hν]; intro i hi; simp [S, νInv, hi]
  refine ContinuousLinearEquiv.ofContinuousLinearMap (T.restrict hT_maps) (S.restrict hS_maps)
    ?_ ?_
  · ext u; apply b.repr.injective; ext i
    have hu := (b.mem_orthogonal_ker_diagonalCLM_iff_zero hν).mp u.property
    change b.repr (T (S u.val)) i = b.repr u.val i; simp only [S, T, repr_diagonalCLM_apply]
    by_cases h0 : ν i = 0
    · simp [νInv, h0, hu i h0]
    · simp only [νInv, h0, ↓reduceIte]; rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  · ext u; apply b.repr.injective; ext i
    have hu := (b.mem_orthogonal_ker_diagonalCLM_iff_zero hν).mp u.property
    change b.repr (S (T u.val)) i = b.repr u.val i; simp only [S, T, repr_diagonalCLM_apply]
    by_cases h0 : ν i = 0
    · simp [νInv, h0, hu i h0]
    · simp only [νInv, h0, ↓reduceIte]; rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-- Forward action of `diagonalCLMOrthogonalEquiv` coincides with `b.diagonalCLM ν hν`. -/
@[simp, grind =]
theorem coe_diagonalCLMOrthogonalEquiv_apply (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i, ν i ≠ 0 → c ≤ |ν i|)
    (u : (LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H))ᗮ) :
    (b.diagonalCLMOrthogonalEquiv hν hc hgap u : H) = b.diagonalCLM ν hν u := rfl

/-- Inverse norm bound for `diagonalCLMOrthogonalEquiv`: `‖e.symm w‖ ≤ c⁻¹ * ‖w‖`. -/
theorem norm_diagonalCLMOrthogonalEquiv_symm_le (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i, ν i ≠ 0 → c ≤ |ν i|)
    (w : (LinearMap.ker (b.diagonalCLM ν hν : H →ₗ[ℝ] H))ᗮ) :
    ‖(b.diagonalCLMOrthogonalEquiv hν hc hgap).symm w‖ ≤ c⁻¹ * ‖w‖ := by
  let e := b.diagonalCLMOrthogonalEquiv hν hc hgap
  have hle := b.norm_le_inv_mul_norm_diagonalCLM_of_mem_orthogonal_ker hν hc hgap
    (e.symm w).property
  have hcoe : b.diagonalCLM ν hν (e.symm w : H) = (w : H) :=
    congrArg Subtype.val (e.apply_symm_apply w)
  simpa [e, hcoe] using hle

end KernelSpectrumAndGap

/-! ### 5. Exact Variational Morse Index and Isometric Transport -/

section MorseIndexAndTransport

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma eventually_pos_one_sub_of_tendsto_cofinite_zero {κ : ι → ℝ}
    (hκ : Tendsto κ cofinite (𝓝 0)) : ∀ᶠ i in cofinite, 0 < 1 - κ i := by
  filter_upwards [hκ.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with i hi
  rw [Real.dist_eq, sub_zero] at hi; linarith [(abs_lt.mp hi).2]

/-- If `κ : ι → ℝ` tends to `0` along `Filter.cofinite`, then `{i | 1 - κ i < 0}` is finite. -/
theorem finite_lt_zero_of_one_sub_tendsto_cofinite_zero {κ : ι → ℝ}
    (hκ : Tendsto κ cofinite (𝓝 0)) : {i : ι | 1 - κ i < 0}.Finite :=
  (eventually_cofinite.mp (eventually_pos_one_sub_of_tendsto_cofinite_zero hκ)).subset
    fun _ hi ↦ not_lt.mpr hi.le

/-- If `κ : ι → ℝ` tends to `0` along `Filter.cofinite`, then `{i | 1 - κ i = 0}` is finite. -/
theorem finite_eq_zero_of_one_sub_tendsto_cofinite_zero {κ : ι → ℝ}
    (hκ : Tendsto κ cofinite (𝓝 0)) : {i : ι | 1 - κ i = 0}.Finite :=
  (eventually_cofinite.mp (eventually_pos_one_sub_of_tendsto_cofinite_zero hκ)).subset
    fun _ (hi : 1 - κ _ = 0) ↦ by change ¬ (0 < 1 - κ _); linarith

/-- Exact variational Morse index of a bounded diagonal quadratic form: if the negative-multiplier
set `{i | ν i < 0}` is a finite set `s_neg : Finset ι`, then
`Submodule.enatMorseIndex (fun u ↦ ⟪b.diagonalCLM ν hν u, u⟫) = s_neg.card`. -/
theorem enatMorseIndex_diagonalCLM (b : HilbertBasis ι ℝ H) {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) {s_neg : Finset ι}
    (hs : ∀ i, i ∈ s_neg ↔ ν i < 0) :
    Submodule.enatMorseIndex (fun u : H ↦ ⟪b.diagonalCLM ν hν u, u⟫) = s_neg.card := by
  let Q : H → ℝ := fun u ↦ ⟪b.diagonalCLM ν hν u, u⟫
  apply le_antisymm
  · rw [Submodule.enatMorseIndex_le_iff]; intro Y _ hY
    let π : Y →ₗ[ℝ] (s_neg → ℝ) :=
      { toFun := fun y j ↦ b.repr y.val j.val
        map_add' := fun _ _ ↦ by ext j; simp
        map_smul' := fun _ _ ↦ by ext j; simp }
    have hπ_inj : Function.Injective π := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy; by_contra hy_ne
      have hQ_neg : Q y.val < 0 := hY y.val y.property (fun h0 ↦ hy_ne (Subtype.ext h0))
      have hQ_nonneg : 0 ≤ Q y.val := by
        dsimp [Q]; rw [b.inner_diagonalCLM_self_eq_tsum ν hν y.val]
        refine tsum_nonneg fun i ↦ ?_
        by_cases hi : i ∈ s_neg
        · simp [show b.repr y.val i = 0 from congrFun hy ⟨i, hi⟩]
        · exact mul_nonneg (not_lt.mp fun hlt ↦ hi ((hs i).mpr hlt)) (sq_nonneg _)
      linarith
    have hle := LinearMap.finrank_le_finrank_of_injective hπ_inj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle; exact_mod_cast hle
  · let Y_neg : Submodule ℝ H := Submodule.span ℝ (Set.range fun i : s_neg ↦ b i.val)
    have hli : LinearIndependent ℝ (fun i : s_neg ↦ b i.val) :=
      b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
    have hY_fd : FiniteDimensional ℝ Y_neg :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hY_rank : Module.finrank ℝ Y_neg = s_neg.card := by
      dsimp [Y_neg]; rw [finrank_span_eq_card hli, Fintype.card_coe]
    have hY_neg : Y_neg.IsNegDefOn Q := by
      rw [Submodule.isNegDefOn_iff]; intro u hu hu_ne
      have hsupp : ∀ i ∉ s_neg, b.repr u i = 0 := fun i hi ↦ by
        rw [b.repr_apply_apply]
        have hmem_orth : b i ∈ Y_negᗮ := by
          rw [Submodule.mem_orthogonal]; intro v hv
          refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
            rw [inner_add_left, hx, hy, add_zero]) (fun _ _ _ hx ↦ by
            rw [inner_smul_left, hx, mul_zero]) hv
          rintro _ ⟨j, rfl⟩; exact b.orthonormal.2 (fun h ↦ hi (h ▸ j.property))
        exact real_inner_comm u (b i) ▸ hmem_orth u hu
      have hsum_fin : Q u = ∑ i ∈ s_neg, ν i * (b.repr u i) ^ 2 := by
        dsimp [Q]; rw [b.inner_diagonalCLM_self_eq_tsum ν hν u]
        exact tsum_eq_sum fun i hi ↦ by simp [hsupp i hi]
      have hex_ne : ∃ i₀ ∈ s_neg, b.repr u i₀ ≠ 0 := by
        by_contra hall; push Not at hall; apply hu_ne; apply b.repr.injective; ext i
        by_cases hi : i ∈ s_neg <;> simp [hall, hsupp, hi]
      obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := hex_ne
      rw [hsum_fin]
      have hpos_neg : 0 < ∑ i ∈ s_neg, -(ν i * (b.repr u i) ^ 2) :=
        Finset.sum_pos' (fun i hi ↦ by
          linarith [mul_nonpos_of_nonpos_of_nonneg ((hs i).mp hi).le (sq_nonneg (b.repr u i))])
          ⟨i₀, hi₀_mem, by
            linarith [mul_neg_of_neg_of_pos ((hs i₀).mp hi₀_mem) (sq_pos_of_ne_zero hi₀_ne)]⟩
      rw [Finset.sum_neg_distrib] at hpos_neg; linarith
    rw [← hY_rank]; exact Submodule.finrank_le_enatMorseIndex_of_isNegDefOn hY_neg

/-- Push forward a Hilbert basis `b : HilbertBasis ι ℝ H` along a linear isometric equivalence
`Φ : H ≃ₗᵢ[ℝ] H'`. -/
noncomputable def map {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (b : HilbertBasis ι ℝ H) (Φ : H ≃ₗᵢ[ℝ] H') : HilbertBasis ι ℝ H' :=
  HilbertBasis.ofRepr (Φ.symm.trans b.repr)

/-- Evaluation of the pushed-forward Hilbert basis `b.map Φ` on an index `i`. -/
@[simp, grind =]
theorem map_apply {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (b : HilbertBasis ι ℝ H) (Φ : H ≃ₗᵢ[ℝ] H') (i : ι) : b.map Φ i = Φ (b i) := by
  apply (b.map Φ).repr.injective; ext j
  change (b.map Φ).repr (b.map Φ i) j = b.repr (Φ.symm (Φ (b i))) j
  rw [Φ.symm_apply_apply]; classical simp [HilbertBasis.repr_self]

/-- Coordinate evaluation of `(b.map Φ).repr` on `v : H'`. -/
@[simp, grind =]
theorem repr_map_apply {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (b : HilbertBasis ι ℝ H) (Φ : H ≃ₗᵢ[ℝ] H') (v : H') (i : ι) :
    (b.map Φ).repr v i = b.repr (Φ.symm v) i := rfl

/-- Conjugating `b.diagonalCLM μ hμ` by a linear isometric equivalence `Φ : H ≃ₗᵢ[ℝ] H'` gives
the diagonal operator `(b.map Φ).diagonalCLM μ hμ`. -/
theorem diagonalCLM_map {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (b : HilbertBasis ι ℝ H) (Φ : H ≃ₗᵢ[ℝ] H') (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun i ↦ |μ i|)) :
    (b.map Φ).diagonalCLM μ hμ =
      Φ.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((b.diagonalCLM μ hμ).comp Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  ext v; apply (b.map Φ).repr.injective; ext i; simp [repr_map_apply, Φ.symm_apply_apply]

/-- Isometric transport of the variational Morse index for a diagonal quadratic form: conjugating
by `Φ : H ≃ₗᵢ[ℝ] H'` preserves `Submodule.enatMorseIndex`, which equals `s_neg.card`. -/
theorem enatMorseIndex_diagonalCLM_map {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] (b : HilbertBasis ι ℝ H) (Φ : H ≃ₗᵢ[ℝ] H') {ν : ι → ℝ}
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) {s_neg : Finset ι}
    (hs : ∀ i, i ∈ s_neg ↔ ν i < 0) :
    Submodule.enatMorseIndex (fun v : H' ↦ ⟪(b.map Φ).diagonalCLM ν hν v, v⟫) = s_neg.card :=
  (b.map Φ).enatMorseIndex_diagonalCLM hν hs

end MorseIndexAndTransport

/-! ### 6. Concrete Nontrivial Witnesses on `ℓ²(ℕ, ℝ)` -/

section Witnesses

/-- Concrete compact-perturbation multiplier `κ n = 2 / (n + 1 : ℝ)` on `ℕ`. -/
noncomputable def twoDivSucc (n : ℕ) : ℝ := 2 / ((n : ℝ) + 1)

/-- Shifted multiplier `ν n = 1 - 2 / (n + 1 : ℝ)` on `ℕ`, with `ν 0 = -1`, `ν 1 = 0`, and
`ν n ≥ 1 / 3` for all `n ≥ 2`. -/
noncomputable def oneSubTwoDivSucc (n : ℕ) : ℝ := 1 - twoDivSucc n

/-- Definitional unfolding of `twoDivSucc`. -/
theorem twoDivSucc_def (n : ℕ) : twoDivSucc n = 2 / ((n : ℝ) + 1) := rfl

/-- Definitional unfolding of `oneSubTwoDivSucc`. -/
theorem oneSubTwoDivSucc_def (n : ℕ) : oneSubTwoDivSucc n = 1 - twoDivSucc n := rfl

/-- `twoDivSucc n = 2 / (n + 1)` tends to `0` along `Filter.cofinite`. -/
theorem tendsto_twoDivSucc_cofinite : Tendsto twoDivSucc cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Uniform upper bound `|twoDivSucc n| ≤ 2` for all `n : ℕ`. -/
theorem abs_twoDivSucc_le (n : ℕ) : |twoDivSucc n| ≤ 2 := by
  have hpos : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [twoDivSucc_def, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; linarith

/-- Uniform upper bound `|oneSubTwoDivSucc n| ≤ 1` for all `n : ℕ`. -/
theorem abs_oneSubTwoDivSucc_le (n : ℕ) : |oneSubTwoDivSucc n| ≤ 1 := by
  rw [oneSubTwoDivSucc_def, twoDivSucc_def]
  have h0 : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
  have h2 : 2 / ((n : ℝ) + 1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Concrete nontrivial witness on `lp (fun _ : ℕ ↦ ℝ) 2` (`stdL2Basis`) with
`κ n = 2 / (n + 1)` and `L = I - K = diag(1 - 2 / (n + 1))`, realizing simultaneously:
compactness of `K`, Fredholmness and index `0` of `L = I - K`, `dim ker L = 1`,
`enatMorseIndex Q_L = 1`, and sharp spectral gap `1 / 3` on `(ker L)ᗮ` attained at `n = 2`. -/
theorem diagonalFredholm_stdL2_witness :
    let hκ := bddAbove_abs_of_tendsto_cofinite_zero tendsto_twoDivSucc_cofinite
    let hν : BddAbove (Set.range fun n ↦ |oneSubTwoDivSucc n|) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact abs_oneSubTwoDivSucc_le n⟩
    let K := stdL2Basis.diagonalCLM twoDivSucc hκ
    let L := ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) - K
    IsCompactOperator K ∧ L.IsFredholm ∧
      LinearMap.index (L : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) = 0 ∧
      L = stdL2Basis.diagonalCLM oneSubTwoDivSucc hν ∧
      Module.finrank ℝ (LinearMap.ker (L : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)) = 1 ∧
      Submodule.enatMorseIndex (fun u ↦ ⟪L u, u⟫) = 1 ∧
      (∀ u ∈ (LinearMap.ker (L : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))ᗮ,
        (1 / 3 : ℝ) * ‖u‖ ≤ ‖L u‖) ∧
      (stdL2Basis 2 ∈ (LinearMap.ker (L : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))ᗮ ∧
        ‖L (stdL2Basis 2)‖ = (1 / 3 : ℝ) * ‖stdL2Basis 2‖) := by
  intro hκ hν K L
  have hLeq : L = stdL2Basis.diagonalCLM oneSubTwoDivSucc hν := by
    rw [show L = ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
        stdL2Basis.diagonalCLM twoDivSucc hκ from rfl,
      stdL2Basis.id_sub_diagonalCLM hκ (bddAbove_abs_one_sub hκ)]
    exact stdL2Basis.diagonalCLM_congr _ hν fun _ ↦ rfl
  have hzero : ∀ n : ℕ, n ∈ ({1} : Finset ℕ) ↔ oneSubTwoDivSucc n = 0 := fun n ↦ by
    rw [Finset.mem_singleton, oneSubTwoDivSucc_def, twoDivSucc_def]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨by rintro rfl; norm_num, fun h ↦ ?_⟩
    have h2 : (n : ℝ) + 1 = 2 := by
      have := (div_eq_iff hpos.ne').mp (show 2 / ((n : ℝ) + 1) = 1 by linarith); linarith
    exact_mod_cast (show (n : ℝ) = 1 by linarith)
  have hneg : ∀ n : ℕ, n ∈ ({0} : Finset ℕ) ↔ oneSubTwoDivSucc n < 0 := fun n ↦ by
    rw [Finset.mem_singleton, oneSubTwoDivSucc_def, twoDivSucc_def]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨by rintro rfl; norm_num, fun h ↦ ?_⟩
    have h2 : (n : ℝ) + 1 < 2 := by
      have := (lt_div_iff₀ hpos).mp (show 1 < 2 / ((n : ℝ) + 1) by linarith); linarith
    have hn' : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
  have hgap : ∀ n : ℕ, oneSubTwoDivSucc n ≠ 0 → (1 / 3 : ℝ) ≤ |oneSubTwoDivSucc n| := by
    intro n hn
    match n with
    | 0 => rw [oneSubTwoDivSucc_def, twoDivSucc_def]; norm_num
    | 1 => exfalso; exact hn (by rw [oneSubTwoDivSucc_def, twoDivSucc_def]; norm_num)
    | k + 2 =>
      rw [oneSubTwoDivSucc_def, twoDivSucc_def]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hle : 2 / (((k + 2 : ℕ) : ℝ) + 1) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith
      exact (show (1 / 3 : ℝ) ≤ 1 - 2 / (((k + 2 : ℕ) : ℝ) + 1) by linarith).trans (le_abs_self _)
  have h2_val : oneSubTwoDivSucc 2 = 1 / 3 := by rw [oneSubTwoDivSucc_def, twoDivSucc_def]; norm_num
  have hker_rank :
      Module.finrank ℝ (LinearMap.ker (L : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)) =
        1 := by rw [hLeq]; simpa using stdL2Basis.finrank_ker_diagonalCLM hν hzero
  have hmorse : Submodule.enatMorseIndex (fun u ↦ ⟪L u, u⟫) = 1 := by
    rw [hLeq]; simpa using stdL2Basis.enatMorseIndex_diagonalCLM hν hneg
  have hcoerc :
      ∀ u ∈ (LinearMap.ker (L : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))ᗮ,
        (1 / 3 : ℝ) * ‖u‖ ≤ ‖L u‖ := by
    rw [hLeq]; intro u hu
    exact stdL2Basis.mul_norm_le_norm_diagonalCLM_of_mem_orthogonal_ker hν (by norm_num) hgap hu
  have hsharp := stdL2Basis.diagonalCLM_spectralGap_sharp hν (i₀ := 2) (c := 1 / 3)
    (by rw [h2_val]; norm_num) (by rw [h2_val]; norm_num)
  refine ⟨stdL2Basis.isCompactOperator_diagonalCLM tendsto_twoDivSucc_cofinite hκ,
    stdL2Basis.isFredholm_id_sub_diagonalCLM tendsto_twoDivSucc_cofinite hκ,
    stdL2Basis.index_id_sub_diagonalCLM tendsto_twoDivSucc_cofinite hκ,
    hLeq, hker_rank, hmorse, hcoerc, ?_⟩
  rw [hLeq]; exact ⟨hsharp.1, hsharp.2.2.1⟩

/-- Negative separation witness: the constant-one diagonal operator on the infinite-dimensional
space `lp (fun _ : ℕ ↦ ℝ) 2` is not compact (showing that the cofinite-decay hypothesis in
`isCompactOperator_diagonalCLM` cannot be omitted). -/
theorem not_isCompactOperator_diagonalCLM_one_stdL2 :
    ¬ IsCompactOperator (stdL2Basis.diagonalCLM (fun _ : ℕ ↦ (1 : ℝ))
      (bddAbove_abs_of_forall_le fun _ ↦ le_rfl)) := by
  rw [stdL2Basis.diagonalCLM_one]; intro hcomp
  have hfin : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    isCompactOperator_id_iff_finiteDimensional.mp hcomp
  have hcard : Cardinal.mk ℕ ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    stdL2Basis.orthonormal.linearIndependent.cardinal_le_rank
  exact (Cardinal.mk_nat ▸ hcard).not_gt (Module.rank_lt_aleph0_iff.mpr hfin)

end Witnesses

end HilbertBasis
