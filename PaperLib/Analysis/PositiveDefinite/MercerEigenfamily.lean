module

public import PaperLib.Analysis.PositiveDefinite.MercerTrace

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Uniform Mercer Eigenfunction Expansion on Compact Metric Spaces and Compact Intervals

On a compact metric space `X` equipped with a finite open-positive Borel measure `μ`, this module
upgrades Hilbert–Schmidt spectral diagonalization and the Mercer trace theorem
(`PaperLib.Analysis.PositiveDefinite.MercerTrace`) to unconditional pointwise and uniform
convergence of the Mercer eigenfunction series in `C(X × X, ℝ)`:

1. **Continuous rank-one outer-product kernels**:
   for `φ ψ : C(X, ℝ)`, `mercerRankOneKernel φ ψ : C(X × X, ℝ)` sends `(x, y) ↦ φ x * ψ y`,
   satisfies `(mercerRankOneKernel φ ψ) (x, y) = (mercerRankOneKernel ψ φ) (y, x)`, and induces the
   rank-one integral operator `u ↦ ⟪ψ.toLp 2 μ ℝ, u⟫_ℝ • φ.toLp 2 μ ℝ` on `Lp ℝ 2 μ`.
2. **Custom-eigenfamily Mercer uniform expansion**:
   for any index type `ι`, real eigenvalues `ν : ι → ℝ`, and continuous functions `φ : ι → C(X, ℝ)`
   whose `L²(μ)` classes are orthonormal and satisfy `∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x`,
   positivity of `T_K` forces `0 ≤ ν i` and makes every finite remainder kernel
   `K - ∑ i ∈ F, ν i • mercerRankOneKernel (φ i) (φ i)` operator-positive and finite-matrix
   positive semidefinite, yielding Bessel bounds, remainder Cauchy–Schwarz bounds, and summability
   of both `i ↦ ν i * (φ i x) ^ 2` and `ν`. Under the spectral completeness condition that `T_K u`
   vanishes whenever `u` is orthogonal to all `(φ i).toLp 2 μ ℝ`, unconditional Banach-space
   summability of `i ↦ (ν i * φ i x) • φ i` in `C(X, ℝ)`, open-positivity of `μ`, Dini's theorem
   along `Filter.atTop : Filter (Finset ι)`, and remainder Cauchy–Schwarz yield pointwise
   identity `∑' i, ν i * φ i x * φ i y = K (x, y)`, uniform diagonal convergence, `HasSum` in
   `C(X × X, ℝ)`, uniform convergence on `X × X`, `HasSum ν (∫ x, K (x, x) ∂μ)`, and sequential
   `Finset.range N` corollaries when `ι = ℕ`.
3. **Canonical countable Mercer expansion**:
   extracting the strictly positive eigenvalues from a compact self-adjoint Hilbert basis of `T_K`
   constructs a countable index type `ι`, positive eigenvalues `ν : ι → ℝ`, and continuous
   eigenfunctions `φ : ι → C(X, ℝ)` realizing the full uniform Mercer expansion of `K`.
4. **Compact-interval `Set.Icc a b` (`a < b`) specializations and `[Nontrivial]` witnesses**:
   specializing to `Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume` provides ergonomic
   interval-integral (`∫ y in a..b, ...`) custom-eigenfamily (`ι` and `ℕ`) and canonical Mercer
   expansions, together with concrete unit-interval witnesses (`K ≡ 1` and a Legendre rank-two
   sharpness counterexample showing that dropping a positive eigenmode from `hspan` breaks diagonal
   and trace equality).

## Main declarations

- `MeasureTheory.mercerRankOneKernel`, `MeasureTheory.mercerRankOneKernel_def`,
  `MeasureTheory.mercerRankOneKernel_apply`, `MeasureTheory.mercerRankOneKernel_swap`,
  `MeasureTheory.mercerRankOneKernel_symm`,
  `MeasureTheory.hilbertSchmidtIntegralCLM_mercerRankOneKernel`.
- `MeasureTheory.mercer_eigenvalue_nonneg`,
  `MeasureTheory.isPositive_hilbertSchmidtIntegralCLM_mercer_remainder`,
  `MeasureTheory.posSemidef_mercer_remainder`,
  `MeasureTheory.sum_eigenvalue_mul_sq_le_diag`,
  `MeasureTheory.sq_mercer_remainder_le_mul_diag`,
  `MeasureTheory.summable_mercer_diag`,
  `MeasureTheory.sum_mercer_eigenvalue_le_integral_diag`,
  `MeasureTheory.summable_mercer_eigenvalue`,
  `MeasureTheory.hasSum_mercer_pointwise`, `MeasureTheory.tsum_mercer_pointwise`,
  `MeasureTheory.hasSum_mercer_diag`, `MeasureTheory.tsum_mercer_diag`,
  `MeasureTheory.tendstoUniformly_mercer_diag`,
  `MeasureTheory.hasSum_continuousMap_mercer`,
  `MeasureTheory.tendstoUniformly_mercer`,
  `MeasureTheory.hasSum_mercer_trace`, `MeasureTheory.tsum_mercer_trace`,
  `MeasureTheory.tendstoUniformly_nat_mercer_diag`,
  `MeasureTheory.tendstoUniformly_nat_mercer`.
- `MeasureTheory.exists_countable_mercer_expansion`.
- `MeasureTheory.hasSum_continuousMap_mercer_Icc`,
  `MeasureTheory.tendstoUniformly_mercer_Icc`,
  `MeasureTheory.hasSum_mercer_pointwise_Icc`,
  `MeasureTheory.hasSum_mercer_trace_Icc`,
  `MeasureTheory.tendstoUniformly_nat_mercer_Icc`,
  `MeasureTheory.tendstoUniformly_nat_mercer_diag_Icc`,
  `MeasureTheory.exists_countable_mercer_expansion_Icc`,
  `MeasureTheory.mercer_const_one_expansion_witness_Icc_zero_one`,
  `MeasureTheory.mercer_incomplete_span_sharpness_witness_Icc_zero_one`.
-/

public section

noncomputable section

open Filter Finset Function Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix

namespace MeasureTheory

/-! ### Continuous rank-one outer-product kernels -/

section RankOneKernel

variable {X : Type*} [TopologicalSpace X]

/-- Continuous rank-one outer-product kernel `(x, y) ↦ φ x * ψ y` on `X × X` associated with
continuous real-valued functions `φ ψ : C(X, ℝ)`. -/
def mercerRankOneKernel (φ ψ : C(X, ℝ)) : C(X × X, ℝ) where
  toFun p := φ p.1 * ψ p.2
  continuous_toFun := (φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)

/-- Definitional unfolding of `MeasureTheory.mercerRankOneKernel`. -/
theorem mercerRankOneKernel_def (φ ψ : C(X, ℝ)) :
    mercerRankOneKernel φ ψ =
      ⟨fun p ↦ φ p.1 * ψ p.2,
        (φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)⟩ := by
  rfl

@[simp, grind =]
theorem mercerRankOneKernel_apply (φ ψ : C(X, ℝ)) (p : X × X) :
    mercerRankOneKernel φ ψ p = φ p.1 * ψ p.2 := by
  rfl

/-- Swapping arguments in `mercerRankOneKernel φ ψ` exchanges `φ` and `ψ`. -/
theorem mercerRankOneKernel_swap (φ ψ : C(X, ℝ)) (x y : X) :
    mercerRankOneKernel φ ψ (x, y) = mercerRankOneKernel ψ φ (y, x) := by
  simp [mul_comm]

/-- Diagonal outer-product kernels `mercerRankOneKernel φ φ` are symmetric. -/
theorem mercerRankOneKernel_symm (φ : C(X, ℝ)) (x y : X) :
    mercerRankOneKernel φ φ (x, y) = mercerRankOneKernel φ φ (y, x) := by
  simp [mul_comm]

end RankOneKernel

section RankOneIntegral

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- Action of `hilbertSchmidtIntegralCLM` on the `L²(μ × μ)` class of `mercerRankOneKernel φ ψ`:
`T_{φ ⊗ ψ} u = ⟪ψ.toLp 2 μ ℝ, u⟫_ℝ • φ.toLp 2 μ ℝ`. -/
theorem hilbertSchmidtIntegralCLM_mercerRankOneKernel (φ ψ : C(X, ℝ)) (u : Lp ℝ 2 μ) :
    hilbertSchmidtIntegralCLM ((mercerRankOneKernel φ ψ).toLp 2 (μ.prod μ) ℝ) u =
      ⟪ψ.toLp 2 μ ℝ, u⟫_ℝ • φ.toLp 2 μ ℝ := by
  have hinner : ⟪ψ.toLp 2 μ ℝ, u⟫_ℝ = ∫ y : X, ψ y * u y ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod
      ((mercerRankOneKernel φ ψ).coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)),
    Lp.coeFn_smul (⟪ψ.toLp 2 μ ℝ, u⟫_ℝ) (φ.toLp 2 μ ℝ),
    φ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hx hsmul hφ
  have hint :
      (∫ y : X, ((mercerRankOneKernel φ ψ).toLp 2 (μ.prod μ) ℝ) (x, y) * u y ∂μ) =
        ∫ y : X, φ x * (ψ y * u y) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hx] with y hy
    rw [hy, mercerRankOneKernel_apply]
    ring
  rw [hint, integral_const_mul, hsmul, Pi.smul_apply, hφ, smul_eq_mul, hinner, mul_comm]

end RankOneIntegral

/-! ### Custom-eigenfamily Mercer uniform expansion on compact metric spaces -/

section CustomMercerExpansion

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

private theorem continuousMap_integrable {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {ν : Measure α} [IsFiniteMeasure ν] (f : C(α, ℝ)) :
    Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem continuous_integral_kernel_mul (K : C(X × X, ℝ)) (u : Lp ℝ 2 μ) :
    Continuous (fun x : X ↦ ∫ y : X, K (x, y) * u y ∂μ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hu_int : Integrable (fun y : X ↦ |u y|) μ := by
    simpa using ((Lp.memLp u).integrable one_le_two).norm
  set I : ℝ := ∫ y : X, |u y| ∂μ
  have hI_pos : 0 < I + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := (Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous K.continuous)) (ε / (I + 1)) (div_pos hε hI_pos)
  refine ⟨δ, hδ_pos, fun x' hx' ↦ ?_⟩
  have hint_x (z : X) : Integrable (fun y : X ↦ K (z, y) * u y) μ :=
    memLp_one_iff_integrable.1 (((⟨fun y ↦ K (z, y),
      K.continuous.comp (Continuous.prodMk_right z)⟩ : C(X, ℝ)).memLp (p := 2) (μ := μ) ℝ).mul
      (Lp.memLp u))
  rw [Real.dist_eq, ← integral_sub (hint_x x') (hint_x x)]
  calc |∫ y : X, (K (x', y) * u y - K (x, y) * u y) ∂μ|
      = ‖∫ y : X, (K (x', y) * u y - K (x, y) * u y) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y : X, ‖K (x', y) * u y - K (x, y) * u y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : X, (ε / (I + 1)) * |u y| ∂μ := by
        refine integral_mono ((hint_x x').sub (hint_x x)).norm (hu_int.const_mul _) fun y ↦ ?_
        have hp : dist (x', y) (x, y) < δ := by
          rw [Prod.dist_eq, dist_self]; exact max_lt hx' hδ_pos
        have hK : |K (x', y) - K (x, y)| ≤ ε / (I + 1) := (Real.dist_eq _ _ ▸ hδ_uc hp).le
        rw [Real.norm_eq_abs, show K (x', y) * u y - K (x, y) * u y =
          (K (x', y) - K (x, y)) * u y by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)
    _ = (ε / (I + 1)) * I := integral_const_mul _ _
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hI_pos]; linarith

private theorem toLp_integral_kernel_mul (K : C(X × X, ℝ)) (u : Lp ℝ 2 μ) :
    (⟨fun x : X ↦ ∫ y : X, K (x, y) * u y ∂μ, continuous_integral_kernel_mul K u⟩ :
      C(X, ℝ)).toLp 2 μ ℝ =
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u := by
  set g : C(X, ℝ) := ⟨fun x : X ↦ ∫ y : X, K (x, y) * u y ∂μ, continuous_integral_kernel_mul K u⟩
  refine Lp.ext ?_
  filter_upwards [g.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
    coeFn_hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u,
    Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))]
    with x hgx hTKx hKx
  rw [hgx, hTKx]
  dsimp only [g, ContinuousMap.coe_mk]
  refine integral_congr_ae ?_
  filter_upwards [hKx] with y hy
  rw [hy]

private theorem hilbertSchmidtIntegralCLM_eigenfunction_toLp {K : C(X × X, ℝ)} {ι : Type*}
    {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x) (i : ι) :
    hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) ((φ i).toLp 2 μ ℝ) =
      ν i • (φ i).toLp 2 μ ℝ := by
  rw [← toLp_integral_kernel_mul K ((φ i).toLp 2 μ ℝ), ← map_smul]
  congr 1
  ext x
  rw [ContinuousMap.coe_mk, smul_apply, smul_eq_mul, ← heig i x]
  refine integral_congr_ae ?_
  filter_upwards [(φ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
  rw [hy]

private theorem inner_toLp_continuousMap_left (f : C(X, ℝ)) (v : Lp ℝ 2 μ) :
    ⟪f.toLp 2 μ ℝ, v⟫_ℝ = ∫ y : X, f y * v y ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem eq_zero_of_toLp_eq_zero [μ.IsOpenPosMeasure] {f : C(X, ℝ)}
    (hf : f.toLp 2 μ ℝ = 0) (y : X) : f y = 0 := by
  by_contra hy
  have hae : ∀ᵐ z ∂μ, f z = 0 := by
    filter_upwards [f.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ), Lp.coeFn_zero ℝ 2 μ] with z hz h0
    rw [← hz, hf, h0, Pi.zero_apply]
  exact ((isOpen_ne_fun f.continuous continuous_const).measure_pos μ ⟨y, hy⟩).ne' (ae_iff.1 hae)

/-- Every eigenvalue of a continuous `L²(μ)`-orthonormal eigenfamily of a continuous
positive-semidefinite kernel `K : C(X × X, ℝ)` is nonnegative. -/
theorem mercer_eigenvalue_nonneg {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x) (i : ι) :
    0 ≤ ν i := by
  have hpos :=
    (isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (μ := μ) hK_psd).inner_nonneg_right
      ((φ i).toLp 2 μ ℝ)
  rwa [hilbertSchmidtIntegralCLM_eigenfunction_toLp heig i, inner_smul_right,
    real_inner_self_eq_norm_sq, horth.1 i, one_pow, mul_one] at hpos

/-- For any finite subset `F : Finset ι` of an `L²(μ)`-orthonormal continuous eigenfamily of a
continuous positive-semidefinite kernel `K : C(X × X, ℝ)`, the remainder kernel
`K - ∑ i ∈ F, ν i • mercerRankOneKernel (φ i) (φ i)` induces a positive integral operator on
`Lp ℝ 2 μ`. -/
theorem isPositive_hilbertSchmidtIntegralCLM_mercer_remainder {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x) (F : Finset ι) :
    (hilbertSchmidtIntegralCLM
      ((K - ∑ i ∈ F, ν i • mercerRankOneKernel (φ i) (φ i)).toLp 2 (μ.prod μ) ℝ)).IsPositive := by
  classical
  have hK_symm : ∀ x y, K (x, y) = K (y, x) := fun x y ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hK_psd 2 ![x, y]).1 1) 0
  set R_F : C(X × X, ℝ) := K - ∑ i ∈ F, ν i • mercerRankOneKernel (φ i) (φ i)
  have hRF_symm : ∀ x y, R_F (x, y) = R_F (y, x) := fun x y ↦ by
    simp only [R_F, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, mercerRankOneKernel_apply, hK_symm x y]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hTK_pos : (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).IsPositive :=
    isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (μ := μ) hK_psd
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
  let e (i : ι) : Lp ℝ 2 μ := (φ i).toLp 2 μ ℝ
  have horth_e : Orthonormal ℝ e := horth
  have hTR_sa : IsSelfAdjoint (hilbertSchmidtIntegralCLM (R_F.toLp 2 (μ.prod μ) ℝ)) := by
    refine isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
      (adjointKernelL2_eq_iff.2 ?_)
    filter_upwards [R_F.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ),
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
        (R_F.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))] with p hp hpswap
    change starRingEnd ℝ ((R_F.toLp 2 (μ.prod μ) ℝ) p.swap) = (R_F.toLp 2 (μ.prod μ) ℝ) p
    have hpswap' : (R_F.toLp 2 (μ.prod μ) ℝ) p.swap = R_F p.swap := hpswap
    rw [hpswap', hp, conj_trivial, Prod.swap, hRF_symm]
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨hTR_sa, fun u ↦ ?_⟩
  rw [real_inner_comm]
  have hTR_apply :
      hilbertSchmidtIntegralCLM (R_F.toLp 2 (μ.prod μ) ℝ) u =
        T_K u - ∑ i ∈ F, (ν i * ⟪e i, u⟫_ℝ) • e i := by
    simp only [R_F, T_K, e, map_sub, map_sum, map_smul, sub_apply, sum_apply, smul_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hilbertSchmidtIntegralCLM_mercerRankOneKernel, smul_smul]
  rw [hTR_apply]
  let u_F : Lp ℝ 2 μ := ∑ i ∈ F, ⟪e i, u⟫_ℝ • e i
  let u_rem : Lp ℝ 2 μ := u - u_F
  have hu_rem_orth (i : ι) (hi : i ∈ F) : ⟪e i, u_rem⟫_ℝ = 0 := by
    simp only [u_rem, u_F, inner_sub_right, inner_sum, inner_smul_right]
    have hterm (j : ι) : ⟪e j, u⟫_ℝ * ⟪e i, e j⟫_ℝ = if j = i then ⟪e i, u⟫_ℝ else 0 := by
      by_cases hji : j = i
      · subst hji; rw [real_inner_self_eq_norm_sq, horth_e.1, one_pow, mul_one]; simp
      · rw [horth_e.inner_eq_zero (Ne.symm hji), mul_zero]; simp [hji]
    simp_rw [hterm, Finset.sum_ite_eq' F i]
    simp [hi]
  have hTK_uF : T_K u_F = ∑ i ∈ F, (ν i * ⟪e i, u⟫_ℝ) • e i := by
    simp only [u_F, T_K, e, map_sum, map_smul,
      hilbertSchmidtIntegralCLM_eigenfunction_toLp heig, smul_smul, mul_comm]
  have hproj_orth : ⟪u_F, T_K u_rem⟫_ℝ = 0 := by
    refine (hTK_pos.isSymmetric u_F u_rem).symm.trans ?_
    change ⟪T_K u_F, u_rem⟫_ℝ = 0
    rw [hTK_uF, sum_inner]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [inner_smul_left, conj_trivial, hu_rem_orth i hi, mul_zero]
  rw [← hTK_uF, ← map_sub]
  nth_rw 1 [(sub_add_cancel u u_F).symm]
  rw [inner_add_left, add_comm ⟪u_rem, _⟫_ℝ, hproj_orth, zero_add]
  exact hTK_pos.inner_nonneg_right u_rem

/-- On a compact metric space with a finite open-positive Borel measure `μ`, every finite Mercer
remainder kernel `K - ∑ i ∈ F, ν i • mercerRankOneKernel (φ i) (φ i)` is positive semidefinite on
all finite point configurations. -/
theorem posSemidef_mercer_remainder [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x)
    (F : Finset ι) (n : ℕ) (x : Fin n → X) :
    (Matrix.of fun j k ↦
      (K - ∑ i ∈ F, ν i • mercerRankOneKernel (φ i) (φ i)) (x j, x k)).PosSemidef := by
  have hK_symm : ∀ a b, K (a, b) = K (b, a) := fun a b ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hK_psd 2 ![a, b]).1 1) 0
  have hRF_symm : ∀ a b,
      (K - ∑ i ∈ F, ν i • mercerRankOneKernel (φ i) (φ i)) (a, b) =
        (K - ∑ i ∈ F, ν i • mercerRankOneKernel (φ i) (φ i)) (b, a) := fun a b ↦ by
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, mercerRankOneKernel_apply, hK_symm a b]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact posSemidef_of_isPositive_hilbertSchmidtIntegralCLM hRF_symm
    (isPositive_hilbertSchmidtIntegralCLM_mercer_remainder hK_psd horth heig F) n x

/-- **Pointwise Bessel inequality for Mercer eigenfunctions**: for every finite subset
`F : Finset ι` and every `x : X`, `∑ i ∈ F, ν i * (φ i x) ^ 2 ≤ K (x, x)`. -/
theorem sum_eigenvalue_mul_sq_le_diag [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x) (F : Finset ι) (x : X) :
    ∑ i ∈ F, ν i * (φ i x) ^ 2 ≤ K (x, x) := by
  have h0 := (posSemidef_mercer_remainder hK_psd horth heig F 1 ![x]).dotProduct_mulVec_nonneg ![1]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_one, Fin.isValue,
    Matrix.cons_val_zero, Pi.star_apply, RCLike.star_def, conj_trivial, one_mul, mul_one,
    sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul, mercerRankOneKernel_apply, ← sq] at h0
  linarith

/-- **Remainder Cauchy–Schwarz inequality**: for every finite subset `F : Finset ι` and `x, y : X`,
`(K (x, y) - ∑ i ∈ F, ν i * φ i x * φ i y) ^ 2` is bounded by the product of the diagonal
remainders at `x` and `y`. -/
theorem sq_mercer_remainder_le_mul_diag [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x) (F : Finset ι) (x y : X) :
    (K (x, y) - ∑ i ∈ F, ν i * φ i x * φ i y) ^ 2 ≤
      (K (x, x) - ∑ i ∈ F, ν i * (φ i x) ^ 2) * (K (y, y) - ∑ i ∈ F, ν i * (φ i y) ^ 2) := by
  set R : C(X × X, ℝ) := K - ∑ i ∈ F, ν i • mercerRankOneKernel (φ i) (φ i)
  have hpsd2 := posSemidef_mercer_remainder hK_psd horth heig F 2 ![x, y]
  have hsymm : R (y, x) = R (x, y) := by
    simpa [R, Matrix.conjTranspose_apply] using congrFun (congrFun hpsd2.1 0) 1
  have hquad (t s : ℝ) : 0 ≤ t ^ 2 * R (x, x) + 2 * t * s * R (x, y) + s ^ 2 * R (y, y) := by
    have hq := hpsd2.dotProduct_mulVec_nonneg ![t, s]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply,
      RCLike.star_def, conj_trivial] at hq
    change 0 ≤ t * (R (x, x) * t + R (x, y) * s) + s * (R (y, x) * t + R (y, y) * s) at hq
    rw [hsymm] at hq
    linarith
  have hRx : R (x, x) = K (x, x) - ∑ i ∈ F, ν i * (φ i x) ^ 2 := by
    simp [R, sq]
  have hRy : R (y, y) = K (y, y) - ∑ i ∈ F, ν i * (φ i y) ^ 2 := by
    simp [R, sq]
  have hRxy : R (x, y) = K (x, y) - ∑ i ∈ F, ν i * φ i x * φ i y := by
    simp [R, mul_assoc]
  rw [← hRx, ← hRy, ← hRxy]
  have hAx : 0 ≤ R (x, x) := by
    rw [hRx]; linarith [sum_eigenvalue_mul_sq_le_diag hK_psd horth heig F x]
  have hCy : 0 ≤ R (y, y) := by
    rw [hRy]; linarith [sum_eigenvalue_mul_sq_le_diag hK_psd horth heig F y]
  rcases eq_or_lt_of_le hAx with hA0 | hA_pos
  · nlinarith [hquad (-(R (y, y) + 1)) (R (x, y))]
  · nlinarith [hquad (-R (x, y)) (R (x, x))]

/-- For every `x : X`, the Mercer diagonal series `i ↦ ν i * (φ i x) ^ 2` is summable. -/
theorem summable_mercer_diag [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x) (x : X) :
    Summable (fun i ↦ ν i * (φ i x) ^ 2) :=
  summable_of_sum_le
    (fun i ↦ mul_nonneg (mercer_eigenvalue_nonneg hK_psd horth heig i) (sq_nonneg _))
    (fun F ↦ sum_eigenvalue_mul_sq_le_diag hK_psd horth heig F x)

/-- Every finite partial sum of Mercer eigenvalues is bounded by the diagonal integral
`∫ x, K (x, x) ∂μ`. -/
theorem sum_mercer_eigenvalue_le_integral_diag [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x) (F : Finset ι) :
    ∑ i ∈ F, ν i ≤ ∫ x, K (x, x) ∂μ := by
  have hφ_sq_int (i : ι) : ∫ x, (φ i x) ^ 2 ∂μ = 1 := by
    have hnorm : ‖(φ i).toLp 2 μ ℝ‖ ^ 2 = 1 := by rw [horth.1 i, one_pow]
    rw [← real_inner_self_eq_norm_sq, inner_toLp_continuousMap_left] at hnorm
    rw [← hnorm]
    refine integral_congr_ae ?_
    filter_upwards [(φ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hx
    rw [hx, sq]
  have hterm_int (i : ι) : Integrable (fun x : X ↦ ν i * (φ i x) ^ 2) μ :=
    continuousMap_integrable ⟨_, continuous_const.mul ((φ i).continuous.pow 2)⟩
  have hdiag_int : Integrable (fun x : X ↦ K (x, x)) μ :=
    continuousMap_integrable ⟨_, K.continuous.comp (continuous_id.prodMk continuous_id)⟩
  have hmono : ∫ x, (∑ i ∈ F, ν i * (φ i x) ^ 2) ∂μ ≤ ∫ x, K (x, x) ∂μ :=
    integral_mono (integrable_finsetSum F fun i _ ↦ hterm_int i) hdiag_int
      (sum_eigenvalue_mul_sq_le_diag hK_psd horth heig F)
  rw [integral_finsetSum F fun i _ ↦ hterm_int i] at hmono
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans_le hmono
  rw [integral_const_mul, hφ_sq_int i, mul_one]

/-- The Mercer eigenvalues `ν : ι → ℝ` of any continuous `L²(μ)`-orthonormal eigenfamily of `K` are
summable. -/
theorem summable_mercer_eigenvalue [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x) :
    Summable ν :=
  summable_of_sum_le (mercer_eigenvalue_nonneg hK_psd horth heig)
    (sum_mercer_eigenvalue_le_integral_diag hK_psd horth heig)

private theorem summable_section_mercer [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x) (x : X) :
    Summable (fun i : ι ↦ (ν i * φ i x) • φ i) := by
  have hν : ∀ i, 0 ≤ ν i := mercer_eigenvalue_nonneg hK_psd horth heig
  have hdiag_x : Summable (fun i : ι ↦ ν i * (φ i x) ^ 2) :=
    summable_mercer_diag hK_psd horth heig x
  rw [summable_iff_vanishing_norm]
  intro ε hε
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  set M : ℝ := ‖K‖ + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg K) zero_lt_one
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hdiag_x (δ ^ 2 / M) (div_pos (sq_pos_of_pos hδ)
    hM_pos)
  refine ⟨s, fun G hGs ↦ ?_⟩
  have hle : ‖∑ i ∈ G, (ν i * φ i x) • φ i‖ ≤ δ := by
    rw [ContinuousMap.norm_le _ hδ.le]
    intro y
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Real.norm_eq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq G
      (fun i ↦ Real.sqrt (ν i) * φ i x) (fun i ↦ Real.sqrt (ν i) * φ i y)
    have hcs_lhs :
        ∑ i ∈ G, (Real.sqrt (ν i) * φ i x) * (Real.sqrt (ν i) * φ i y) =
          ∑ i ∈ G, (ν i * φ i x) * φ i y := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc (Real.sqrt (ν i) * φ i x) * (Real.sqrt (ν i) * φ i y)
          = (Real.sqrt (ν i) * Real.sqrt (ν i)) * φ i x * φ i y := by ring
        _ = (ν i * φ i x) * φ i y := by rw [Real.mul_self_sqrt (hν i)]
    have hcs_x : ∑ i ∈ G, (Real.sqrt (ν i) * φ i x) ^ 2 = ∑ i ∈ G, ν i * (φ i x) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hν i)]
    have hcs_y : ∑ i ∈ G, (Real.sqrt (ν i) * φ i y) ^ 2 = ∑ i ∈ G, ν i * (φ i y) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hν i)]
    rw [hcs_lhs, hcs_x, hcs_y] at hcs
    have hGx_nn : 0 ≤ ∑ i ∈ G, ν i * (φ i x) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν i) (sq_nonneg _)
    have hGx_lt : ∑ i ∈ G, ν i * (φ i x) ^ 2 ≤ δ ^ 2 / M := by
      have h1 := (hs G hGs).le
      rwa [Real.norm_eq_abs, abs_of_nonneg hGx_nn] at h1
    have hGy_le : ∑ i ∈ G, ν i * (φ i y) ^ 2 ≤ M := by
      have h1 := sum_eigenvalue_mul_sq_le_diag hK_psd horth heig G y
      have h2 : K (y, y) ≤ ‖K‖ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
          (ContinuousMap.norm_coe_le_norm K (y, y)))
      linarith
    have hprod_le : (∑ i ∈ G, (ν i * φ i x) * φ i y) ^ 2 ≤ δ ^ 2 := by
      calc (∑ i ∈ G, (ν i * φ i x) * φ i y) ^ 2
          ≤ (∑ i ∈ G, ν i * (φ i x) ^ 2) * (∑ i ∈ G, ν i * (φ i y) ^ 2) := hcs
        _ ≤ (δ ^ 2 / M) * M :=
            mul_le_mul hGx_lt hGy_le
              (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν i) (sq_nonneg _))
              (div_nonneg (sq_nonneg _) hM_pos.le)
        _ = δ ^ 2 := div_mul_cancel₀ (δ ^ 2) hM_pos.ne'
    exact abs_le.2 (abs_le_of_sq_le_sq' hprod_le hδ.le)
  exact hle.trans_lt (half_lt_self hε)

/-- **Pointwise Mercer series expansion**: under spectral completeness `hspan`, for all `x, y : X`
the series `i ↦ ν i * φ i x * φ i y` converges unconditionally to `K (x, y)`. -/
theorem hasSum_mercer_pointwise [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x)
    (hspan : ∀ u : Lp ℝ 2 μ, (∀ i, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0)
    (x y : X) :
    HasSum (fun i : ι ↦ ν i * φ i x * φ i y) (K (x, y)) := by
  classical
  have hs_C : Summable (fun i : ι ↦ (ν i * φ i x) • φ i) :=
    summable_section_mercer hK_psd horth heig x
  set S_x : C(X, ℝ) := ∑' i : ι, (ν i * φ i x) • φ i
  have hSx_hasSum : HasSum (fun i : ι ↦ (ν i * φ i x) • φ i) S_x := hs_C.hasSum
  let e (i : ι) : Lp ℝ 2 μ := (φ i).toLp 2 μ ℝ
  have horth_e : Orthonormal ℝ e := horth
  have hSx_toLp : HasSum (fun i : ι ↦ (ν i * φ i x) • e i) (S_x.toLp 2 μ ℝ) := by
    simpa only [Function.comp_def, map_smul, e] using
      hSx_hasSum.map (ContinuousMap.toLp (p := 2) (μ := μ) ℝ)
        (ContinuousMap.toLp (p := 2) (μ := μ) ℝ).continuous
  have hSx_inner (v : Lp ℝ 2 μ) :
      HasSum (fun i : ι ↦ (ν i * φ i x) * ⟪e i, v⟫_ℝ) ⟪S_x.toLp 2 μ ℝ, v⟫_ℝ := by
    convert (innerSL ℝ v).hasSum hSx_toLp using 2 with i
    · rw [innerSL_apply_apply, inner_smul_right, real_inner_comm]
    · rw [innerSL_apply_apply, real_inner_comm]
  let k_x : C(X, ℝ) := ⟨fun z ↦ K (x, z), K.continuous.comp (Continuous.prodMk_right x)⟩
  set d : Lp ℝ 2 μ := k_x.toLp 2 μ ℝ - S_x.toLp 2 μ ℝ
  have hd_orth (j : ι) : ⟪e j, d⟫_ℝ = 0 := by
    have hkx_ej : ⟪k_x.toLp 2 μ ℝ, e j⟫_ℝ = ν j * φ j x := by
      rw [inner_toLp_continuousMap_left, ← heig j x]
      refine integral_congr_ae ?_
      filter_upwards [(φ j).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with z hz
      rw [hz]
      rfl
    have hSx_ej : ⟪S_x.toLp 2 μ ℝ, e j⟫_ℝ = ν j * φ j x := by
      have hterm : (fun i : ι ↦ (ν i * φ i x) * ⟪e i, e j⟫_ℝ) =
          fun i ↦ if i = j then ν j * φ j x else 0 := by
        ext i
        by_cases hij : i = j
        · subst hij; rw [real_inner_self_eq_norm_sq, horth_e.1, one_pow, mul_one]; simp
        · rw [horth_e.inner_eq_zero hij, mul_zero]; simp [hij]
      have h2 := hSx_inner (e j)
      rw [hterm] at h2
      exact h2.unique (hasSum_ite_eq j (ν j * φ j x))
    rw [real_inner_comm, inner_sub_left, hkx_ej, hSx_ej, sub_self]
  have hSx_d : ⟪S_x.toLp 2 μ ℝ, d⟫_ℝ = 0 := by
    have h1 := hSx_inner d
    simp only [hd_orth, mul_zero] at h1
    exact h1.unique hasSum_zero
  have hkx_d : ⟪k_x.toLp 2 μ ℝ, d⟫_ℝ = 0 := by
    have hTK_d : hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) d = 0 := hspan d hd_orth
    let g : C(X, ℝ) := ⟨fun z ↦ ∫ w, K (z, w) * d w ∂μ, continuous_integral_kernel_mul K d⟩
    have hg0 : g.toLp 2 μ ℝ = 0 := (toLp_integral_kernel_mul K d).trans hTK_d
    rw [inner_toLp_continuousMap_left]
    exact eq_zero_of_toLp_eq_zero hg0 x
  have hd_zero : d = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    calc ⟪d, d⟫_ℝ = ⟪k_x.toLp 2 μ ℝ, d⟫_ℝ - ⟪S_x.toLp 2 μ ℝ, d⟫_ℝ := inner_sub_left _ _ _
      _ = 0 := by rw [hkx_d, hSx_d, sub_zero]
  have hsub_toLp : (k_x - S_x).toLp 2 μ ℝ = 0 := by
    rwa [map_sub]
  have hxy_eq : S_x y = K (x, y) := by
    have h0 := eq_zero_of_toLp_eq_zero hsub_toLp y
    rw [sub_apply] at h0
    exact (sub_eq_zero.1 h0).symm
  have hev := hSx_hasSum.map (ContinuousMap.evalCLM ℝ y) (ContinuousMap.evalCLM ℝ y).continuous
  rw [ContinuousMap.evalCLM_apply, hxy_eq] at hev
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, smul_apply,
    smul_eq_mul, mul_assoc] using hev

/-- Pointwise `tsum` Mercer expansion `∑' i, ν i * φ i x * φ i y = K (x, y)`. -/
theorem tsum_mercer_pointwise [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x)
    (hspan : ∀ u : Lp ℝ 2 μ, (∀ i, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0)
    (x y : X) :
    ∑' i : ι, ν i * φ i x * φ i y = K (x, y) :=
  (hasSum_mercer_pointwise hK_psd horth heig hspan x y).tsum_eq

/-- Diagonal `HasSum` Mercer identity `HasSum (fun i ↦ ν i * (φ i x) ^ 2) (K (x, x))`. -/
theorem hasSum_mercer_diag [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x)
    (hspan : ∀ u : Lp ℝ 2 μ, (∀ i, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0)
    (x : X) :
    HasSum (fun i : ι ↦ ν i * (φ i x) ^ 2) (K (x, x)) := by
  refine (hasSum_mercer_pointwise hK_psd horth heig hspan x x).congr_fun fun i ↦ ?_
  ring

/-- Diagonal `tsum` Mercer identity `∑' i, ν i * (φ i x) ^ 2 = K (x, x)`. -/
theorem tsum_mercer_diag [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x)
    (hspan : ∀ u : Lp ℝ 2 μ, (∀ i, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0)
    (x : X) :
    ∑' i : ι, ν i * (φ i x) ^ 2 = K (x, x) :=
  (hasSum_mercer_diag hK_psd horth heig hspan x).tsum_eq

/-- **Dini uniform diagonal convergence**: along `atTop : Filter (Finset ι)`, the continuous
diagonal partial sums `x ↦ ∑ i ∈ F, ν i * (φ i x) ^ 2` converge uniformly on `X` to
`x ↦ K (x, x)`. -/
theorem tendstoUniformly_mercer_diag [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x)
    (hspan : ∀ u : Lp ℝ 2 μ, (∀ i, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0) :
    TendstoUniformly (fun (F : Finset ι) (x : X) ↦ ∑ i ∈ F, ν i * (φ i x) ^ 2)
      (fun x : X ↦ K (x, x)) atTop := by
  classical
  have hν : ∀ i, 0 ≤ ν i := mercer_eigenvalue_nonneg hK_psd horth heig
  exact Monotone.tendstoUniformly_of_forall_tendsto
    (fun _ ↦ by fun_prop)
    (fun F G hFG x ↦
      Finset.sum_le_sum_of_subset_of_nonneg hFG fun i _ _ ↦ mul_nonneg (hν i) (sq_nonneg _))
    (K.continuous.comp (continuous_id.prodMk continuous_id))
    (hasSum_mercer_diag hK_psd horth heig hspan)

/-- **Uniform Banach-space Mercer expansion in `C(X × X, ℝ)`**: under spectral completeness
`hspan`, `∑ i, ν i • mercerRankOneKernel (φ i) (φ i)` converges unconditionally in `C(X × X, ℝ)` to
`K`. -/
theorem hasSum_continuousMap_mercer [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x)
    (hspan : ∀ u : Lp ℝ 2 μ, (∀ i, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0) :
    HasSum (fun i : ι ↦ ν i • mercerRankOneKernel (φ i) (φ i)) K := by
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hdiag_unif :=
    (Metric.tendstoUniformly_iff.1 (tendstoUniformly_mercer_diag hK_psd horth heig hspan)) δ hδ
  filter_upwards [hdiag_unif] with F hF
  rw [dist_eq_norm, norm_sub_rev]
  refine (ContinuousMap.norm_le _ hδ.le).2 (fun p ↦ ?_) |>.trans_lt (half_lt_self hε)
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, smul_eq_mul, mercerRankOneKernel_apply, Real.norm_eq_abs]
  have hrem_x_nn : 0 ≤ K (p.1, p.1) - ∑ i ∈ F, ν i * (φ i p.1) ^ 2 :=
    sub_nonneg.2 (sum_eigenvalue_mul_sq_le_diag hK_psd horth heig F p.1)
  have hrem_y_nn : 0 ≤ K (p.2, p.2) - ∑ i ∈ F, ν i * (φ i p.2) ^ 2 :=
    sub_nonneg.2 (sum_eigenvalue_mul_sq_le_diag hK_psd horth heig F p.2)
  have hrem_x_le : K (p.1, p.1) - ∑ i ∈ F, ν i * (φ i p.1) ^ 2 ≤ δ := by
    have hx := (hF p.1).le
    rwa [Real.dist_eq, abs_of_nonneg hrem_x_nn] at hx
  have hrem_y_le : K (p.2, p.2) - ∑ i ∈ F, ν i * (φ i p.2) ^ 2 ≤ δ := by
    have hy := (hF p.2).le
    rwa [Real.dist_eq, abs_of_nonneg hrem_y_nn] at hy
  have hcs := sq_mercer_remainder_le_mul_diag hK_psd horth heig F p.1 p.2
  have hsum_assoc : ∑ i ∈ F, ν i * (φ i p.1 * φ i p.2) = ∑ i ∈ F, ν i * φ i p.1 * φ i p.2 :=
    Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  rw [hsum_assoc]
  have hsq_le : (K p - ∑ i ∈ F, ν i * φ i p.1 * φ i p.2) ^ 2 ≤ δ ^ 2 :=
    hcs.trans (by nlinarith)
  exact abs_le.2 (abs_le_of_sq_le_sq' hsq_le hδ.le)

/-- **Uniform Mercer convergence on `X × X`**: along `atTop : Filter (Finset ι)`, the partial sums
`(x, y) ↦ ∑ i ∈ F, ν i * φ i x * φ i y` converge uniformly on `X × X` to `K`. -/
theorem tendstoUniformly_mercer [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x)
    (hspan : ∀ u : Lp ℝ 2 μ, (∀ i, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0) :
    TendstoUniformly
      (fun (F : Finset ι) (p : X × X) ↦ ∑ i ∈ F, ν i * φ i p.1 * φ i p.2) K atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hC := Metric.tendsto_nhds.1 (hasSum_continuousMap_mercer hK_psd horth heig hspan) ε hε
  filter_upwards [hC] with F hF p
  rw [dist_eq_norm, norm_sub_rev] at hF
  have hp := (ContinuousMap.norm_coe_le_norm
    (K - ∑ i ∈ F, ν i • mercerRankOneKernel (φ i) (φ i)) p).trans_lt hF
  simpa only [Real.dist_eq, Real.norm_eq_abs, sub_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_apply, smul_eq_mul, mercerRankOneKernel_apply,
    mul_assoc] using hp

/-- **Custom-eigenfamily Mercer trace identity**: under spectral completeness `hspan`, `ν` sums
unconditionally to `∫ x, K (x, x) ∂μ`. -/
theorem hasSum_mercer_trace [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x)
    (hspan : ∀ u : Lp ℝ 2 μ, (∀ i, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0) :
    HasSum ν (∫ x, K (x, x) ∂μ) := by
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := μ.real Set.univ + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  have hdiag_unif := (Metric.tendstoUniformly_iff.1
    (tendstoUniformly_mercer_diag hK_psd horth heig hspan)) (ε / M) (div_pos hε hM_pos)
  have hφ_sq_int (i : ι) : ∫ x, (φ i x) ^ 2 ∂μ = 1 := by
    have hnorm : ‖(φ i).toLp 2 μ ℝ‖ ^ 2 = 1 := by rw [horth.1 i, one_pow]
    rw [← real_inner_self_eq_norm_sq, inner_toLp_continuousMap_left] at hnorm
    rw [← hnorm]
    refine integral_congr_ae ?_
    filter_upwards [(φ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hx
    rw [hx, sq]
  have hterm_int (i : ι) : Integrable (fun x : X ↦ ν i * (φ i x) ^ 2) μ :=
    continuousMap_integrable ⟨_, continuous_const.mul ((φ i).continuous.pow 2)⟩
  have hdiag_int : Integrable (fun x : X ↦ K (x, x)) μ :=
    continuousMap_integrable ⟨_, K.continuous.comp (continuous_id.prodMk continuous_id)⟩
  filter_upwards [hdiag_unif] with F hF
  have hsum_int : ∑ i ∈ F, ν i = ∫ x, (∑ i ∈ F, ν i * (φ i x) ^ 2) ∂μ := by
    rw [integral_finsetSum F fun i _ ↦ hterm_int i]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hφ_sq_int i, mul_one]
  rw [dist_comm, Real.dist_eq, hsum_int,
    ← integral_sub hdiag_int (integrable_finsetSum F fun i _ ↦ hterm_int i)]
  calc |∫ x, (K (x, x) - ∑ i ∈ F, ν i * (φ i x) ^ 2) ∂μ|
      = ‖∫ x, (K (x, x) - ∑ i ∈ F, ν i * (φ i x) ^ 2) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖K (x, x) - ∑ i ∈ F, ν i * (φ i x) ^ 2‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, (ε / M) ∂μ :=
        integral_mono (hdiag_int.sub (integrable_finsetSum F fun i _ ↦ hterm_int i)).norm
          (integrable_const (ε / M)) fun x ↦ by
            rw [Real.norm_eq_abs, ← Real.dist_eq]
            exact (hF x).le
    _ = (ε / M) * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
    _ < (ε / M) * M := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hM_pos)
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- `tsum` form of `hasSum_mercer_trace`: `∑' i, ν i = ∫ x, K (x, x) ∂μ`. -/
theorem tsum_mercer_trace [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x)
    (hspan : ∀ u : Lp ℝ 2 μ, (∀ i, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0) :
    ∑' i : ι, ν i = ∫ x, K (x, x) ∂μ :=
  (hasSum_mercer_trace hK_psd horth heig hspan).tsum_eq

/-- Sequential (`ℕ`-indexed) uniform convergence of Mercer diagonal partial sums
`∑ i ∈ Finset.range N, ν i * (φ i x) ^ 2` to `x ↦ K (x, x)` on `X`. -/
theorem tendstoUniformly_nat_mercer_diag [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ν : ℕ → ℝ} {φ : ℕ → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x)
    (hspan : ∀ u : Lp ℝ 2 μ, (∀ i, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0) :
    TendstoUniformly (fun (N : ℕ) (x : X) ↦ ∑ i ∈ Finset.range N, ν i * (φ i x) ^ 2)
      (fun x : X ↦ K (x, x)) atTop :=
  fun u hu ↦ tendsto_finset_range.eventually
    (tendstoUniformly_mercer_diag hK_psd horth heig hspan u hu)

/-- Sequential (`ℕ`-indexed) uniform convergence of Mercer partial sums
`∑ i ∈ Finset.range N, ν i * φ i p.1 * φ i p.2` to `K` on `X × X`. -/
theorem tendstoUniformly_nat_mercer [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ν : ℕ → ℝ} {φ : ℕ → C(X, ℝ)}
    (horth : Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ))
    (heig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x)
    (hspan : ∀ u : Lp ℝ 2 μ, (∀ i, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0) :
    TendstoUniformly
      (fun (N : ℕ) (p : X × X) ↦ ∑ i ∈ Finset.range N, ν i * φ i p.1 * φ i p.2) K atTop :=
  fun u hu ↦ tendsto_finset_range.eventually
    (tendstoUniformly_mercer hK_psd horth heig hspan u hu)

end CustomMercerExpansion

/-! ### Canonical countable Mercer eigenfunction expansion -/

section CanonicalMercerExpansion

universe u

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- **Mercer's uniform eigenfunction expansion theorem**: for any continuous positive-semidefinite
kernel `K : C(X × X, ℝ)` on a compact metric space `X` equipped with a finite open-positive Borel
measure `μ`, there exist a countable index type `ι`, strictly positive eigenvalues `ν : ι → ℝ`, and
continuous eigenfunctions `φ : ι → C(X, ℝ)` whose `L²(μ)` classes are orthonormal and span
`(ker T_K)ᗮ`, satisfying `HasSum ν (∫ x, K (x, x) ∂μ)`, unconditional convergence of
`∑ i, ν i • mercerRankOneKernel (φ i) (φ i)` to `K` in `C(X × X, ℝ)`, uniform convergence of finite
partial sums on `X × X`, and pointwise unconditional convergence everywhere on `X × X`. -/
theorem exists_countable_mercer_expansion {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    ∃ (ι : Type u) (_ : Countable ι) (ν : ι → ℝ) (φ : ι → C(X, ℝ)),
      (∀ i, 0 < ν i) ∧
      Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ) ∧
      (∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x) ∧
      (∀ u : Lp ℝ 2 μ, (∀ i, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
        hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0) ∧
      HasSum ν (∫ x, K (x, x) ∂μ) ∧
      HasSum (fun i ↦ ν i • mercerRankOneKernel (φ i) (φ i)) K ∧
      TendstoUniformly (fun (F : Finset ι) (p : X × X) ↦ ∑ i ∈ F, ν i * φ i p.1 * φ i p.2) K
        atTop ∧
      (∀ x y : X, HasSum (fun i ↦ ν i * φ i x * φ i y) (K (x, y))) := by
  set K_Lp : Lp ℝ 2 (μ.prod μ) := K.toLp 2 (μ.prod μ) ℝ
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM K_Lp
  have hTK_pos : T_K.IsPositive := isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hK_psd
  have hTK_comp : IsCompactOperator T_K := isCompactOperator_hilbertSchmidtIntegralCLM K_Lp
  obtain ⟨s, e, nu, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hTK_comp hTK_pos.isSymmetric
  have hTe (j : s) : T_K (e j) = nu j • e j := by rw [he_coe]; exact (hev j).apply_eq_smul
  have hnu_nn (j : s) : 0 ≤ nu j := by
    have hpos := hTK_pos.inner_nonneg_right (e j)
    rwa [hTe, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one]
      at hpos
  let ι : Type u := {j : s // 0 < nu j}
  let ν : ι → ℝ := fun i ↦ nu i.val
  let φ : ι → C(X, ℝ) := fun i ↦
    ⟨fun x ↦ (nu i.val)⁻¹ * ∫ y, K (x, y) * (e i.val) y ∂μ,
      continuous_const.mul (continuous_integral_kernel_mul K (e i.val))⟩
  have hφ_toLp (i : ι) : (φ i).toLp 2 μ ℝ = e i.val := by
    have h1 : (φ i).toLp 2 μ ℝ = (nu i.val)⁻¹ • T_K (e i.val) := by
      rw [← toLp_integral_kernel_mul K (e i.val), ← map_smul]
      rfl
    rw [h1, hTe i.val, smul_smul, inv_mul_cancel₀ i.property.ne', one_smul]
  have horth : Orthonormal ℝ (fun i : ι ↦ (φ i).toLp 2 μ ℝ) := by
    simp_rw [hφ_toLp]
    exact e.orthonormal.comp Subtype.val Subtype.val_injective
  have heig (i : ι) (x : X) : ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x := by
    have hint_eq : ∫ y, K (x, y) * φ i y ∂μ = ∫ y, K (x, y) * (e i.val) y ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(φ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
      rw [← hy, hφ_toLp i]
    rw [hint_eq]
    dsimp only [ν, φ, ContinuousMap.coe_mk]
    rw [← mul_assoc, mul_inv_cancel₀ i.property.ne', one_mul]
  have hspan (u : Lp ℝ 2 μ) (hu : ∀ i : ι, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) : T_K u = 0 := by
    have hspec := ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul T_K e nu hTe u
    have hzero_term (j : s) : nu j • e.repr u j • e j = 0 := by
      rcases eq_or_lt_of_le (hnu_nn j) with hj0 | hj_pos
      · rw [← hj0, zero_smul]
      · have hrepr : e.repr u j = 0 := by
          rw [e.repr_apply_apply, ← hφ_toLp ⟨j, hj_pos⟩]
          exact hu ⟨j, hj_pos⟩
        rw [hrepr, zero_smul, smul_zero]
    simp_rw [hzero_term] at hspec
    exact hspec.unique hasSum_zero
  have hν_sum : Summable ν := summable_mercer_eigenvalue hK_psd horth heig
  have hcount : Countable ι := by
    have hsupp : Function.support ν = Set.univ :=
      Set.eq_univ_of_forall fun i ↦ i.property.ne'
    exact Set.countable_univ_iff.1 (hsupp ▸ hν_sum.countable_support)
  exact ⟨ι, hcount, ν, φ, fun i ↦ i.property, horth, heig, hspan,
    hasSum_mercer_trace hK_psd horth heig hspan,
    hasSum_continuousMap_mercer hK_psd horth heig hspan,
    tendstoUniformly_mercer hK_psd horth heig hspan,
    hasSum_mercer_pointwise hK_psd horth heig hspan⟩

end CanonicalMercerExpansion

/-! ### Compact-interval `Set.Icc a b` (`a < b`) specializations -/

section IccMercerExpansion

private theorem mercer_heig_of_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK : ∀ x y : Set.Icc a b, K (x, y) = K' x y)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(Set.Icc a b, ℝ)} {φ' : ι → ℝ → ℝ}
    (hφ : ∀ (i : ι) (x : Set.Icc a b), φ i x = φ' i x)
    (heig : ∀ (i : ι) (x : Set.Icc a b), ∫ y in a..b, K' x y * φ' i y = ν i * φ' i x)
    (i : ι) (x : Set.Icc a b) :
    ∫ y : Set.Icc a b, K (x, y) * φ i y
        ∂(Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) =
      ν i * φ i x := by
  rw [integral_comap_subtype_Icc_eq_intervalIntegral hab (g' := fun y ↦ K' x y * φ' i y)
      (fun y ↦ by rw [hK, hφ]),
    heig i x, ← hφ i x]

/-- **Custom-eigenfamily uniform Mercer expansion on `Set.Icc a b`** (`a < b`) in `C(I × I, ℝ)`
under interval-integral eigenfunction hypotheses `∫ y in a..b, K' x y * φ' i y = ν i * φ' i x`. -/
theorem hasSum_continuousMap_mercer_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun j k ↦ K (x j, x k)).PosSemidef)
    (hK : ∀ x y : Set.Icc a b, K (x, y) = K' x y)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(Set.Icc a b, ℝ)} {φ' : ι → ℝ → ℝ}
    (hφ : ∀ (i : ι) (x : Set.Icc a b), φ i x = φ' i x)
    (horth : Orthonormal ℝ (fun i ↦
      (φ i).toLp 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) ℝ))
    (heig : ∀ (i : ι) (x : Set.Icc a b), ∫ y in a..b, K' x y * φ' i y = ν i * φ' i x)
    (hspan : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume),
      (∀ i, ⟪(φ i).toLp 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM
        (K.toLp 2 ((Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume)) ℝ) u = 0) :
    HasSum (fun i : ι ↦ ν i • mercerRankOneKernel (φ i) (φ i)) K := by
  have := isOpenPosMeasure_comap_subtype_Icc hab
  exact hasSum_continuousMap_mercer hK_psd horth
    (mercer_heig_of_intervalIntegral hab.le hK hφ heig) hspan

/-- Uniform convergence on `Set.Icc a b × Set.Icc a b` (`a < b`) of finite Mercer partial sums for a
custom interval-integral eigenfamily. -/
theorem tendstoUniformly_mercer_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun j k ↦ K (x j, x k)).PosSemidef)
    (hK : ∀ x y : Set.Icc a b, K (x, y) = K' x y)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(Set.Icc a b, ℝ)} {φ' : ι → ℝ → ℝ}
    (hφ : ∀ (i : ι) (x : Set.Icc a b), φ i x = φ' i x)
    (horth : Orthonormal ℝ (fun i ↦
      (φ i).toLp 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) ℝ))
    (heig : ∀ (i : ι) (x : Set.Icc a b), ∫ y in a..b, K' x y * φ' i y = ν i * φ' i x)
    (hspan : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume),
      (∀ i, ⟪(φ i).toLp 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM
        (K.toLp 2 ((Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume)) ℝ) u = 0) :
    TendstoUniformly
      (fun (F : Finset ι) (p : Set.Icc a b × Set.Icc a b) ↦
        ∑ i ∈ F, ν i * φ' i p.1 * φ' i p.2) K atTop := by
  have := isOpenPosMeasure_comap_subtype_Icc hab
  have hunif := tendstoUniformly_mercer hK_psd horth
    (mercer_heig_of_intervalIntegral hab.le hK hφ heig) hspan
  have hfun : (fun (F : Finset ι) (p : Set.Icc a b × Set.Icc a b) ↦
      ∑ i ∈ F, ν i * φ' i p.1 * φ' i p.2) =
      fun F p ↦ ∑ i ∈ F, ν i * φ i p.1 * φ i p.2 := by
    ext F p
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hφ i p.1, hφ i p.2]
  rwa [hfun]

/-- Pointwise Mercer expansion `HasSum (fun i ↦ ν i * φ' i x * φ' i y) (K' x y)` on `Set.Icc a b`
(`a < b`). -/
theorem hasSum_mercer_pointwise_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun j k ↦ K (x j, x k)).PosSemidef)
    (hK : ∀ x y : Set.Icc a b, K (x, y) = K' x y)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(Set.Icc a b, ℝ)} {φ' : ι → ℝ → ℝ}
    (hφ : ∀ (i : ι) (x : Set.Icc a b), φ i x = φ' i x)
    (horth : Orthonormal ℝ (fun i ↦
      (φ i).toLp 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) ℝ))
    (heig : ∀ (i : ι) (x : Set.Icc a b), ∫ y in a..b, K' x y * φ' i y = ν i * φ' i x)
    (hspan : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume),
      (∀ i, ⟪(φ i).toLp 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM
        (K.toLp 2 ((Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume)) ℝ) u = 0)
    (x y : Set.Icc a b) :
    HasSum (fun i : ι ↦ ν i * φ' i x * φ' i y) (K' x y) := by
  have := isOpenPosMeasure_comap_subtype_Icc hab
  rw [← hK x y]
  refine (hasSum_mercer_pointwise hK_psd horth
    (mercer_heig_of_intervalIntegral hab.le hK hφ heig) hspan x y).congr_fun fun i ↦ ?_
  rw [hφ i x, hφ i y]

/-- Interval-integral Mercer trace identity `HasSum ν (∫ x in a..b, K' x x)` on `Set.Icc a b`
(`a < b`). -/
theorem hasSum_mercer_trace_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun j k ↦ K (x j, x k)).PosSemidef)
    (hK : ∀ x y : Set.Icc a b, K (x, y) = K' x y)
    {ι : Type*} {ν : ι → ℝ} {φ : ι → C(Set.Icc a b, ℝ)} {φ' : ι → ℝ → ℝ}
    (hφ : ∀ (i : ι) (x : Set.Icc a b), φ i x = φ' i x)
    (horth : Orthonormal ℝ (fun i ↦
      (φ i).toLp 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) ℝ))
    (heig : ∀ (i : ι) (x : Set.Icc a b), ∫ y in a..b, K' x y * φ' i y = ν i * φ' i x)
    (hspan : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume),
      (∀ i, ⟪(φ i).toLp 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM
        (K.toLp 2 ((Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume)) ℝ) u = 0) :
    HasSum ν (∫ x in a..b, K' x x) := by
  have := isOpenPosMeasure_comap_subtype_Icc hab
  rw [← integral_comap_subtype_Icc_eq_intervalIntegral hab.le (g := fun x : Set.Icc a b ↦ K (x, x))
    (g' := fun x ↦ K' x x) (fun x ↦ hK x x)]
  exact hasSum_mercer_trace hK_psd horth
    (mercer_heig_of_intervalIntegral hab.le hK hφ heig) hspan

/-- Sequential (`ℕ`-indexed) uniform Mercer expansion on `Set.Icc a b × Set.Icc a b` (`a < b`). -/
theorem tendstoUniformly_nat_mercer_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun j k ↦ K (x j, x k)).PosSemidef)
    (hK : ∀ x y : Set.Icc a b, K (x, y) = K' x y)
    {ν : ℕ → ℝ} {φ : ℕ → C(Set.Icc a b, ℝ)} {φ' : ℕ → ℝ → ℝ}
    (hφ : ∀ (i : ℕ) (x : Set.Icc a b), φ i x = φ' i x)
    (horth : Orthonormal ℝ (fun i ↦
      (φ i).toLp 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) ℝ))
    (heig : ∀ (i : ℕ) (x : Set.Icc a b), ∫ y in a..b, K' x y * φ' i y = ν i * φ' i x)
    (hspan : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume),
      (∀ i, ⟪(φ i).toLp 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM
        (K.toLp 2 ((Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume)) ℝ) u = 0) :
    TendstoUniformly
      (fun (N : ℕ) (p : Set.Icc a b × Set.Icc a b) ↦
        ∑ i ∈ Finset.range N, ν i * φ' i p.1 * φ' i p.2) K atTop :=
  fun u hu ↦ tendsto_finset_range.eventually
    (tendstoUniformly_mercer_Icc hab hK_psd hK hφ horth heig hspan u hu)

/-- Sequential (`ℕ`-indexed) uniform diagonal Mercer convergence on `Set.Icc a b` (`a < b`). -/
theorem tendstoUniformly_nat_mercer_diag_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun j k ↦ K (x j, x k)).PosSemidef)
    (hK : ∀ x y : Set.Icc a b, K (x, y) = K' x y)
    {ν : ℕ → ℝ} {φ : ℕ → C(Set.Icc a b, ℝ)} {φ' : ℕ → ℝ → ℝ}
    (hφ : ∀ (i : ℕ) (x : Set.Icc a b), φ i x = φ' i x)
    (horth : Orthonormal ℝ (fun i ↦
      (φ i).toLp 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) ℝ))
    (heig : ∀ (i : ℕ) (x : Set.Icc a b), ∫ y in a..b, K' x y * φ' i y = ν i * φ' i x)
    (hspan : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume),
      (∀ i, ⟪(φ i).toLp 2 (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM
        (K.toLp 2 ((Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume)) ℝ) u = 0) :
    TendstoUniformly
      (fun (N : ℕ) (x : Set.Icc a b) ↦ ∑ i ∈ Finset.range N, ν i * (φ' i x) ^ 2)
      (fun x : Set.Icc a b ↦ K' x x) atTop := by
  have := isOpenPosMeasure_comap_subtype_Icc hab
  have hunif := tendstoUniformly_nat_mercer_diag hK_psd horth
    (mercer_heig_of_intervalIntegral hab.le hK hφ heig) hspan
  have hfun : (fun (N : ℕ) (x : Set.Icc a b) ↦ ∑ i ∈ Finset.range N, ν i * (φ' i x) ^ 2) =
      fun N x ↦ ∑ i ∈ Finset.range N, ν i * (φ i x) ^ 2 := by
    ext N x
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hφ i x]
  have hlim : (fun x : Set.Icc a b ↦ K' x x) = fun x ↦ K (x, x) := by
    ext x; exact (hK x x).symm
  rwa [hfun, hlim]

/-- **Canonical countable uniform Mercer expansion on `Set.Icc a b`** (`a < b`). -/
theorem exists_countable_mercer_expansion_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun j k ↦ K (x j, x k)).PosSemidef)
    (hK : ∀ x y : Set.Icc a b, K (x, y) = K' x y) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    ∃ (ι : Type) (_ : Countable ι) (ν : ι → ℝ) (φ : ι → C(Set.Icc a b, ℝ)),
      (∀ i, 0 < ν i) ∧
      Orthonormal ℝ (fun i ↦ (φ i).toLp 2 μ ℝ) ∧
      (∀ i x, ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x) ∧
      (∀ u : Lp ℝ 2 μ, (∀ i, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
        hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0) ∧
      HasSum ν (∫ x in a..b, K' x x) ∧
      HasSum (fun i ↦ ν i • mercerRankOneKernel (φ i) (φ i)) K ∧
      TendstoUniformly (fun (F : Finset ι) (p : Set.Icc a b × Set.Icc a b) ↦
        ∑ i ∈ F, ν i * φ i p.1 * φ i p.2) K atTop ∧
      (∀ x y : Set.Icc a b, HasSum (fun i ↦ ν i * φ i x * φ i y) (K' x y)) := by
  intro μ
  have := isOpenPosMeasure_comap_subtype_Icc hab
  obtain ⟨ι, hcount, ν, φ, hν_pos, horth, heig, hspan, htr, hC, hunif, hpt⟩ :=
    exists_countable_mercer_expansion (μ := μ) hK_psd
  rw [integral_comap_subtype_Icc_eq_intervalIntegral hab.le (g := fun x : Set.Icc a b ↦ K (x, x))
    (g' := fun x ↦ K' x x) (fun x ↦ hK x x)] at htr
  refine ⟨ι, hcount, ν, φ, hν_pos, horth, heig, hspan, htr, hC, hunif, fun x y ↦ ?_⟩
  rw [← hK x y]
  exact hpt x y

end IccMercerExpansion

/-! ### Concrete `[Nontrivial]` positive and sharpness witnesses on `Set.Icc (0 : ℝ) 1` -/

section UnitIntervalExpansionWitnesses

/-- **Positive witness on `Set.Icc (0 : ℝ) 1`**: the constant kernel `K ≡ 1` on the nontrivial
Hilbert space `L²([0, 1])` satisfies all custom-eigenfamily interval-integral Mercer hypotheses with
`ι = Fin 1`, `ν 0 = 1`, and `φ 0 ≡ 1`, yielding `HasSum` in `C([0, 1] × [0, 1], ℝ)`, uniform
convergence, and trace `HasSum ν 1`. -/
theorem mercer_const_one_expansion_witness_Icc_zero_one :
    let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
    let K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
    let ν : Fin 1 → ℝ := fun _ ↦ 1
    let φ : Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ) := fun _ ↦ ContinuousMap.const _ 1
    Nontrivial (Lp ℝ 2 μ) ∧
      Orthonormal ℝ (fun i : Fin 1 ↦ (φ i).toLp 2 μ ℝ) ∧
      HasSum (fun i : Fin 1 ↦ ν i • mercerRankOneKernel (φ i) (φ i)) K ∧
      TendstoUniformly
        (fun (F : Finset (Fin 1)) (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ↦
          ∑ i ∈ F, ν i * φ i p.1 * φ i p.2) K atTop ∧
      HasSum ν 1 := by
  intro μ K ν φ
  have hpsd : ∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1),
      (Matrix.of fun j k ↦ K (x j, x k)).PosSemidef :=
    mercer_const_one_witness_Icc_zero_one.1
  have horth : Orthonormal ℝ (fun i : Fin 1 ↦ (φ i).toLp 2 μ ℝ) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Subsingleton.elim i j]
    simp only [↓reduceIte, inner_toLp_continuousMap_left]
    have hint : (∫ y : Set.Icc (0 : ℝ) 1, φ j y * ((φ j).toLp 2 μ ℝ) y ∂μ) =
        ∫ _ : Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(φ j).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
      rw [hy]
      simp [φ]
    rw [hint, integral_const, smul_eq_mul, mul_one,
      measureReal_comap_subtype_Icc_univ zero_le_one]
    norm_num
  have heig (i : Fin 1) (x : Set.Icc (0 : ℝ) 1) :
      ∫ _ in (0 : ℝ)..1, (1 : ℝ) * 1 = ν i * 1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    simp [ν]
  have hspan (u : Lp ℝ 2 μ) (hu : ∀ i : Fin 1, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) :
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0 := by
    have hu0 : ∫ y : Set.Icc (0 : ℝ) 1, u y ∂μ = 0 := by
      have h0 := hu 0
      rw [inner_toLp_continuousMap_left] at h0
      simpa [φ] using h0
    rw [← toLp_integral_kernel_mul K u]
    have hg : (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ ∫ y, K (x, y) * u y ∂μ,
        continuous_integral_kernel_mul K u⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)) = 0 := by
      ext x
      simp [K, hu0]
    rw [hg, map_zero]
  have hC := hasSum_continuousMap_mercer_Icc zero_lt_one hpsd
    (K' := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) (φ' := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
    horth heig hspan
  have hunif := tendstoUniformly_mercer_Icc zero_lt_one hpsd
    (K' := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) (φ' := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
    horth heig hspan
  have htr := hasSum_mercer_trace_Icc zero_lt_one hpsd
    (K' := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) (φ' := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
    horth heig hspan
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at htr
  exact ⟨instNontrivialLpComapIccZeroOne, horth, hC, hunif, htr⟩

/-- **Sharpness of `hspan` on `Set.Icc (0 : ℝ) 1`**: for the continuous positive-semidefinite
rank-two Legendre kernel `K(x, y) = 1 + (2x - 1)(2y - 1)` on `[0, 1]`, the single-mode
`L²([0, 1])`-orthonormal continuous eigenfunction `φ 0 ≡ 1` with positive eigenvalue `ν 0 = 1`
satisfies all Bessel hypotheses (`hK_psd`, `horth`, `heig`, and
`∑ i, ν i * (φ i x) ^ 2 ≤ K (x, x)`), yet omits the orthogonal positive eigenmode
`x ↦ √3 * (2x - 1)`; consequently `hspan` fails and diagonal equality
`∑' i, ν i * (φ i x) ^ 2 = K (x, x)` breaks at `x = 0` (`1 ≠ 2`). -/
theorem mercer_incomplete_span_sharpness_witness_Icc_zero_one :
    let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
    let K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun p ↦ 1 + (2 * (p.1 : ℝ) - 1) * (2 * (p.2 : ℝ) - 1), by fun_prop⟩
    let ν : Fin 1 → ℝ := fun _ ↦ 1
    let φ : Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ) := fun _ ↦ ContinuousMap.const _ 1
    (∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1), (Matrix.of fun j k ↦ K (x j, x k)).PosSemidef) ∧
      (∀ i : Fin 1, 0 < ν i) ∧
      Orthonormal ℝ (fun i : Fin 1 ↦ (φ i).toLp 2 μ ℝ) ∧
      (∀ (i : Fin 1) (x : Set.Icc (0 : ℝ) 1), ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x) ∧
      (∀ x : Set.Icc (0 : ℝ) 1, ∑ i : Fin 1, ν i * (φ i x) ^ 2 ≤ K (x, x)) ∧
      ¬ (∀ u : Lp ℝ 2 μ, (∀ i : Fin 1, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
        hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0) ∧
      (∑' i : Fin 1, ν i * (φ i ⟨0, le_rfl, zero_le_one⟩) ^ 2) ≠
        K (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩) := by
  intro μ K ν φ
  have := isOpenPosMeasure_comap_subtype_Icc ( zero_lt_one (α := ℝ) )
  have hpsd : ∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1),
      (Matrix.of fun j k ↦ K (x j, x k)).PosSemidef := fun n x ↦ by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext j k; simp [K]; ring) fun c ↦ ?_
    have hsq : star c ⬝ᵥ ((Matrix.of fun j k ↦ K (x j, x k)) *ᵥ c) =
        (∑ j, c j) ^ 2 + (∑ j, c j * (2 * (x j : ℝ) - 1)) ^ 2 := by
      simp only [K, ContinuousMap.coe_mk, dotProduct, Matrix.mulVec, Matrix.of_apply,
        Pi.star_apply, RCLike.star_def, conj_trivial, Finset.mul_sum, sq, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsq]
    positivity
  have horth : Orthonormal ℝ (fun i : Fin 1 ↦ (φ i).toLp 2 μ ℝ) :=
    mercer_const_one_expansion_witness_Icc_zero_one.2.1
  have hlin_deriv (y : ℝ) : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 y := by
    have h := ((hasDerivAt_id y).const_mul 2).sub_const 1
    rwa [mul_one] at h
  have hint_lin_c : IntervalIntegrable (fun y : ℝ ↦ 2 * y - 1) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ ↦ 2 * y - 1).intervalIntegrable 0 1
  have hint_sq_c : IntervalIntegrable (fun y : ℝ ↦ (2 * y - 1) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ ↦ (2 * y - 1) ^ 2).intervalIntegrable 0 1
  have hint_lin : ∫ y in (0 : ℝ)..1, (2 * y - 1) = 0 := by
    have hderiv (y : ℝ) (_ : y ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ ↦ (2 * t - 1) ^ 2 / 4) (2 * y - 1) y := by
      convert ((hlin_deriv y).pow 2).div_const 4 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_lin_c]
    norm_num
  have hint_sq : ∫ y in (0 : ℝ)..1, (2 * y - 1) ^ 2 = 1 / 3 := by
    have hderiv (y : ℝ) (_ : y ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ ↦ (2 * t - 1) ^ 3 / 6) ((2 * y - 1) ^ 2) y := by
      convert ((hlin_deriv y).pow 3).div_const 6 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sq_c]
    norm_num
  have heig (i : Fin 1) (x : Set.Icc (0 : ℝ) 1) :
      ∫ y, K (x, y) * φ i y ∂μ = ν i * φ i x := by
    rw [integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
      (g' := fun y : ℝ ↦ 1 + (2 * (x : ℝ) - 1) * (2 * y - 1))
      (fun y ↦ by simp [K, φ])]
    have hadd : ∫ y in (0 : ℝ)..1, (1 + (2 * (x : ℝ) - 1) * (2 * y - 1)) =
        (∫ _ in (0 : ℝ)..1, (1 : ℝ)) +
          (2 * (x : ℝ) - 1) * ∫ y in (0 : ℝ)..1, (2 * y - 1) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
          (hint_lin_c.const_mul (2 * (x : ℝ) - 1)),
        intervalIntegral.integral_const_mul]
    rw [hadd, hint_lin, intervalIntegral.integral_const, smul_eq_mul]
    simp [ν, φ]
  have hbessel (x : Set.Icc (0 : ℝ) 1) :
      ∑ i : Fin 1, ν i * (φ i x) ^ 2 ≤ K (x, x) :=
    sum_eigenvalue_mul_sq_le_diag hpsd horth heig Finset.univ x
  have hnot_span : ¬ (∀ u : Lp ℝ 2 μ, (∀ i : Fin 1, ⟪(φ i).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0) := by
    intro hspan
    let ψ : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun y ↦ 2 * (y : ℝ) - 1, by fun_prop⟩
    have hψ_orth (i : Fin 1) : ⟪(φ i).toLp 2 μ ℝ, ψ.toLp 2 μ ℝ⟫_ℝ = 0 := by
      rw [inner_toLp_continuousMap_left]
      have hint_eq : (∫ y : Set.Icc (0 : ℝ) 1, φ i y * (ψ.toLp 2 μ ℝ) y ∂μ) =
          ∫ y : Set.Icc (0 : ℝ) 1, (2 * (y : ℝ) - 1) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ψ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
        rw [hy]; simp [φ, ψ]
      rw [hint_eq, integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
        (g' := fun y : ℝ ↦ 2 * y - 1) (fun _ ↦ rfl), hint_lin]
    have hTK_ψ : hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (ψ.toLp 2 μ ℝ) = 0 :=
      hspan (ψ.toLp 2 μ ℝ) hψ_orth
    let g : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ ∫ y, K (x, y) * (ψ.toLp 2 μ ℝ) y ∂μ,
        continuous_integral_kernel_mul K (ψ.toLp 2 μ ℝ)⟩
    have hg0 : g ⟨0, le_rfl, zero_le_one⟩ = 0 :=
      eq_zero_of_toLp_eq_zero ((toLp_integral_kernel_mul K (ψ.toLp 2 μ ℝ)).trans hTK_ψ)
        ⟨0, le_rfl, zero_le_one⟩
    have hg_val : g ⟨0, le_rfl, zero_le_one⟩ = -1 / 3 := by
      dsimp only [g, ContinuousMap.coe_mk]
      have hint_eq : (∫ y : Set.Icc (0 : ℝ) 1,
          K (⟨0, le_rfl, zero_le_one⟩, y) * (ψ.toLp 2 μ ℝ) y ∂μ) =
          ∫ y : Set.Icc (0 : ℝ) 1, ((2 * (y : ℝ) - 1) - (2 * (y : ℝ) - 1) ^ 2) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ψ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
        rw [hy]; simp only [K, ψ, ContinuousMap.coe_mk]; ring
      rw [hint_eq, integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
        (g' := fun y : ℝ ↦ (2 * y - 1) - (2 * y - 1) ^ 2) (fun _ ↦ rfl),
        intervalIntegral.integral_sub hint_lin_c hint_sq_c, hint_lin, hint_sq]
      norm_num
    linarith
  have hdiag_ne : (∑' i : Fin 1, ν i * (φ i ⟨0, le_rfl, zero_le_one⟩) ^ 2) ≠
      K (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩) := by
    rw [tsum_fintype]
    simp [ν, φ, K]
  exact ⟨hpsd, fun _ ↦ zero_lt_one, horth, heig, hbessel, hnot_span, hdiag_ne⟩

end UnitIntervalExpansionWitnesses

end MeasureTheory
