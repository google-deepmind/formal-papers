module

public import PaperLib.Analysis.PositiveDefinite.MercerSequence
public import PaperLib.Analysis.PositiveDefinite.MercerTrace
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.IntegralEquation.Compact
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Topology.Order.DecreasingRearrangement

/-!
# Mercer Spectral Expansion on Compact Metric Spaces and Compact Intervals

On a compact metric space `X` equipped with a finite open-positive Borel measure `μ` and a
continuous positive-semidefinite kernel `K : C(X × X, ℝ)`, this module establishes Mercer's
pointwise and uniform spectral expansion theorem and its compact-interval specialization:

1. **Continuous eigenfunctions, pointwise Bessel bound, and Mercer series**:
   extracting an orthonormal eigenbasis `(b_i)` of
   `hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)` with eigenvalues `ν_i ≥ 0`, defining
   continuous eigenfunctions `φ_i ∈ C(X, ℝ)` (`φ_i = 0` when `ν_i = 0`), proving the pointwise
   Bessel diagonal inequality `∑ i ∈ f, ν_i * (φ_i x) ^ 2 ≤ K (x, x)`, continuity of
   `y ↦ ∑' i, ν_i * φ_i x * φ_i y`, and pointwise convergence
   `HasSum (fun i ↦ ν_i * φ_i x * φ_i y) (K (x, y))` for all `x, y : X`.
2. **Decreasing rearrangement and joint uniform convergence on `X × X`**:
   re-indexing the positive eigenvalues via `TauCeti.decreasingRearrangement` into a nonnegative,
   antitone, summable sequence `lam : ℕ → ℝ` with `∑' k, lam k = ∫ x, K (x, x) ∂μ` and continuous
   eigenfunctions `e : ℕ → C(X, ℝ)` (`e k = 0` when `lam k = 0`), and combining Dini's theorem
   (`Monotone.tendstoUniformly_of_forall_tendsto`) on the diagonal with Cauchy–Schwarz on the
   positive-semidefinite remainder kernels to prove joint uniform convergence on `X × X`
   (`TendstoUniformly`).
3. **Compact-interval `Set.Icc a b` Mercer theorem with full orthonormal basis**:
   for `a < b` in `ℝ` and `μ = Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume`, showing
   linear independence of monomials on `Set.Icc a b`, extending any finite orthonormal family in
   `C(Set.Icc a b, ℝ)` to a full `ℕ`-indexed orthonormal sequence via polynomial Gram–Schmidt,
   proving `MeasureTheory.exists_mercer_expansion_Icc` and
   `MeasureTheory.exists_mercer_expansion_intervalIntegral`, and exhibiting concrete positive,
   uniqueness, negative, and degenerate-interval witnesses on `[0, 1]`.

## Main declarations

- `MeasureTheory.exists_hilbertBasis_continuous_eigenfunctions`:
  continuous eigenfunctions, pointwise Bessel bound, and Hilbert-basis Mercer series.
- `MeasureTheory.exists_mercer_expansion`:
  `ℕ`-indexed Mercer expansion with antitone summable eigenvalues and joint `TendstoUniformly`
  convergence on `X × X`.
- `MeasureTheory.exists_mercer_expansion_tendsto_continuousMap`:
  norm/compact-open convergence of Mercer partial sums in `C(X × X, ℝ)`.
- `MeasureTheory.inMercerEllipsoid_kernel_section_of_mercer`,
  `MeasureTheory.exists_mercer_expansion_inMercerEllipsoid`:
  bridge from Mercer spectral expansions to `RKHS.IsMercerEigenvalueSeq` and
  `RKHS.InMercerEllipsoid` for kernel sections `K (x₀, ·)`.
- `MeasureTheory.linearIndependent_monomial_Icc`:
  linear independence of `t ↦ t ^ j` on `Set.Icc a b` for `a < b`.
- `MeasureTheory.exists_orthonormal_nat_extend_Icc`:
  polynomial Gram–Schmidt extension of a finite orthonormal family in `C(Set.Icc a b, ℝ)` to `ℕ`.
- `MeasureTheory.exists_mercer_expansion_Icc`,
  `MeasureTheory.exists_mercer_expansion_intervalIntegral`:
  compact-interval Mercer expansion with full `ℕ`-indexed orthonormal eigenfunctions in
  `C(Set.Icc a b, ℝ)`, both `∂μ` and interval-integral (`∫ t in a..b, ...`) identities, and
  joint uniform convergence on `Set.Icc a b × Set.Icc a b`.
- `MeasureTheory.mercer_expansion_const_one_witness_Icc_zero_one`,
  `MeasureTheory.mercer_expansion_const_one_unique_Icc_zero_one`,
  `MeasureTheory.not_exists_mercer_expansion_const_neg_one_Icc_zero_one`,
  `MeasureTheory.not_exists_mercer_expansion_Icc_self`:
  concrete positive, uniqueness, negative, and degenerate-interval witnesses on `[0, 1]`.
-/

public section

noncomputable section

open Filter Finset Function Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix intervalIntegral

namespace MeasureTheory

/-! ### General compact metric space Mercer spectral expansion -/

universe u

section MercerExpansion

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

private theorem continuousMap_integrable_exp {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {ν : Measure α} [IsFiniteMeasure ν] (f : C(α, ℝ)) :
    Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem isSelfAdjoint_hs_toLp_of_symm {K : C(X × X, ℝ)}
    (hK_symm : ∀ x y, K (x, y) = K (y, x)) :
    IsSelfAdjoint (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)) := by
  refine isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq (adjointKernelL2_eq_iff.2 ?_)
  filter_upwards [K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ),
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
      (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))] with p hp hpswap
  change starRingEnd ℝ ((K.toLp 2 (μ.prod μ) ℝ) p.swap) = (K.toLp 2 (μ.prod μ) ℝ) p
  have hpswap' : (K.toLp 2 (μ.prod μ) ℝ) p.swap = K p.swap := hpswap
  rw [hpswap', hp, conj_trivial, Prod.swap, hK_symm]

private theorem continuous_integral_kernel_mul_exp (K : C(X × X, ℝ)) (u : Lp ℝ 2 μ) :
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

private theorem hs_rankOne_continuousMap (φ ψ : C(X, ℝ)) (u : Lp ℝ 2 μ) :
    hilbertSchmidtIntegralCLM
        ((⟨fun p : X × X ↦ φ p.1 * ψ p.2,
          (φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)⟩ :
          C(X × X, ℝ)).toLp 2 (μ.prod μ) ℝ) u =
      ⟪ψ.toLp 2 μ ℝ, u⟫_ℝ • φ.toLp 2 μ ℝ := by
  set P : C(X × X, ℝ) := ⟨fun p : X × X ↦ φ p.1 * ψ p.2,
    (φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)⟩
  have hinner : ⟪ψ.toLp 2 μ ℝ, u⟫_ℝ = ∫ y : X, ψ y * u y ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (P.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)),
    Lp.coeFn_smul (⟪ψ.toLp 2 μ ℝ, u⟫_ℝ) (φ.toLp 2 μ ℝ),
    φ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hx hsmul hφ
  have hint : (∫ y : X, (P.toLp 2 (μ.prod μ) ℝ) (x, y) * u y ∂μ) =
      ∫ y : X, φ x * (ψ y * u y) ∂μ := by
    refine integral_congr_ae ?_; filter_upwards [hx] with y hy
    rw [hy]; dsimp only [P, ContinuousMap.coe_mk]; ring
  rw [hint, integral_const_mul, hsmul, Pi.smul_apply, hφ, smul_eq_mul, hinner, mul_comm]

private theorem posSemidef_diag_nonneg {Y : Type*} {M : Y × Y → ℝ}
    (hM : ∀ (n : ℕ) (x : Fin n → Y), (Matrix.of fun i j ↦ M (x i, x j)).PosSemidef) (x : Y) :
    0 ≤ M (x, x) := by
  simpa [dotProduct, Matrix.mulVec] using (hM 1 ![x]).dotProduct_mulVec_nonneg ![1]

private theorem posSemidef_sq_le_diag_mul_diag {Y : Type*} {M : Y × Y → ℝ}
    (hM : ∀ (n : ℕ) (x : Fin n → Y), (Matrix.of fun i j ↦ M (x i, x j)).PosSemidef) (x y : Y) :
    M (x, y) ^ 2 ≤ M (x, x) * M (y, y) := by
  have hxx : 0 ≤ M (x, x) := posSemidef_diag_nonneg hM x
  have hyy : 0 ≤ M (y, y) := posSemidef_diag_nonneg hM y
  have hsymm : M (y, x) = M (x, y) :=
    (congrFun (congrFun (hM 2 ![x, y]).1 1) 0).symm
  have hquad (c₁ c₂ : ℝ) :
      0 ≤ c₁ ^ 2 * M (x, x) + 2 * c₁ * c₂ * M (x, y) + c₂ ^ 2 * M (y, y) := by
    have h0 := (hM 2 ![x, y]).dotProduct_mulVec_nonneg ![c₁, c₂]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
      conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hsymm] at h0
    linarith
  rcases eq_or_lt_of_le hyy with hy0 | hy_pos
  · have hq := hquad (M (x, y)) (-(M (x, x) + 1))
    rw [← hy0] at hq
    have hneg : 0 ≤ -(M (x, y) ^ 2 * (M (x, x) + 2)) := by linarith
    have hxy0 : M (x, y) = 0 := by nlinarith
    rw [hxy0, ← hy0]; simp
  · have hq := hquad (M (y, y)) (-M (x, y))
    have hprod : 0 ≤ M (y, y) * (M (x, x) * M (y, y) - M (x, y) ^ 2) := by linarith
    nlinarith

private theorem isPositive_remainder_kernel {K : C(X × X, ℝ)}
    (hK_symm : ∀ x y, K (x, y) = K (y, x))
    (hTK_pos : (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).IsPositive)
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ)
    (hTb : ∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (b i) = nu i • b i)
    (φ : ι → C(X, ℝ)) (hφ_toLp : ∀ i, 0 < nu i → (φ i).toLp 2 μ ℝ = b i)
    (hnu_nn : ∀ i, 0 ≤ nu i) (f : Finset ι) :
    let R_f : C(X × X, ℝ) := K - ∑ i ∈ f, nu i •
      ⟨fun p : X × X ↦ φ i p.1 * φ i p.2,
        ((φ i).continuous.comp continuous_fst).mul ((φ i).continuous.comp continuous_snd)⟩
    (∀ x y, R_f (x, y) = R_f (y, x)) ∧
      (hilbertSchmidtIntegralCLM (R_f.toLp 2 (μ.prod μ) ℝ)).IsPositive := by
  classical
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
  let P_i (i : ι) : C(X × X, ℝ) :=
    ⟨fun p ↦ φ i p.1 * φ i p.2,
      ((φ i).continuous.comp continuous_fst).mul ((φ i).continuous.comp continuous_snd)⟩
  let R_f : C(X × X, ℝ) := K - ∑ i ∈ f, nu i • P_i i
  have hRf_symm (x y : X) : R_f (x, y) = R_f (y, x) := by
    simp only [R_f, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, P_i, ContinuousMap.coe_mk, hK_symm x y]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hRf_symm, ?_⟩
  have hTR_apply (u : Lp ℝ 2 μ) :
      hilbertSchmidtIntegralCLM (R_f.toLp 2 (μ.prod μ) ℝ) u =
        T_K u - ∑ i ∈ f, (nu i * ⟪b i, u⟫_ℝ) • b i := by
    simp only [R_f, map_sub, map_sum, map_smul, sub_apply, sum_apply, smul_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hnu_nn i) with hi0 | hipos
    · simp [← hi0]
    · rw [hs_rankOne_continuousMap, hφ_toLp i hipos, smul_smul]
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_hs_toLp_of_symm hRf_symm, fun u ↦ ?_⟩
  rw [real_inner_comm, hTR_apply]
  let u_proj : Lp ℝ 2 μ := ∑ i ∈ f, ⟪b i, u⟫_ℝ • b i
  let u_rem : Lp ℝ 2 μ := u - u_proj
  have hu_rem_orth (i : ι) (hi : i ∈ f) : ⟪b i, u_rem⟫_ℝ = 0 := by
    simp only [u_rem, u_proj, inner_sub_right, inner_sum, inner_smul_right]
    have hterm (j : ι) : ⟪b j, u⟫_ℝ * ⟪b i, b j⟫_ℝ = if j = i then ⟪b i, u⟫_ℝ else 0 := by
      by_cases hji : j = i
      · subst hji; simp [b.orthonormal.1]
      · simp [hji, b.orthonormal.inner_eq_zero (Ne.symm hji)]
    simp_rw [hterm, Finset.sum_ite_eq' f i]; simp [hi]
  have hTK_proj : T_K u_proj = ∑ i ∈ f, (nu i * ⟪b i, u⟫_ℝ) • b i := by
    simp only [u_proj, map_sum, map_smul, hTb, smul_smul, mul_comm]
  have hproj_orth_TK : ⟪u_proj, T_K u_rem⟫_ℝ = 0 := by
    refine (hTK_pos.isSymmetric u_proj u_rem).symm.trans ?_
    change ⟪T_K u_proj, u_rem⟫_ℝ = 0; rw [hTK_proj, sum_inner]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [inner_smul_left, conj_trivial, hu_rem_orth i hi, mul_zero]
  rw [← hTK_proj, ← map_sub]; nth_rw 1 [(sub_add_cancel u u_proj).symm]
  rw [inner_add_left, add_comm ⟪u_rem, _⟫_ℝ, hproj_orth_TK, zero_add]
  exact hTK_pos.inner_nonneg_right u_rem

/-- **Hilbert-basis continuous eigenfunctions and pointwise Mercer expansion**: on a compact
metric space `X` equipped with a finite open-positive Borel measure `μ`, any continuous
positive-semidefinite kernel `K : C(X × X, ℝ)` admits a Hilbert basis `(b_i)` of `Lp ℝ 2 μ`,
summable eigenvalues `nu i ≥ 0` summing to `∫ x, K (x, x) ∂μ`, and continuous eigenfunctions
`φ : ι → C(X, ℝ)` satisfying the pointwise Bessel bound `∑ i ∈ f, nu i * (φ i x) ^ 2 ≤ K (x, x)`
and pointwise convergent Mercer expansion `HasSum (fun i ↦ nu i * φ i x * φ i y) (K (x, y))`. -/
theorem exists_hilbertBasis_continuous_eigenfunctions [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ) (φ : ι → C(X, ℝ)),
      (∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (b i) = nu i • b i) ∧
      (∀ i, 0 ≤ nu i) ∧
      Tendsto nu cofinite (𝓝 0) ∧
      Summable nu ∧
      (∑' i, nu i = ∫ x, K (x, x) ∂μ) ∧
      (∀ i, 0 < nu i → (φ i).toLp 2 μ ℝ = b i) ∧
      (∀ i, nu i = 0 → φ i = 0) ∧
      (∀ i x, ∫ y, K (x, y) * φ i y ∂μ = nu i * φ i x) ∧
      (∀ i j, i ≠ j → ∫ x, φ i x * φ j x ∂μ = 0) ∧
      (∀ i, 0 < nu i → ∫ x, (φ i x) ^ 2 ∂μ = 1) ∧
      (∀ (f : Finset ι) (x : X), ∑ i ∈ f, nu i * (φ i x) ^ 2 ≤ K (x, x)) ∧
      (∀ x y : X, HasSum (fun i ↦ nu i * φ i x * φ i y) (K (x, y))) := by
  classical
  have hK_symm : ∀ x y, K (x, y) = K (y, x) := fun x y ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hK_psd 2 ![x, y]).1 1) 0
  set K_Lp : Lp ℝ 2 (μ.prod μ) := K.toLp 2 (μ.prod μ) ℝ
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM K_Lp
  have hTK_pos : T_K.IsPositive := isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hK_psd
  have hTK_comp : IsCompactOperator T_K := isCompactOperator_hilbertSchmidtIntegralCLM K_Lp
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hTK_comp hTK_pos.isSymmetric
  have hTb (i : s) : T_K (b i) = nu i • b i := by rw [hb_coe]; exact (hev i).apply_eq_smul
  have hnu_nn (i : s) : 0 ≤ nu i := by
    have hpos := hTK_pos.inner_nonneg_right (b i)
    rwa [hTb, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      at hpos
  have hnorm_eq (i : s) : ‖T_K (b i)‖ = nu i := by
    rw [hTb i, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, abs_of_nonneg (hnu_nn i)]
  have hnull : Tendsto nu cofinite (𝓝 0) := by
    simpa only [hnorm_eq] using b.orthonormal.tendsto_norm_apply_cofinite hTK_comp
  have hTK_fin : T_K.nuclearENorm < ⊤ :=
    nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_of_posSemidef hK_psd
  have hTK_mem : T_K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (Lp ℝ 2 μ) (Lp ℝ 2 μ)).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  have hinner_b (i : s) : ⟪b i, T_K (b i)⟫_ℝ = nu i := by
    rw [hTb i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  have hnu_sum : Summable nu := by
    simpa only [hinner_b, Real.norm_of_nonneg (hnu_nn _)] using
      ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hTK_mem b
  have hnu_tsum : ∑' i : s, nu i = ∫ x, K (x, x) ∂μ := by
    have h1 := ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hTK_mem b
    simp_rw [hinner_b] at h1
    exact h1.trans (operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diag hK_psd)
  let φ (i : s) : C(X, ℝ) :=
    if hi : 0 < nu i then
      ⟨fun x ↦ (nu i)⁻¹ * ∫ y, K (x, y) * (b i) y ∂μ,
        continuous_const.mul (continuous_integral_kernel_mul_exp K (b i))⟩
    else 0
  have hφ_toLp (i : s) (hi : 0 < nu i) : (φ i).toLp 2 μ ℝ = b i := by
    have hφ_eq : φ i = ⟨fun x ↦ (nu i)⁻¹ * ∫ y, K (x, y) * (b i) y ∂μ,
        continuous_const.mul (continuous_integral_kernel_mul_exp K (b i))⟩ := by
      dsimp only [φ]; exact dite_eq_left hi
    have h1 : (φ i).toLp 2 μ ℝ = (nu i)⁻¹ • T_K (b i) := by
      refine Lp.ext ?_
      filter_upwards [(φ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
        Lp.coeFn_smul (nu i)⁻¹ (T_K (b i)), coeFn_hilbertSchmidtIntegralCLM K_Lp (b i),
        Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))]
        with x hφx hsmul hTKx hKx
      rw [hφx, hsmul, Pi.smul_apply, hTKx, smul_eq_mul, hφ_eq]
      dsimp only [ContinuousMap.coe_mk]
      congr 1; refine integral_congr_ae ?_; filter_upwards [hKx] with y hy; rw [hy]
    rw [h1, hTb i, smul_smul, inv_mul_cancel₀ hi.ne', one_smul]
  have hφ_zero (i : s) (hi : nu i = 0) : φ i = 0 := by
    dsimp only [φ]; exact dite_eq_right (by simp [hi])
  have hφ_eigen (i : s) (x : X) : ∫ y, K (x, y) * φ i y ∂μ = nu i * φ i x := by
    rcases eq_or_lt_of_le (hnu_nn i) with hi0 | hipos
    · rw [hφ_zero i hi0.symm]; simp [← hi0]
    · have hae : (φ i : X → ℝ) =ᵐ[μ] (b i : X → ℝ) :=
        ((φ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)).symm.trans (by rw [hφ_toLp i hipos])
      have hint : ∫ y, K (x, y) * φ i y ∂μ = ∫ y, K (x, y) * (b i) y ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with y hy
        rw [hy]
      have hφ_val : φ i x = (nu i)⁻¹ * ∫ y, K (x, y) * (b i) y ∂μ := by
        have h1 : φ i = ⟨fun x ↦ (nu i)⁻¹ * ∫ y, K (x, y) * (b i) y ∂μ,
            continuous_const.mul (continuous_integral_kernel_mul_exp K (b i))⟩ := by
          dsimp only [φ]; exact dite_eq_left hipos
        rw [h1]; rfl
      rw [hint, hφ_val, ← mul_assoc, mul_inv_cancel₀ hipos.ne', one_mul]
  have hφ_orth_ne (i j : s) (hij : i ≠ j) : ∫ x, φ i x * φ j x ∂μ = 0 := by
    by_cases hi : 0 < nu i
    · by_cases hj : 0 < nu j
      · have hinner_eq : ∫ x, φ i x * φ j x ∂μ = ⟪(φ i).toLp 2 μ ℝ, (φ j).toLp 2 μ ℝ⟫_ℝ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(φ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
            (φ j).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hxi hxj
          rw [hxi, hxj, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [hinner_eq, hφ_toLp i hi, hφ_toLp j hj, b.orthonormal.inner_eq_zero hij]
      · rw [hφ_zero j (le_antisymm (not_lt.1 hj) (hnu_nn j))]; simp
    · rw [hφ_zero i (le_antisymm (not_lt.1 hi) (hnu_nn i))]; simp
  have hφ_orth_sq (i : s) (hi : 0 < nu i) : ∫ x, (φ i x) ^ 2 ∂μ = 1 := by
    have hinner_eq : ∫ x, (φ i x) ^ 2 ∂μ = ⟪(φ i).toLp 2 μ ℝ, (φ i).toLp 2 μ ℝ⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(φ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hxi
      rw [hxi, RCLike.inner_apply, conj_trivial, sq]
    rw [hinner_eq, hφ_toLp i hi, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have hrem_psd (f : Finset s) :
      let R_f : C(X × X, ℝ) := K - ∑ i ∈ f, nu i •
        ⟨fun p : X × X ↦ φ i p.1 * φ i p.2,
          ((φ i).continuous.comp continuous_fst).mul ((φ i).continuous.comp continuous_snd)⟩
      ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun a c ↦ R_f (x a, x c)).PosSemidef := by
    obtain ⟨hRf_symm, hTR_pos⟩ :=
      isPositive_remainder_kernel hK_symm hTK_pos b nu hTb φ hφ_toLp hnu_nn f
    exact posSemidef_of_isPositive_hilbertSchmidtIntegralCLM (μ := μ) hRf_symm hTR_pos
  have hbessel (f : Finset s) (x : X) : ∑ i ∈ f, nu i * (φ i x) ^ 2 ≤ K (x, x) := by
    have hnn := posSemidef_diag_nonneg (hrem_psd f) x
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, ContinuousMap.coe_mk, ← sq] at hnn
    linarith
  have hpoint_hasSum (x y : X) : HasSum (fun i : s ↦ nu i * φ i x * φ i y) (K (x, y)) := by
    have hdiag_x : Summable (fun i : s ↦ nu i * (φ i x) ^ 2) :=
      summable_of_sum_le (fun i ↦ mul_nonneg (hnu_nn i) (sq_nonneg _)) fun f ↦ hbessel f x
    let g (i : s) : C(X, ℝ) := (nu i * φ i x) • φ i
    have hg_sum : Summable g := by
      rw [summable_iff_vanishing_norm]
      intro ε hε
      set M : ℝ := ‖K‖ + 1
      have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg K) zero_lt_one
      have hK_le (z : X) : K (z, z) ≤ M :=
        ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm K (z, z))).trans
          (le_add_of_nonneg_right zero_le_one)
      obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.1 hdiag_x ((ε / 2) ^ 2 / M) (by positivity)
      refine ⟨s₀, fun t ht ↦ ?_⟩
      refine ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun z ↦ ?_).trans_lt (half_lt_self hε)
      have hsum_t_lt : ∑ i ∈ t, nu i * (φ i x) ^ 2 < (ε / 2) ^ 2 / M := by
        have h1 := hs₀ t ht
        rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hnu_nn i) (sq_nonneg _))] at h1
      have hcs : (∑ i ∈ t, |nu i * φ i x * φ i z|) ^ 2 ≤
          (∑ i ∈ t, nu i * (φ i x) ^ 2) * (∑ i ∈ t, nu i * (φ i z) ^ 2) := by
        have hrew : ∑ i ∈ t, |nu i * φ i x * φ i z| =
            ∑ i ∈ t, (Real.sqrt (nu i) * |φ i x|) * (Real.sqrt (nu i) * |φ i z|) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hnu_nn i)]
          calc nu i * |φ i x| * |φ i z|
              = (Real.sqrt (nu i) * Real.sqrt (nu i)) * |φ i x| * |φ i z| := by
                rw [Real.mul_self_sqrt (hnu_nn i)]
            _ = (Real.sqrt (nu i) * |φ i x|) * (Real.sqrt (nu i) * |φ i z|) := by ring
        rw [hrew]
        refine (Finset.sum_mul_sq_le_sq_mul_sq t _ _).trans_eq ?_
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
          rw [mul_pow, Real.sq_sqrt (hnu_nn i), sq_abs]
      have hsq_le : (∑ i ∈ t, |nu i * φ i x * φ i z|) ^ 2 ≤ (ε / 2) ^ 2 := by
        calc (∑ i ∈ t, |nu i * φ i x * φ i z|) ^ 2
            ≤ (∑ i ∈ t, nu i * (φ i x) ^ 2) * (∑ i ∈ t, nu i * (φ i z) ^ 2) := hcs
          _ ≤ ((ε / 2) ^ 2 / M) * M :=
              mul_le_mul hsum_t_lt.le ((hbessel t z).trans (hK_le z))
                (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnu_nn i) (sq_nonneg _)) (by positivity)
          _ = (ε / 2) ^ 2 := div_mul_cancel₀ _ hM_pos.ne'
      have habs_le : ∑ i ∈ t, |nu i * φ i x * φ i z| ≤ ε / 2 := by
        have hnonneg : 0 ≤ ∑ i ∈ t, |nu i * φ i x * φ i z| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        nlinarith [half_pos hε]
      calc ‖(∑ i ∈ t, g i) z‖
          = |∑ i ∈ t, nu i * φ i x * φ i z| := by
            rw [Real.norm_eq_abs]; simp [g, mul_assoc]
        _ ≤ ∑ i ∈ t, |nu i * φ i x * φ i z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ε / 2 := habs_le
    set S_x : C(X, ℝ) := ∑' i : s, g i
    let K_x : C(X, ℝ) := ⟨fun z ↦ K (x, z), K.continuous.comp (Continuous.prodMk_right x)⟩
    have hSx_eq_Kx : S_x = K_x := by
      apply ContinuousMap.toLp_injective μ (p := 2) (𝕜 := ℝ)
      apply b.repr.injective
      ext u
      rw [b.repr_apply_apply, b.repr_apply_apply]
      have hsum_Lp : HasSum (fun i : s ↦ (g i).toLp 2 μ ℝ) (S_x.toLp 2 μ ℝ) :=
        (ContinuousMap.toLp 2 μ ℝ).hasSum hg_sum.hasSum
      have hsum_inner : HasSum (fun i : s ↦ ⟪b u, (g i).toLp 2 μ ℝ⟫_ℝ)
          ⟪b u, S_x.toLp 2 μ ℝ⟫_ℝ :=
        (innerSL ℝ (b u)).hasSum hsum_Lp
      have hterm_inner (i : s) :
          ⟪b u, (g i).toLp 2 μ ℝ⟫_ℝ = if i = u then nu u * φ u x else 0 := by
        have hgi_toLp : (g i).toLp 2 μ ℝ = (nu i * φ i x) • (φ i).toLp 2 μ ℝ :=
          (ContinuousMap.toLp 2 μ ℝ).map_smul _ _
        rw [hgi_toLp, inner_smul_right]
        rcases eq_or_lt_of_le (hnu_nn i) with hi0 | hipos
        · rw [← hi0, zero_mul, zero_mul]
          by_cases hiu : i = u
          · subst hiu; simp [← hi0]
          · simp [hiu]
        · rw [hφ_toLp i hipos]
          by_cases hiu : i = u
          · subst hiu; simp [b.orthonormal.1]
          · simp [hiu, b.orthonormal.inner_eq_zero (Ne.symm hiu)]
      have hSx_inner : ⟪b u, S_x.toLp 2 μ ℝ⟫_ℝ = nu u * φ u x := by
        have h1 : HasSum (fun i : s ↦ if i = u then nu u * φ u x else 0)
            ⟪b u, S_x.toLp 2 μ ℝ⟫_ℝ := by
          simpa only [hterm_inner] using hsum_inner
        exact h1.unique (hasSum_ite_eq u (nu u * φ u x))
      have hKx_inner : ⟪b u, K_x.toLp 2 μ ℝ⟫_ℝ = nu u * φ u x := by
        rw [L2.inner_def]
        have hint : (∫ z, ⟪(b u) z, (K_x.toLp 2 μ ℝ) z⟫_ℝ ∂μ) =
            ∫ z, K (x, z) * (b u) z ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [K_x.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with z hz
          rw [hz, RCLike.inner_apply, conj_trivial]; dsimp only [K_x, ContinuousMap.coe_mk]
        rw [hint]
        rcases eq_or_lt_of_le (hnu_nn u) with hu0 | hupos
        · rw [hφ_zero u hu0.symm, ← hu0, zero_mul]
          have hTK_zero : T_K (b u) = 0 := by rw [hTb u, ← hu0, zero_smul]
          have hcont : Continuous (fun x' : X ↦ ∫ z, K (x', z) * (b u) z ∂μ) :=
            continuous_integral_kernel_mul_exp K (b u)
          have hae0 : (fun x' : X ↦ ∫ z, K (x', z) * (b u) z ∂μ) =ᵐ[μ] (0 : X → ℝ) := by
            filter_upwards [coeFn_hilbertSchmidtIntegralCLM K_Lp (b u),
              Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)),
              Lp.coeFn_zero ℝ 2 μ] with x' hx' hKx' h0
            have h0' : (T_K (b u)) x' = 0 := by rw [hTK_zero]; exact h0
            rw [Pi.zero_apply, ← h0', hx']
            refine integral_congr_ae ?_
            filter_upwards [hKx'] with z hz
            rw [hz]
          exact congrFun (hcont.ae_eq_iff_eq μ continuous_const |>.1 hae0) x
        · have hae : (b u : X → ℝ) =ᵐ[μ] (φ u : X → ℝ) :=
            (by rw [← hφ_toLp u hupos] : (b u : X → ℝ) = (φ u).toLp 2 μ ℝ).symm ▸
              (φ u).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)
          have hint2 : ∫ z, K (x, z) * (b u) z ∂μ = ∫ z, K (x, z) * φ u z ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hae] with z hz
            rw [hz]
          rw [hint2, hφ_eigen u x]
      exact hSx_inner.trans hKx_inner.symm
    have heval := (ContinuousMap.evalCLM ℝ y).hasSum hg_sum.hasSum
    have hKy : S_x y = K (x, y) := by rw [hSx_eq_Kx]; rfl
    rw [← hKy]
    simpa only [g, ContinuousMap.evalCLM_apply, smul_apply, smul_eq_mul,
      mul_assoc] using heval
  exact ⟨s, b, nu, φ, hTb, hnu_nn, hnull, hnu_sum, hnu_tsum, hφ_toLp, hφ_zero, hφ_eigen,
    hφ_orth_ne, hφ_orth_sq, hbessel, hpoint_hasSum⟩

private theorem exists_equiv_pos_decreasingRearrangement {ι : Type*} {nu : ι → ℝ}
    (hnull : Tendsto nu cofinite (𝓝 0)) :
    ∃ σ : {k : ℕ // 0 < TauCeti.decreasingRearrangement nu k} ≃ {i : ι // 0 < nu i},
      ∀ k, nu (σ k).val = TauCeti.decreasingRearrangement nu k.val := by
  classical
  set lam : ℕ → ℝ := TauCeti.decreasingRearrangement nu
  have hfiber (v : {v : ℝ // 0 < v}) :
      Nonempty ({k : ℕ // lam k = v.val} ≃ {i : ι // nu i = v.val}) := by
    have hv : 0 < v.val := v.property
    have hfin_gt : {i : ι | v.val < nu i}.Finite := by
      have h1 : {i : ι | ¬ nu i < v.val}.Finite := by
        simpa only [Filter.eventually_cofinite] using hnull.eventually_lt_const hv
      exact h1.subset fun i hi ↦ not_lt.2 hi.le
    have hfin_half : {i : ι | v.val / 2 < nu i}.Finite := by
      have h1 : {i : ι | ¬ nu i < v.val / 2}.Finite := by
        simpa only [Filter.eventually_cofinite] using hnull.eventually_lt_const (half_pos hv)
      exact h1.subset fun i hi ↦ not_lt.2 hi.le
    have hfin_ge : {i : ι | v.val ≤ nu i}.Finite :=
      hfin_half.subset fun i hi ↦ (half_lt_self hv).trans_le hi
    let t := (hfin_half.toFinset.filter (fun i ↦ nu i < v.val)).image nu
    let w := insert (v.val / 2) t
    have hw : w.Nonempty := ⟨_, mem_insert_self _ _⟩
    let b_val := w.max' hw
    have hb_ge : v.val / 2 ≤ b_val := le_max' w _ (mem_insert_self _ _)
    have hb_nonneg : 0 ≤ b_val := (half_pos hv).le.trans hb_ge
    have hb_lt : b_val < v.val := by
      refine (max'_lt_iff w hw).2 fun a ha ↦ ?_
      rcases mem_insert.1 ha with rfl | ha
      · exact half_lt_self hv
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
        exact (mem_filter.1 hi).2
    have hb_iff (i : ι) : b_val < nu i ↔ v.val ≤ nu i := by
      constructor
      · intro hbi
        by_contra! hlt
        have hit : i ∈ hfin_half.toFinset := hfin_half.mem_toFinset.2 (hb_ge.trans_lt hbi)
        have him : nu i ∈ w :=
          mem_insert_of_mem (mem_image.2 ⟨i, mem_filter.2 ⟨hit, hlt⟩, rfl⟩)
        exact hbi.not_ge (le_max' w _ him)
      · exact hb_lt.trans_le
    have hset_gt : {k : ℕ | v.val < lam k} = Set.Iio hfin_gt.toFinset.card :=
      TauCeti.setOf_lt_decreasingRearrangement hv.le hfin_gt
    have hfin_b : {i : ι | b_val < nu i}.Finite := hfin_ge.subset fun i hi ↦ (hb_iff i).1 hi
    have hset_ge : {k : ℕ | v.val ≤ lam k} = Set.Iio hfin_ge.toFinset.card := by
      have heq_set : {k : ℕ | v.val ≤ lam k} = {k : ℕ | b_val < lam k} := by
        ext k
        have hbdd : BddAbove (Set.range nu) := hnull.bddAbove_range_of_cofinite
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hvk
          exact hb_lt.trans_le hvk
        · intro hbk
          obtain ⟨s, hs, hsb⟩ :=
            (TauCeti.lt_decreasingRearrangement_iff hbdd hb_nonneg k).1 hbk
          exact TauCeti.le_decreasingRearrangement hbdd hs fun i hi ↦ (hb_iff i).1 (hsb i hi)
      have hcard_eq : hfin_b.toFinset.card = hfin_ge.toFinset.card := by
        congr 1; ext i; simp [hfin_ge.mem_toFinset, hb_iff]
      rw [heq_set, TauCeti.setOf_lt_decreasingRearrangement hb_nonneg hfin_b, hcard_eq]
    have hset_eq : {k : ℕ | lam k = v.val} =
      Set.Ico hfin_gt.toFinset.card hfin_ge.toFinset.card := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_Ico]
      constructor
      · intro hkv
        have hk_ge : k ∈ {k | v.val ≤ lam k} := hkv.ge
        have hk_not_gt : k ∉ {k | v.val < lam k} := not_lt.2 hkv.le
        rw [hset_ge, Set.mem_Iio] at hk_ge
        rw [hset_gt, Set.mem_Iio, not_lt] at hk_not_gt
        exact ⟨hk_not_gt, hk_ge⟩
      · rintro ⟨hk1, hk2⟩
        have hk_ge : v.val ≤ lam k := by
          have : k ∈ {k | v.val ≤ lam k} := by rw [hset_ge]; exact hk2
          exact this
        have hk_not_gt : ¬ v.val < lam k := by
          intro hgt
          have : k ∈ {k | v.val < lam k} := hgt
          rw [hset_gt, Set.mem_Iio] at this
          omega
        exact le_antisymm (not_lt.1 hk_not_gt) hk_ge
    have hfin_lam_eq : {k : ℕ | lam k = v.val}.Finite := by
      rw [hset_eq]; exact Set.finite_Ico _ _
    have hfin_nu_eq : {i : ι | nu i = v.val}.Finite := hfin_ge.subset fun i hi ↦ hi.ge
    have hsub : hfin_gt.toFinset ⊆ hfin_ge.toFinset := fun i hi ↦
      hfin_ge.mem_toFinset.2
        (show v.val ≤ nu i from (show v.val < nu i from hfin_gt.mem_toFinset.1 hi).le)
    have hsdiff : hfin_ge.toFinset \ hfin_gt.toFinset = hfin_nu_eq.toFinset := by
      rw [← Finset.coe_inj, Finset.coe_sdiff, hfin_ge.coe_toFinset, hfin_gt.coe_toFinset,
        hfin_nu_eq.coe_toFinset]
      ext i
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ (le_antisymm h1 h2).symm, fun h ↦ ⟨h.ge, h.le⟩⟩
    have hcard_lam :
        hfin_lam_eq.toFinset.card = hfin_ge.toFinset.card - hfin_gt.toFinset.card := by
      have h1 : hfin_lam_eq.toFinset = Finset.Ico hfin_gt.toFinset.card hfin_ge.toFinset.card := by
        rw [← Finset.coe_inj, hfin_lam_eq.coe_toFinset, Finset.coe_Ico]
        exact hset_eq
      rw [h1, Nat.card_Ico]
    have hcard_nu : hfin_nu_eq.toFinset.card = hfin_ge.toFinset.card - hfin_gt.toFinset.card := by
      rw [← hsdiff]
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      omega
    have heq_finset : ↥hfin_lam_eq.toFinset ≃ ↥hfin_nu_eq.toFinset :=
      Fintype.equivOfCardEq
        (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard_lam.trans hcard_nu.symm)
    exact ⟨(Equiv.subtypeEquivRight fun k ↦ hfin_lam_eq.mem_toFinset.symm).trans
      (heq_finset.trans (Equiv.subtypeEquivRight fun i ↦ hfin_nu_eq.mem_toFinset))⟩
  let φ (v : {v : ℝ // 0 < v}) : {k : ℕ // lam k = v.val} ≃ {i : ι // nu i = v.val} :=
    (hfiber v).some
  have h_inv_eq : ∀ (v₁ v₂ : {v : ℝ // 0 < v}) (hv : v₁ = v₂) (a : {i : ι // nu i = v₁.val}),
      ((φ v₂).symm ⟨a.val, a.property.trans (congrArg Subtype.val hv)⟩).val =
        ((φ v₁).symm a).val := by
    rintro v₁ _ rfl a; rfl
  have h_to_eq : ∀ (v₁ v₂ : {v : ℝ // 0 < v}) (hv : v₁ = v₂) (a : {k : ℕ // lam k = v₁.val}),
      (φ v₂ ⟨a.val, a.property.trans (congrArg Subtype.val hv)⟩).val = (φ v₁ a).val := by
    rintro v₁ _ rfl a; rfl
  refine ⟨
    { toFun := fun k ↦
        ⟨(φ ⟨lam k.val, k.property⟩ ⟨k.val, rfl⟩).val,
          (φ ⟨lam k.val, k.property⟩ ⟨k.val, rfl⟩).property.symm ▸ k.property⟩
      invFun := fun i ↦
        ⟨((φ ⟨nu i.val, i.property⟩).symm ⟨i.val, rfl⟩).val,
          ((φ ⟨nu i.val, i.property⟩).symm ⟨i.val, rfl⟩).property.symm ▸ i.property⟩
      left_inv := fun k ↦ by
        ext
        set v₁ : {v : ℝ // 0 < v} := ⟨lam k.val, k.property⟩
        set y : {i : ι // nu i = v₁.val} := φ v₁ ⟨k.val, rfl⟩
        set v₂ : {v : ℝ // 0 < v} := ⟨nu y.val, y.property.symm ▸ k.property⟩
        have hv : v₁ = v₂ := Subtype.ext y.property.symm
        change ((φ v₂).symm ⟨y.val, y.property.trans (congrArg Subtype.val hv)⟩).val = k.val
        rw [h_inv_eq v₁ v₂ hv y, Equiv.symm_apply_apply]
      right_inv := fun i ↦ by
        ext
        set v₁ : {v : ℝ // 0 < v} := ⟨nu i.val, i.property⟩
        set x : {k : ℕ // lam k = v₁.val} := (φ v₁).symm ⟨i.val, rfl⟩
        set v₂ : {v : ℝ // 0 < v} := ⟨lam x.val, x.property.symm ▸ i.property⟩
        have hv : v₁ = v₂ := Subtype.ext x.property.symm
        change ((φ v₂) ⟨x.val, x.property.trans (congrArg Subtype.val hv)⟩).val = i.val
        rw [h_to_eq v₁ v₂ hv x, Equiv.apply_symm_apply] },
    fun k ↦ (φ ⟨lam k.val, k.property⟩ ⟨k.val, rfl⟩).property⟩

/-- **Mercer spectral expansion on compact metric spaces**: on a compact metric space `X`
equipped with a finite open-positive Borel measure `μ`, every continuous positive-semidefinite
kernel `K : C(X × X, ℝ)` admits a nonnegative, antitone, summable eigenvalue sequence
`lam : ℕ → ℝ` with `∑' k, lam k = ∫ x, K (x, x) ∂μ` and continuous eigenfunctions
`e : ℕ → C(X, ℝ)` (`e k = 0` when `lam k = 0`) that are orthonormal on `{k | 0 < lam k}`, satisfy
`∫ y, K (x, y) * e k y ∂μ = lam k * e k x` for all `k` and `x`, and expand `K` both pointwise
(`HasSum`) and jointly uniformly on `X × X` (`TendstoUniformly`). -/
theorem exists_mercer_expansion [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    ∃ (lam : ℕ → ℝ) (e : ℕ → C(X, ℝ)),
      (∀ k, 0 ≤ lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      (∑' k, lam k = ∫ x, K (x, x) ∂μ) ∧
      (∀ k, lam k = 0 → e k = 0) ∧
      (∀ j k, j ≠ k → ∫ x, e j x * e k x ∂μ = 0) ∧
      (∀ k, 0 < lam k → ∫ x, (e k x) ^ 2 ∂μ = 1) ∧
      (∀ k x, ∫ y, K (x, y) * e k y ∂μ = lam k * e k x) ∧
      (∀ x y : X, HasSum (fun k ↦ lam k * e k x * e k y) (K (x, y))) ∧
      TendstoUniformly
        (fun N (p : X × X) ↦ ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2) K atTop := by
  classical
  have hK_symm : ∀ x y, K (x, y) = K (y, x) := fun x y ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hK_psd 2 ![x, y]).1 1) 0
  have hTK_pos : (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).IsPositive :=
    isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hK_psd
  obtain ⟨ι, b, nu, φ, hTb, hnu_nn, hnull, hnu_sum, hnu_tsum, hφ_toLp, hφ_zero, hφ_eigen,
    hφ_orth_ne, hφ_orth_sq, _, hpoint_hasSum⟩ :=
    exists_hilbertBasis_continuous_eigenfunctions (μ := μ) hK_psd
  set lam : ℕ → ℝ := TauCeti.decreasingRearrangement nu
  have hlam_nn (k : ℕ) : 0 ≤ lam k := TauCeti.decreasingRearrangement_nonneg k
  have hlam_anti : Antitone lam := TauCeti.antitone_decreasingRearrangement
  have hlam_sum : Summable lam :=
    (TauCeti.summable_decreasingRearrangement_iff hnu_nn hnull).2 hnu_sum
  have hlam_tsum : ∑' k, lam k = ∫ x, K (x, x) ∂μ :=
    (TauCeti.tsum_decreasingRearrangement hnu_nn hnull).trans hnu_tsum
  obtain ⟨σ, hσ⟩ := exists_equiv_pos_decreasingRearrangement hnull
  let e (k : ℕ) : C(X, ℝ) := if hk : 0 < lam k then φ (σ ⟨k, hk⟩).val else 0
  have he_zero (k : ℕ) (hk : lam k = 0) : e k = 0 := by
    dsimp only [e]; exact dite_eq_right (by simp [hk])
  have he_orth_ne (j k : ℕ) (hjk : j ≠ k) : ∫ x, e j x * e k x ∂μ = 0 := by
    by_cases hj : 0 < lam j
    · by_cases hk : 0 < lam k
      · have hj_eq : e j = φ (σ ⟨j, hj⟩).val := by dsimp only [e]; exact dite_eq_left hj
        have hk_eq : e k = φ (σ ⟨k, hk⟩).val := by dsimp only [e]; exact dite_eq_left hk
        rw [hj_eq, hk_eq]
        refine hφ_orth_ne _ _ fun heq ↦ hjk ?_
        exact Subtype.mk.inj (σ.injective (Subtype.ext heq))
      · rw [he_zero k (le_antisymm (not_lt.1 hk) (hlam_nn k))]; simp
    · rw [he_zero j (le_antisymm (not_lt.1 hj) (hlam_nn j))]; simp
  have he_orth_sq (k : ℕ) (hk : 0 < lam k) : ∫ x, (e k x) ^ 2 ∂μ = 1 := by
    have hk_eq : e k = φ (σ ⟨k, hk⟩).val := by dsimp only [e]; exact dite_eq_left hk
    rw [hk_eq]
    exact hφ_orth_sq _ (σ ⟨k, hk⟩).property
  have he_eigen (k : ℕ) (x : X) : ∫ y, K (x, y) * e k y ∂μ = lam k * e k x := by
    by_cases hk : 0 < lam k
    · have hk_eq : e k = φ (σ ⟨k, hk⟩).val := by dsimp only [e]; exact dite_eq_left hk
      rw [hk_eq, hφ_eigen (σ ⟨k, hk⟩).val x, hσ ⟨k, hk⟩]
    · have hk0 : lam k = 0 := le_antisymm (not_lt.1 hk) (hlam_nn k)
      rw [he_zero k hk0, hk0]; simp
  have he_hasSum (x y : X) : HasSum (fun k ↦ lam k * e k x * e k y) (K (x, y)) := by
    have h1 : HasSum (fun i : {i : ι // 0 < nu i} ↦ nu i.val * φ i.val x * φ i.val y) (K (x,
      y)) := by
      refine (hasSum_subtype_iff_of_support_subset (s := {i : ι | 0 < nu i}) fun i hi ↦ ?_).2
        (hpoint_hasSum x y)
      by_contra hnot
      have hi0 : nu i = 0 := le_antisymm (not_lt.1 hnot) (hnu_nn i)
      exact hi (by simp [hi0])
    have h2 : HasSum (fun k : {k : ℕ // 0 < lam k} ↦
        nu (σ k).val * φ (σ k).val x * φ (σ k).val y) (K (x, y)) :=
      (σ.hasSum_iff).2 h1
    have h2' : HasSum (fun k : {k : ℕ // 0 < lam k} ↦ lam k.val * e k.val x * e k.val y) (K (x,
      y)) := by
      refine h2.congr_fun fun k ↦ ?_
      have hk_eq : e k.val = φ (σ k).val := by dsimp only [e]; exact dite_eq_left k.property
      rw [hk_eq, hσ k]
    refine (hasSum_subtype_iff_of_support_subset (s := {k : ℕ | 0 < lam k}) fun k hk ↦ ?_).1 h2'
    by_contra hnot
    have hk0 : lam k = 0 := le_antisymm (not_lt.1 hnot) (hlam_nn k)
    exact hk (by simp [hk0])
  have hunif : TendstoUniformly
      (fun N (p : X × X) ↦ ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2) K atTop := by
    let D : ℕ → X → ℝ := fun N x ↦ ∑ k ∈ Finset.range N, lam k * (e k x) ^ 2
    have hD_unif : TendstoUniformly D (fun x ↦ K (x, x)) atTop := by
      refine Monotone.tendstoUniformly_of_forall_tendsto (fun N ↦ by dsimp [D]; fun_prop)
        (fun M N hMN x ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
          fun k _ _ ↦ mul_nonneg (hlam_nn k) (sq_nonneg _))
        (K.continuous.comp (continuous_id.prodMk continuous_id)) fun x ↦ ?_
      simpa only [D, sq, mul_assoc] using (he_hasSum x x).tendsto_sum_nat
    have hrem_N_psd (N : ℕ) :
        ∀ (n : ℕ) (x : Fin n → X),
          (Matrix.of fun a c ↦
            (⟨fun p ↦ K p - ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2, by fun_prop⟩ :
              C(X × X, ℝ)) (x a, x c)).PosSemidef := by
      let s_N : Finset ℕ := (Finset.range N).filter (fun k ↦ 0 < lam k)
      let emb : {k : ℕ // k ∈ s_N} ↪ ι :=
        ⟨fun k ↦ (σ ⟨k.val, (Finset.mem_filter.1 k.property).2⟩).val,
          fun a b h ↦ Subtype.ext (Subtype.mk.inj (σ.injective (Subtype.ext h)))⟩
      let f_N : Finset ι := s_N.attach.map emb
      obtain ⟨hRf_symm, hTR_pos⟩ :=
        isPositive_remainder_kernel hK_symm hTK_pos b nu hTb φ hφ_toLp hnu_nn f_N
      have hpsd_f := posSemidef_of_isPositive_hilbertSchmidtIntegralCLM (μ := μ) hRf_symm hTR_pos
      intro n x
      suffices hmat :
          (Matrix.of fun a c ↦
            (⟨fun p ↦ K p - ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2, by fun_prop⟩ :
              C(X × X, ℝ)) (x a, x c)) =
          (Matrix.of fun a c ↦
            (K - ∑ i ∈ f_N, nu i •
              ⟨fun p : X × X ↦ φ i p.1 * φ i p.2,
                ((φ i).continuous.comp continuous_fst).mul
                  ((φ i).continuous.comp continuous_snd)⟩) (x a, x c)) by
        rw [hmat]
        exact hpsd_f n x
      ext a c
      simp only [Matrix.of_apply, ContinuousMap.coe_mk, sub_apply,
        FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, f_N,
        Finset.sum_map]
      congr 1
      symm
      have hatt : (∑ k ∈ s_N.attach, nu (emb k) * (φ (emb k) (x a) * φ (emb k) (x c))) =
          ∑ k ∈ s_N, lam k * e k (x a) * e k (x c) := by
        have hrew (k : {k : ℕ // k ∈ s_N}) :
            nu (emb k) * (φ (emb k) (x a) * φ (emb k) (x c)) =
              lam k.val * e k.val (x a) * e k.val (x c) := by
          have hkpos : 0 < lam k.val := (Finset.mem_filter.1 k.property).2
          have hk_eq : e k.val = φ (σ ⟨k.val, hkpos⟩).val := by
            dsimp only [e]; exact dite_eq_left hkpos
          change nu (σ ⟨k.val, hkpos⟩).val * (φ (σ ⟨k.val, hkpos⟩).val (x a) *
              φ (σ ⟨k.val, hkpos⟩).val (x c)) = _
          rw [hk_eq, hσ ⟨k.val, hkpos⟩, mul_assoc]
        simp_rw [hrew]
        exact Finset.sum_attach s_N (fun k ↦ lam k * e k (x a) * e k (x c))
      rw [hatt]
      refine (Finset.sum_subset (Finset.filter_subset (fun k ↦ 0 < lam k) (Finset.range N))
        fun k hk hnot ↦ ?_).trans (Finset.sum_congr rfl fun k _ ↦ rfl)
      have hk0 : lam k = 0 :=
        le_antisymm (not_lt.1 fun hpos ↦ hnot (Finset.mem_filter.2 ⟨hk, hpos⟩)) (hlam_nn k)
      simp [hk0]
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hD_unif (ε / 2) (half_pos hε)] with N hN p
    have hdiag_le (x : X) : 0 ≤ K (x, x) - D N x ∧ K (x, x) - D N x ≤ ε / 2 := by
      have h0 := posSemidef_diag_nonneg (hrem_N_psd N) x
      dsimp only [ContinuousMap.coe_mk] at h0
      have h0' : 0 ≤ K (x, x) - D N x := by simpa only [D, sq, mul_assoc] using h0
      have hdist := hN x
      rw [Real.dist_eq, abs_of_nonneg h0'] at hdist
      exact ⟨h0', hdist.le⟩
    have hcs := posSemidef_sq_le_diag_mul_diag (hrem_N_psd N) p.1 p.2
    dsimp only [ContinuousMap.coe_mk] at hcs
    have hcs' : (K p - ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2) ^ 2 ≤
        (K (p.1, p.1) - D N p.1) * (K (p.2, p.2) - D N p.2) := by
      simpa only [D, sq, mul_assoc] using hcs
    have hsq_bound :
        (K p - ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2) ^ 2 ≤ (ε / 2) * (ε / 2) :=
      hcs'.trans (mul_le_mul (hdiag_le p.1).2 (hdiag_le p.2).2 (hdiag_le p.2).1 (half_pos hε).le)
    rw [Real.dist_eq]
    have habs : |K p - ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2| ≤ ε / 2 := by
      nlinarith [sq_abs (K p - ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2),
        abs_nonneg (K p - ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2), half_pos hε]
    exact habs.trans_lt (half_lt_self hε)
  exact ⟨lam, e, hlam_nn, hlam_anti, hlam_sum, hlam_tsum, he_zero, he_orth_ne, he_orth_sq,
    he_eigen, he_hasSum, hunif⟩

/-- **Norm / compact-open convergence of Mercer partial sums in `C(X × X, ℝ)`**: on a compact
metric space `X` equipped with a finite open-positive Borel measure `μ`, the finite-rank
continuous kernels `(x, y) ↦ ∑ k ∈ Finset.range N, lam k * e k x * e k y` converge to `K` in
`C(X × X, ℝ)`. -/
theorem exists_mercer_expansion_tendsto_continuousMap [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    ∃ (lam : ℕ → ℝ) (e : ℕ → C(X, ℝ)),
      (∀ k, 0 ≤ lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      (∑' k, lam k = ∫ x, K (x, x) ∂μ) ∧
      (∀ k, lam k = 0 → e k = 0) ∧
      (∀ j k, j ≠ k → ∫ x, e j x * e k x ∂μ = 0) ∧
      (∀ k, 0 < lam k → ∫ x, (e k x) ^ 2 ∂μ = 1) ∧
      (∀ k x, ∫ y, K (x, y) * e k y ∂μ = lam k * e k x) ∧
      (∀ x y : X, HasSum (fun k ↦ lam k * e k x * e k y) (K (x, y))) ∧
      Tendsto (fun N : ℕ ↦
        (⟨fun p : X × X ↦ ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2,
          by fun_prop⟩ : C(X × X, ℝ))) atTop (𝓝 K) := by
  obtain ⟨lam, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, hunif⟩ :=
    exists_mercer_expansion (μ := μ) hK_psd
  refine ⟨lam, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  rwa [ContinuousMap.tendsto_iff_tendstoUniformly]

/-- **Kernel-section membership in the Mercer ellipsoid**: given nonnegative eigenvalues `lam`,
eigenfunctions `e`, and diagonal convergence
`HasSum (fun k ↦ lam k * e k x₀ * e k x₀) (K (x₀, x₀))`,
the Mercer coefficient sequence `k ↦ lam k * e k x₀` of the kernel section `K (x₀, ·)` lies in
`RKHS.InMercerEllipsoid lam (Real.sqrt (K (x₀, x₀)))`. -/
theorem inMercerEllipsoid_kernel_section_of_mercer {Y : Type*} [TopologicalSpace Y]
    {K : C(Y × Y, ℝ)} {lam : ℕ → ℝ} {e : ℕ → C(Y, ℝ)} {x₀ : Y} (hlam_nn : ∀ k, 0 ≤ lam k)
    (hdiag : HasSum (fun k ↦ lam k * e k x₀ * e k x₀) (K (x₀, x₀))) :
    RKHS.InMercerEllipsoid lam (Real.sqrt (K (x₀, x₀))) (fun k ↦ lam k * e k x₀) := by
  have hK_nn : 0 ≤ K (x₀, x₀) := hdiag.nonneg fun k ↦ by
    have hrew : lam k * e k x₀ * e k x₀ = lam k * (e k x₀) ^ 2 := by ring
    rw [hrew]; exact mul_nonneg (hlam_nn k) (sq_nonneg _)
  have hsum_div : HasSum (fun k ↦ (lam k * e k x₀) ^ 2 / lam k) (K (x₀, x₀)) := by
    refine hdiag.congr_fun fun k ↦ ?_
    by_cases hk : lam k = 0
    · simp [hk]
    · field_simp [hk]
  exact (RKHS.inMercerEllipsoid_def _ _ _).2
    ⟨Real.sqrt_nonneg _, fun k hk ↦ by simp [hk], hsum_div.summable,
      hsum_div.tsum_eq.le.trans_eq (Real.sq_sqrt hK_nn).symm⟩

/-- **Existence of Mercer eigenvalue sequence and ellipsoid-bounded kernel sections**: on a
compact metric space `X` equipped with a finite open-positive Borel measure `μ`, any continuous
positive-semidefinite kernel `K : C(X × X, ℝ)` admits `lam : ℕ → ℝ` and `e : ℕ → C(X, ℝ)` such
that `RKHS.IsMercerEigenvalueSeq lam` holds and every kernel section `k ↦ lam k * e k x₀`
belongs to `RKHS.InMercerEllipsoid lam (Real.sqrt (K (x₀, x₀)))`. -/
theorem exists_mercer_expansion_inMercerEllipsoid [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    ∃ (lam : ℕ → ℝ) (e : ℕ → C(X, ℝ)),
      RKHS.IsMercerEigenvalueSeq lam ∧
      (∑' k, lam k = ∫ x, K (x, x) ∂μ) ∧
      (∀ k, lam k = 0 → e k = 0) ∧
      (∀ j k, j ≠ k → ∫ x, e j x * e k x ∂μ = 0) ∧
      (∀ k, 0 < lam k → ∫ x, (e k x) ^ 2 ∂μ = 1) ∧
      (∀ k x, ∫ y, K (x, y) * e k y ∂μ = lam k * e k x) ∧
      (∀ x y : X, HasSum (fun k ↦ lam k * e k x * e k y) (K (x, y))) ∧
      (∀ x₀ : X, RKHS.InMercerEllipsoid lam (Real.sqrt (K (x₀, x₀))) (fun k ↦ lam k * e k x₀)) ∧
      TendstoUniformly
        (fun N (p : X × X) ↦ ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2) K atTop := by
  obtain ⟨lam, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, hunif⟩ :=
    exists_mercer_expansion (μ := μ) hK_psd
  exact ⟨lam, e, (RKHS.isMercerEigenvalueSeq_def _).2 ⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, h9,
    fun x₀ ↦ inMercerEllipsoid_kernel_section_of_mercer h1 (h9 x₀ x₀), hunif⟩

end MercerExpansion

/-! ### Compact-interval `Set.Icc a b` Mercer theorem with full orthonormal basis -/

section IccMercerExpansion

/-- **Linear independence of monomials on `Set.Icc a b`**: for `a < b` in `ℝ` and `n : ℕ`, the
continuous monomial functions `t ↦ (t : ℝ) ^ j` (`j : Fin n`) are linearly independent in
`C(Set.Icc a b, ℝ)`. -/
theorem linearIndependent_monomial_Icc {a b : ℝ} (hab : a < b) (n : ℕ) :
    LinearIndependent ℝ
      (fun j : Fin n ↦ (⟨fun t : Set.Icc a b ↦ (t : ℝ) ^ j.val, by fun_prop⟩ :
        C(Set.Icc a b, ℝ))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j₀
  by_contra hcj₀
  let P : Polynomial ℝ := ∑ j : Fin n, Polynomial.monomial j.val (c j)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff j₀.val = c j₀ := by
      have h1 : P.coeff j₀.val = ∑ j : Fin n, (Polynomial.monomial j.val (c j)).coeff j₀.val := by
        simpa only [P, Polynomial.lcoeff_apply] using
          map_sum (Polynomial.lcoeff ℝ j₀.val) (fun j : Fin n ↦ Polynomial.monomial j.val (c j))
            Finset.univ
      rw [h1]
      have hite (j : Fin n) :
          (Polynomial.monomial j.val (c j)).coeff j₀.val = if j = j₀ then c j else 0 := by
        rw [Polynomial.coeff_monomial_apply]
        rcases eq_or_ne j j₀ with rfl | h
        · simp
        · rw [ite_eq_right (Ne.symm (mt Fin.ext h)), ite_eq_right h]
      simp_rw [hite, Finset.sum_ite_eq' Finset.univ j₀]
      simp
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hcj₀ hcoeff.symm
  have hsub : Set.Icc a b ⊆ (P.roots.toFinset : Set ℝ) := fun x hx ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    have hval := congrFun (congrArg DFunLike.coe hc) ⟨x, hx⟩
    have heval : P.eval x = ∑ j : Fin n, c j * x ^ j.val := by
      simpa only [P, Polynomial.coe_evalRingHom, Polynomial.eval_monomial] using
        map_sum (Polynomial.evalRingHom x) (fun j : Fin n ↦ Polynomial.monomial j.val (c j))
          Finset.univ
    rw [heval]
    simpa [FunLike.coe_sum] using hval
  exact (Set.Icc_infinite hab) (P.roots.toFinset.finite_toSet.subset hsub)

/-- **Polynomial Gram–Schmidt extension on `Set.Icc a b`**: for `a < b` in `ℝ` and
`μ = Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume`, any finite orthonormal family
`e₀ : Fin m → C(Set.Icc a b, ℝ)` extends to a full `ℕ`-indexed orthonormal sequence
`e : ℕ → C(Set.Icc a b, ℝ)` in `C(Set.Icc a b, ℝ)`. -/
theorem exists_orthonormal_nat_extend_Icc {a b : ℝ} (hab : a < b) {m : ℕ}
    (e₀ : Fin m → C(Set.Icc a b, ℝ))
    (he₀ : ∀ i j : Fin m,
      ∫ t : Set.Icc a b, e₀ i t * e₀ j t
        ∂(Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) = if i = j then 1 else 0) :
    ∃ e : ℕ → C(Set.Icc a b, ℝ),
      (∀ k (hk : k < m), e k = e₀ ⟨k, hk⟩) ∧
      (∀ j k : ℕ,
        ∫ t : Set.Icc a b, e j t * e k t
          ∂(Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) = if j = k then 1 else 0) := by
  classical
  let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
  let : μ.IsOpenPosMeasure := isOpenPosMeasure_comap_subtype_Icc hab
  have h_next (k : ℕ) (prev : Fin k → C(Set.Icc a b, ℝ))
      (hprev_orth : ∀ i j : Fin k,
        ∫ t : Set.Icc a b, prev i t * prev j t ∂μ = if i = j then 1 else 0)
      (hprev_ext : ∀ (i : Fin k) (hi : i.val < m), prev i = e₀ ⟨i.val, hi⟩) :
      ∃ nxt : C(Set.Icc a b, ℝ),
        let fn : Fin (k + 1) → C(Set.Icc a b, ℝ) := Fin.snoc prev nxt
        (∀ i j : Fin (k + 1),
          ∫ t : Set.Icc a b, fn i t * fn j t ∂μ = if i = j then 1 else 0) ∧
        (∀ (i : Fin (k + 1)) (hi : i.val < m), fn i = e₀ ⟨i.val, hi⟩) := by
    by_cases hkm : k < m
    · refine ⟨e₀ ⟨k, hkm⟩, fun i j ↦ ?_, fun i ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.snoc_last, ↓reduceIte]
          simpa using he₀ ⟨k, hkm⟩ ⟨k, hkm⟩
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne',
            ↓reduceIte]
          rw [hprev_ext j' (j'.isLt.trans hkm)]
          simpa [Fin.ext_iff, j'.isLt.ne'] using he₀ ⟨k, hkm⟩ ⟨j'.val, j'.isLt.trans hkm⟩
        · simp only [Fin.snoc_castSucc, Fin.snoc_last, (Fin.castSucc_lt_last i').ne,
            ↓reduceIte]
          rw [hprev_ext i' (i'.isLt.trans hkm)]
          simpa [Fin.ext_iff, i'.isLt.ne] using he₀ ⟨i'.val, i'.isLt.trans hkm⟩ ⟨k, hkm⟩
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          exact hprev_orth i' j'
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · intro hi; simp [Fin.snoc_last]
        · intro hi; simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact hprev_ext i' hi
    · let monom : Fin (k + 1) → C(Set.Icc a b, ℝ) :=
        fun j ↦ ⟨fun t : Set.Icc a b ↦ (t : ℝ) ^ j.val, by fun_prop⟩
      have hex_notMem : ∃ j : Fin (k + 1), monom j ∉ Submodule.span ℝ (Set.range prev) := by
        by_contra! hsub
        have : Module.Finite ℝ (Submodule.span ℝ (Set.range prev)) :=
          FiniteDimensional.span_of_finite ℝ (Set.finite_range prev)
        have hle : Submodule.span ℝ (Set.range monom) ≤ Submodule.span ℝ (Set.range prev) :=
          Submodule.span_le.2 (Set.range_subset_iff.2 hsub)
        have hfin1 : Module.finrank ℝ (Submodule.span ℝ (Set.range monom)) = k + 1 := by
          rw [finrank_span_eq_card (linearIndependent_monomial_Icc hab (k + 1)), Fintype.card_fin]
        have hfin2 : Module.finrank ℝ (Submodule.span ℝ (Set.range prev)) ≤ k :=
          (finrank_range_le_card (R := ℝ) prev).trans_eq (Fintype.card_fin k)
        have hmono := Submodule.finrank_mono hle
        omega
      obtain ⟨j₀, hj₀⟩ := hex_notMem
      let p : C(Set.Icc a b, ℝ) := monom j₀
      let c (i : Fin k) : ℝ := ∫ t : Set.Icc a b, prev i t * p t ∂μ
      let g : C(Set.Icc a b, ℝ) := p - ∑ i : Fin k, c i • prev i
      have hg_ne : g ≠ 0 := by
        intro hg0
        have hp_eq : p = ∑ i : Fin k, c i • prev i := sub_eq_zero.1 hg0
        apply hj₀
        rw [show monom j₀ = p from rfl, hp_eq]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Set.Icc a b, g t₀ ≠ 0 := by
        by_contra! h0
        exact hg_ne (DFunLike.ext _ _ h0)
      have hg_int (i : Fin k) : Integrable (fun t : Set.Icc a b ↦ prev i t * p t) μ :=
        continuousMap_integrable_exp (prev i * p)
      have hprev_int (i' i : Fin k) :
          Integrable (fun t : Set.Icc a b ↦ prev i' t * (c i * prev i t)) μ :=
        continuousMap_integrable_exp (prev i' * (c i • prev i))
      have hg_orth (i' : Fin k) : ∫ t : Set.Icc a b, prev i' t * g t ∂μ = 0 := by
        have hexp : (fun t : Set.Icc a b ↦ prev i' t * g t) =
            fun t ↦ prev i' t * p t - ∑ i : Fin k, prev i' t * (c i * prev i t) := by
          ext t
          simp only [g, sub_apply, FunLike.coe_sum, Finset.sum_apply,
            smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
        rw [hexp, integral_sub (hg_int i') (integrable_finsetSum _ fun i _ ↦ hprev_int i' i),
          integral_finsetSum _ fun i _ ↦ hprev_int i' i]
        have hterm (i : Fin k) :
            (∫ t : Set.Icc a b, prev i' t * (c i * prev i t) ∂μ) =
              if i = i' then c i' else 0 := by
          have hrew : (fun t : Set.Icc a b ↦ prev i' t * (c i * prev i t)) =
              fun t ↦ c i * (prev i' t * prev i t) := by ext t; ring
          rw [hrew, integral_const_mul, hprev_orth i' i]
          by_cases hii' : i = i'
          · subst hii'; simp
          · simp [hii', Ne.symm hii']
        simp_rw [hterm, Finset.sum_ite_eq' Finset.univ i']
        simp [c]
      have hg_sq_pos : 0 < ∫ t : Set.Icc a b, (g t) ^ 2 ∂μ := by
        let U : Set (Set.Icc a b) := {t | (g t₀) ^ 2 / 2 < (g t) ^ 2}
        have hU_open : IsOpen U := isOpen_lt continuous_const (g.continuous.pow 2)
        have ht₀_U : t₀ ∈ U := half_lt_self (sq_pos_of_ne_zero ht₀)
        have hU_pos : 0 < μ.real U := by
          rw [measureReal_def]
          exact ENNReal.toReal_pos (hU_open.measure_pos μ ⟨t₀, ht₀_U⟩).ne' (measure_ne_top μ U)
        have hgsq_int : Integrable (fun t : Set.Icc a b ↦ (g t) ^ 2) μ :=
          continuousMap_integrable_exp (g ^ 2)
        calc 0 < μ.real U * ((g t₀) ^ 2 / 2) := mul_pos hU_pos (half_pos (sq_pos_of_ne_zero ht₀))
          _ = ∫ _ in U, ((g t₀) ^ 2 / 2) ∂μ := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ t in U, (g t) ^ 2 ∂μ :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top μ U))
                hgsq_int.integrableOn hU_open.measurableSet fun t ht ↦ ht.le
          _ ≤ ∫ t : Set.Icc a b, (g t) ^ 2 ∂μ :=
              setIntegral_le_integral hgsq_int (.of_forall fun _ ↦ sq_nonneg _)
      set r : ℝ := Real.sqrt (∫ t : Set.Icc a b, (g t) ^ 2 ∂μ)
      let f : C(Set.Icc a b, ℝ) := r⁻¹ • g
      refine ⟨f, fun i j ↦ ?_, fun i ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.snoc_last, ↓reduceIte, f, smul_apply, smul_eq_mul]
          have hrew : (fun t : Set.Icc a b ↦ r⁻¹ * g t * (r⁻¹ * g t)) =
              fun t ↦ (r⁻¹) ^ 2 * (g t) ^ 2 := by ext t; ring
          rw [hrew, integral_const_mul, inv_pow, Real.sq_sqrt hg_sq_pos.le,
            inv_mul_cancel₀ hg_sq_pos.ne']
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne',
            ↓reduceIte, f, smul_apply, smul_eq_mul]
          have hrew : (fun t : Set.Icc a b ↦ r⁻¹ * g t * prev j' t) =
              fun t ↦ r⁻¹ * (prev j' t * g t) := by ext t; ring
          rw [hrew, integral_const_mul, hg_orth j', mul_zero]
        · simp only [Fin.snoc_castSucc, Fin.snoc_last, (Fin.castSucc_lt_last i').ne,
            ↓reduceIte, f, smul_apply, smul_eq_mul]
          have hrew : (fun t : Set.Icc a b ↦ prev i' t * (r⁻¹ * g t)) =
              fun t ↦ r⁻¹ * (prev i' t * g t) := by ext t; ring
          rw [hrew, integral_const_mul, hg_orth i', mul_zero]
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          exact hprev_orth i' j'
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · intro hi; exfalso; exact hkm (by simpa using hi)
        · intro hi; simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact hprev_ext i' hi
  let P (k : ℕ) : Type _ :=
    { prev : Fin k → C(Set.Icc a b, ℝ) //
      (∀ i j : Fin k, ∫ t : Set.Icc a b, prev i t * prev j t ∂μ = if i = j then 1 else 0) ∧
      (∀ (i : Fin k) (hi : i.val < m), prev i = e₀ ⟨i.val, hi⟩) }
  let step : ∀ k : ℕ, P k :=
    Nat.rec ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      fun k prev ↦
        ⟨Fin.snoc prev.val (h_next k prev.val prev.property.1 prev.property.2).choose,
          (h_next k prev.val prev.property.1 prev.property.2).choose_spec⟩
  let e (k : ℕ) : C(Set.Icc a b, ℝ) := (step (k + 1)).val (Fin.last k)
  have hstep_val (n : ℕ) : ∀ i : Fin n, (step n).val i = e i.val := by
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i
      change (Fin.snoc (step n).val
        (h_next n (step n).val (step n).property.1 (step n).property.2).choose :
          Fin (n + 1) → C(Set.Icc a b, ℝ)) i = e i.val
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last, Fin.val_last]
        dsimp only [e, step]
        rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc, ih j]; rfl
  refine ⟨e, fun k hk ↦ ?_, fun j k ↦ ?_⟩
  · have h1 := (step (k + 1)).property.2 (Fin.last k) (by simpa using hk)
    simpa [e] using h1
  · let n := max j k + 1
    have hj : j < n := Nat.lt_succ_of_le (le_max_left j k)
    have hk : k < n := Nat.lt_succ_of_le (le_max_right j k)
    have h1 := (step n).property.1 ⟨j, hj⟩ ⟨k, hk⟩
    rw [hstep_val n ⟨j, hj⟩, hstep_val n ⟨k, hk⟩] at h1
    simpa [Fin.ext_iff] using h1

/-- **Compact-interval `Set.Icc a b` Mercer expansion theorem**: for `a < b` in `ℝ` and
`μ = Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume`, every continuous positive-semidefinite
kernel `K : C(Set.Icc a b × Set.Icc a b, ℝ)` admits a nonnegative, antitone, summable eigenvalue
sequence `lam : ℕ → ℝ` and a full `ℕ`-indexed orthonormal sequence `e : ℕ → C(Set.Icc a b, ℝ)`
of continuous eigenfunctions satisfying both `∂μ` and interval-integral (`∫ t in a..b, ...`)
identities, pointwise `HasSum` expansion, and joint uniform convergence on
`Set.Icc a b × Set.Icc a b`. -/
theorem exists_mercer_expansion_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
    ∃ (lam : ℕ → ℝ) (e : ℕ → C(Set.Icc a b, ℝ)),
      (∀ k, 0 ≤ lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      (∑' k, lam k = ∫ t : Set.Icc a b, K (t, t) ∂μ) ∧
      (∑' k, lam k = ∫ t in a..b, Set.IccExtend hab.le (fun s ↦ K (s, s)) t) ∧
      (∀ j k, ∫ t : Set.Icc a b, e j t * e k t ∂μ = if j = k then 1 else 0) ∧
      (∀ j k, ∫ t in a..b, Set.IccExtend hab.le (e j) t * Set.IccExtend hab.le (e k) t =
        if j = k then 1 else 0) ∧
      (∀ k (t : Set.Icc a b), ∫ s : Set.Icc a b, K (t, s) * e k s ∂μ = lam k * e k t) ∧
      (∀ k (t : Set.Icc a b),
        ∫ s in a..b, Set.IccExtend hab.le (fun r ↦ K (t, r)) s * Set.IccExtend hab.le (e k) s =
          lam k * e k t) ∧
      (∀ t s : Set.Icc a b, HasSum (fun k ↦ lam k * e k t * e k s) (K (t, s))) ∧
      TendstoUniformly
        (fun N (p : Set.Icc a b × Set.Icc a b) ↦
          ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2) K atTop := by
  classical
  let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
  let : μ.IsOpenPosMeasure := isOpenPosMeasure_comap_subtype_Icc hab
  obtain ⟨lam, e₀, hlam_nn, hlam_anti, hlam_sum, hlam_tsum, he₀_zero, he₀_orth_ne, he₀_orth_sq,
    he₀_eigen, he₀_hasSum, he₀_unif⟩ := exists_mercer_expansion (μ := μ) hK_psd
  have h_interval_bridges (e : ℕ → C(Set.Icc a b, ℝ))
      (he_orth : ∀ j k, ∫ t : Set.Icc a b, e j t * e k t ∂μ = if j = k then 1 else 0)
      (he_eigen : ∀ k (t : Set.Icc a b), ∫ s : Set.Icc a b, K (t, s) * e k s ∂μ = lam k * e k t) :
      (∑' k, lam k = ∫ t in a..b, Set.IccExtend hab.le (fun s ↦ K (s, s)) t) ∧
      (∀ j k, ∫ t in a..b, Set.IccExtend hab.le (e j) t * Set.IccExtend hab.le (e k) t =
        if j = k then 1 else 0) ∧
      (∀ k (t : Set.Icc a b),
        ∫ s in a..b, Set.IccExtend hab.le (fun r ↦ K (t, r)) s * Set.IccExtend hab.le (e k) s =
          lam k * e k t) := by
    refine ⟨hlam_tsum.trans (integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun t ↦ by simp),
      fun j k ↦ ?_, fun k t ↦ ?_⟩
    · rw [← integral_comap_subtype_Icc_eq_intervalIntegral hab.le
        (g := fun t : Set.Icc a b ↦ e j t * e k t) fun t ↦ by simp, he_orth]
    · rw [← integral_comap_subtype_Icc_eq_intervalIntegral hab.le
        (g := fun s : Set.Icc a b ↦ K (t, s) * e k s) fun s ↦ by simp, he_eigen]
  by_cases h_all_pos : ∀ k : ℕ, 0 < lam k
  · have he_orth (j k : ℕ) : ∫ t : Set.Icc a b, e₀ j t * e₀ k t ∂μ = if j = k then 1 else 0 := by
      by_cases hjk : j = k
      · subst hjk; simpa [sq] using he₀_orth_sq j (h_all_pos j)
      · rw [ite_eq_right hjk]; exact he₀_orth_ne j k hjk
    obtain ⟨h1, h2, h3⟩ := h_interval_bridges e₀ he_orth he₀_eigen
    exact ⟨lam, e₀, hlam_nn, hlam_anti, hlam_sum, hlam_tsum, h1, he_orth, h2, he₀_eigen, h3,
      he₀_hasSum, he₀_unif⟩
  · push Not at h_all_pos
    have h_ex : ∃ k : ℕ, lam k = 0 := by
      obtain ⟨k, hk⟩ := h_all_pos
      exact ⟨k, le_antisymm hk (hlam_nn k)⟩
    let m : ℕ := Nat.find h_ex
    have hm_zero : lam m = 0 := Nat.find_spec h_ex
    have hlt_pos (k : ℕ) (hk : k < m) : 0 < lam k :=
      lt_of_le_of_ne (hlam_nn k) (Ne.symm (Nat.find_min h_ex hk))
    have hge_zero (k : ℕ) (hk : m ≤ k) : lam k = 0 :=
      le_antisymm ((hlam_anti hk).trans_eq hm_zero) (hlam_nn k)
    obtain ⟨e, he_ext, he_orth⟩ := exists_orthonormal_nat_extend_Icc hab (fun i : Fin m ↦ e₀ i.val)
      fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simpa [sq] using he₀_orth_sq i.val (hlt_pos i.val i.isLt)
        · rw [ite_eq_right hij]
          exact he₀_orth_ne i.val j.val fun heq ↦ hij (Fin.ext heq)
    have he_term (k : ℕ) (t s : Set.Icc a b) : lam k * e k t * e k s = lam k * e₀ k t * e₀ k s := by
      by_cases hk : k < m
      · rw [he_ext k hk]
      · simp [hge_zero k (not_lt.1 hk)]
    have he_eigen (k : ℕ) (t : Set.Icc a b) :
        ∫ s : Set.Icc a b, K (t, s) * e k s ∂μ = lam k * e k t := by
      by_cases hk : k < m
      · rw [he_ext k hk]; exact he₀_eigen k t
      · have hk0 : lam k = 0 := hge_zero k (not_lt.1 hk)
        rw [hk0, zero_mul]
        have hK_fin (s : Set.Icc a b) :
            K (t, s) = ∑ j ∈ Finset.range m, lam j * e j t * e j s := by
          rw [← (he₀_hasSum t s).tsum_eq, tsum_eq_sum (s := Finset.range m)]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [he_ext j (Finset.mem_range.1 hj)]
          · intro j hj
            simp [hge_zero j (not_lt.1 (Finset.mem_range.not.1 hj))]
        have hrew : (fun s : Set.Icc a b ↦ K (t, s) * e k s) =
            fun s ↦ ∑ j ∈ Finset.range m, (lam j * e j t) * (e j s * e k s) := by
          ext s; rw [hK_fin s, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hint_mem (j : ℕ) :
            Integrable (fun s : Set.Icc a b ↦ (lam j * e j t) * (e j s * e k s)) μ :=
          continuousMap_integrable_exp ((ContinuousMap.const _ (lam j * e j t)) * (e j * e k))
        rw [hrew, integral_finsetSum _ fun j _ ↦ hint_mem j]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j ≠ k := ((Finset.mem_range.1 hj).trans_le (not_lt.1 hk)).ne
        rw [integral_const_mul, he_orth j k, ite_eq_right hjk, mul_zero]
    obtain ⟨h1, h2, h3⟩ := h_interval_bridges e he_orth he_eigen
    refine ⟨lam, e, hlam_nn, hlam_anti, hlam_sum, hlam_tsum, h1, he_orth, h2, he_eigen, h3,
      fun t s ↦ ?_, ?_⟩
    · simpa only [he_term] using he₀_hasSum t s
    · simpa only [he_term] using he₀_unif

/-- **Interval-integral Mercer expansion theorem on `Set.Icc a b`**: given `a < b` in `ℝ`, a
continuous positive-semidefinite kernel `K : C(Set.Icc a b × Set.Icc a b, ℝ)`, and any extension
`K' : ℝ → ℝ → ℝ` agreeing with `K` on `Set.Icc a b ×ˢ Set.Icc a b`, there exist an antitone
summable eigenvalue sequence `lam : ℕ → ℝ` and continuous eigenfunctions `e' : ℕ → ℝ → ℝ`
orthonormal on `a..b` satisfying `∫ s in a..b, K' t s * e' k s = lam k * e' k t` for all
`t ∈ Set.Icc a b`, `∑' k, lam k = ∫ t in a..b, K' t t`, and joint uniform convergence on
`Set.Icc a b × Set.Icc a b`. -/
theorem exists_mercer_expansion_intervalIntegral {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    (hK' : ∀ t s : Set.Icc a b, K (t, s) = K' t s) :
    ∃ (lam : ℕ → ℝ) (e' : ℕ → ℝ → ℝ),
      (∀ k, 0 ≤ lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      (∀ k, Continuous (e' k)) ∧
      (∑' k, lam k = ∫ t in a..b, K' t t) ∧
      (∀ j k, ∫ t in a..b, e' j t * e' k t = if j = k then 1 else 0) ∧
      (∀ k (t : Set.Icc a b), ∫ s in a..b, K' t s * e' k s = lam k * e' k t) ∧
      (∀ t s : Set.Icc a b, HasSum (fun k ↦ lam k * e' k t * e' k s) (K' t s)) ∧
      TendstoUniformly
        (fun N (p : Set.Icc a b × Set.Icc a b) ↦
          ∑ k ∈ Finset.range N, lam k * e' k p.1 * e' k p.2) K atTop := by
  let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
  obtain ⟨lam, e, hlam_nn, hlam_anti, hlam_sum, hlam_tsum, _, he_orth, _, he_eigen, _,
    he_hasSum, he_unif⟩ := exists_mercer_expansion_Icc hab hK_psd
  let e' (k : ℕ) : ℝ → ℝ := Set.IccExtend hab.le (e k)
  have he'_val (k : ℕ) (t : Set.Icc a b) : e' k t = e k t := Set.IccExtend_val hab.le (e k) t
  refine ⟨lam, e', hlam_nn, hlam_anti, hlam_sum, fun k ↦ (e k).continuous.Icc_extend',
    ?_, fun j k ↦ ?_, fun k t ↦ ?_, fun t s ↦ ?_, ?_⟩
  · rw [hlam_tsum, integral_comap_subtype_Icc_eq_intervalIntegral hab.le
      (g := fun t : Set.Icc a b ↦ K (t, t)) (g' := fun t : ℝ ↦ K' t t) fun t ↦ hK' t t]
  · rw [← integral_comap_subtype_Icc_eq_intervalIntegral hab.le
      (g := fun t : Set.Icc a b ↦ e j t * e k t) fun t ↦ by simp [he'_val], he_orth]
  · rw [he'_val, ← he_eigen k t,
      integral_comap_subtype_Icc_eq_intervalIntegral hab.le
        (g := fun s : Set.Icc a b ↦ K (t, s) * e k s)
        (g' := fun s : ℝ ↦ K' t s * e' k s) fun s ↦ by rw [hK' t s, he'_val]]
  · simpa only [he'_val, ← hK' t s] using he_hasSum t s
  · simpa only [he'_val] using he_unif

end IccMercerExpansion

/-! ### Concrete positive, uniqueness, negative, and sharpness witnesses on `[0, 1]` -/

section UnitIntervalExpansionWitnesses

/-- **Positive Mercer expansion witness on `Set.Icc (0 : ℝ) 1`**: for the constant kernel
`K ≡ 1`, `lam k = if k = 0 then 1 else 0` and an orthonormal extension `e : ℕ → C(Set.Icc 0 1, ℝ)`
with `e 0 = ContinuousMap.const _ 1` satisfy all conclusions of `exists_mercer_expansion_Icc`. -/
theorem mercer_expansion_const_one_witness_Icc_zero_one :
    let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
    let K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
    let lam : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    ∃ e : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ),
      e 0 = ContinuousMap.const _ 1 ∧
      (∀ k, 0 ≤ lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      (∑' k, lam k = ∫ t : Set.Icc (0 : ℝ) 1, K (t, t) ∂μ) ∧
      (∀ j k, ∫ t : Set.Icc (0 : ℝ) 1, e j t * e k t ∂μ = if j = k then 1 else 0) ∧
      (∀ k (t : Set.Icc (0 : ℝ) 1), ∫ s : Set.Icc (0 : ℝ) 1, K (t, s) * e k s ∂μ = lam k * e k t) ∧
      (∀ t s : Set.Icc (0 : ℝ) 1, HasSum (fun k ↦ lam k * e k t * e k s) (K (t, s))) ∧
      TendstoUniformly
        (fun N (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ↦
          ∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2) K atTop := by
  intro μ K lam
  have h1_int : (∫ _ : Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂μ) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_comap_subtype_Icc_univ zero_le_one,
      sub_zero]
  obtain ⟨e, he0, he_orth⟩ := exists_orthonormal_nat_extend_Icc zero_lt_one
    (fun _ : Fin 1 ↦ (ContinuousMap.const _ 1 : C(Set.Icc (0 : ℝ) 1, ℝ))) fun i j ↦ by
      fin_cases i; fin_cases j
      change ∫ _ : Set.Icc (0 : ℝ) 1, (1 : ℝ) * 1 ∂μ = 1
      simpa only [mul_one] using h1_int
  have he0_eq : e 0 = ContinuousMap.const _ 1 := he0 0 zero_lt_one
  refine ⟨e, he0_eq, fun k ↦ by dsimp [lam]; split_ifs <;> norm_num, fun j k hjk ↦ ?_,
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [lam, show k ≠ 0 by simpa using hk],
    ?_, he_orth, fun k t ↦ ?_, fun t s ↦ ?_, ?_⟩
  · dsimp only [lam]
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk]
    omega
  · rw [tsum_eq_single 0 (fun k hk ↦ by simp [lam, hk])]
    simp [lam, K, h1_int]
  · by_cases hk : k = 0
    · subst hk
      simp [lam, K, he0_eq, h1_int]
    · have horth := he_orth 0 k
      rw [he0_eq, ite_eq_right (Ne.symm hk)] at horth
      simpa [lam, K, hk] using horth
  · have hsum := hasSum_single 0 (f := fun k ↦ lam k * e k t * e k s) fun k hk ↦ by
      simp [lam, hk]
    simpa [lam, K, he0_eq] using hsum
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop 1] with N hN p
    have hsum_eq : (∑ k ∈ Finset.range N, lam k * e k p.1 * e k p.2) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [lam, he0_eq]
      · intro k _ hk; simp [lam, hk]
      · intro h0; exfalso; exact (Finset.mem_range.not.1 h0) (Nat.succ_le_iff.1 hN)
    rw [hsum_eq]
    simpa [K] using hε

/-- **Spectral uniqueness for `K ≡ 1` on `Set.Icc (0 : ℝ) 1`**: any Mercer expansion `(lam, e)`
of `K ≡ 1` has `lam 0 = 1`, `lam (k + 1) = 0` for all `k`, and `e 0 = ±1`. -/
theorem mercer_expansion_const_one_unique_Icc_zero_one
    {lam : ℕ → ℝ} {e : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_anti : Antitone lam) (hlam_sum : Summable lam)
    (hlam_tsum : ∑' k, lam k =
      ∫ _ : Set.Icc (0 : ℝ) 1, (1 : ℝ)
        ∂(Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))
    (he_orth : ∀ j k,
      ∫ t : Set.Icc (0 : ℝ) 1, e j t * e k t
        ∂(Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) = if j = k then 1 else 0)
    (he_eigen : ∀ k (t : Set.Icc (0 : ℝ) 1),
      ∫ s : Set.Icc (0 : ℝ) 1, (1 : ℝ) * e k s
        ∂(Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) = lam k * e k t) :
    lam 0 = 1 ∧ (∀ k : ℕ, lam (k + 1) = 0) ∧
      (e 0 = ContinuousMap.const _ 1 ∨ e 0 = ContinuousMap.const _ (-1)) := by
  let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  have h1_int : (∫ _ : Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂μ) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_comap_subtype_Icc_univ zero_le_one,
      sub_zero]
  change ∑' k, lam k = ∫ _ : Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂μ at hlam_tsum
  rw [h1_int] at hlam_tsum
  have hlam0_pos : 0 < lam 0 := by
    by_contra! h0
    have hall0 : ∀ k, lam k = 0 := fun k ↦
      le_antisymm ((hlam_anti (Nat.zero_le k)).trans h0) (hlam_nn k)
    simp [hall0] at hlam_tsum
  set c : ℝ := ∫ s : Set.Icc (0 : ℝ) 1, e 0 s ∂μ
  have he0_const (t : Set.Icc (0 : ℝ) 1) : e 0 t = c / lam 0 := by
    have h1 := he_eigen 0 t
    simp only [one_mul] at h1
    exact (eq_div_iff hlam0_pos.ne').2 (by linarith)
  have hnorm0 : (c / lam 0) ^ 2 = 1 := by
    have h1 := he_orth 0 0
    simp only [↓reduceIte] at h1
    have hrew : (fun t : Set.Icc (0 : ℝ) 1 ↦ e 0 t * e 0 t) =
        fun _ ↦ (c / lam 0) ^ 2 := by
      ext t; rw [he0_const t, sq]
    rw [hrew, integral_const, smul_eq_mul, measureReal_comap_subtype_Icc_univ zero_le_one,
      sub_zero, one_mul] at h1
    exact h1
  have hc_eq : c = lam 0 * (c / lam 0) := (mul_div_cancel₀ c hlam0_pos.ne').symm
  have hlam0_eq : lam 0 = 1 := by
    have h1 : c = c / lam 0 := by
      have hrew : (fun s : Set.Icc (0 : ℝ) 1 ↦ e 0 s) = fun _ ↦ c / lam 0 := by
        ext s; exact he0_const s
      change ∫ s : Set.Icc (0 : ℝ) 1, e 0 s ∂μ = c / lam 0
      rw [hrew, integral_const, smul_eq_mul, measureReal_comap_subtype_Icc_univ zero_le_one,
        sub_zero, one_mul]
    have hne : c / lam 0 ≠ 0 := by intro h0; rw [h0] at hnorm0; norm_num at hnorm0
    have hmul : lam 0 * (c / lam 0) = 1 * (c / lam 0) := by linarith
    exact mul_right_cancel₀ hne hmul
  have htail_zero : ∀ k : ℕ, lam (k + 1) = 0 := by
    have hsplit := hlam_sum.tsum_eq_zero_add
    rw [hlam_tsum, hlam0_eq] at hsplit
    have hsum_tail : ∑' k : ℕ, lam (k + 1) = 0 := by linarith
    have htail_summ : Summable fun k : ℕ ↦ lam (k + 1) :=
      (summable_nat_add_iff 1).2 hlam_sum
    exact fun k ↦ le_antisymm
      ((htail_summ.le_tsum k fun m _ ↦ hlam_nn (m + 1)).trans_eq hsum_tail)
      (hlam_nn (k + 1))
  have he0_pm : e 0 = ContinuousMap.const _ 1 ∨ e 0 = ContinuousMap.const _ (-1) := by
    have hval_sq : (c / lam 0) ^ 2 - 1 ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 (by linear_combination hval_sq :
        (c / lam 0 - 1) * (c / lam 0 + 1) = 0) with h1 | h2
    · left; ext t; simp [he0_const t, sub_eq_zero.1 h1]
    · right; ext t; simp [he0_const t, eq_neg_of_add_eq_zero_left h2]
  exact ⟨hlam0_eq, htail_zero, he0_pm⟩

/-- **Negative witness on `Set.Icc (0 : ℝ) 1`**: the constant kernel `K ≡ -1` admits no
nonnegative Mercer expansion on `Set.Icc (0 : ℝ) 1`. -/
theorem not_exists_mercer_expansion_const_neg_one_Icc_zero_one :
    let K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ (-1)
    ¬ ∃ (lam : ℕ → ℝ) (e : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)),
      (∀ k, 0 ≤ lam k) ∧
      (∀ t s : Set.Icc (0 : ℝ) 1, HasSum (fun k ↦ lam k * e k t * e k s) (K (t, s))) := by
  rintro K ⟨lam, e, hlam_nn, hsum⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have h0 := (hsum t₀ t₀).nonneg fun k ↦ by
    have hrew : lam k * e k t₀ * e k t₀ = lam k * (e k t₀) ^ 2 := by ring
    rw [hrew]; exact mul_nonneg (hlam_nn k) (sq_nonneg _)
  simp [K] at h0
  linarith

/-- **Degenerate-interval sharpness witness on `Set.Icc a a`**: for `K ≡ 1` on `Set.Icc a a`,
neither a nonnegative Mercer expansion satisfying the trace identity nor a `μ`-orthonormal
sequence `e : ℕ → C(Set.Icc a a, ℝ)` exists. -/
theorem not_exists_mercer_expansion_Icc_self (a : ℝ) :
    let μ := Measure.comap (Subtype.val : Set.Icc a a → ℝ) volume
    let K : C(Set.Icc a a × Set.Icc a a, ℝ) := ContinuousMap.const _ 1
    (¬ ∃ (lam : ℕ → ℝ) (e : ℕ → C(Set.Icc a a, ℝ)),
      (∀ k, 0 ≤ lam k) ∧
      Summable lam ∧
      (∑' k, lam k = ∫ t : Set.Icc a a, K (t, t) ∂μ) ∧
      (∀ t s : Set.Icc a a, HasSum (fun k ↦ lam k * e k t * e k s) (K (t, s)))) ∧
    (¬ ∃ e : ℕ → C(Set.Icc a a, ℝ),
      ∀ j k, ∫ t : Set.Icc a a, e j t * e k t ∂μ = if j = k then 1 else 0) := by
  intro μ K
  have hμ0 : μ Set.univ = 0 := by
    rw [comap_subtypeVal_apply measurableSet_Icc, Subtype.coe_image_univ, Real.volume_Icc,
      sub_self, ENNReal.ofReal_zero]
  have hμ_zero : μ = 0 := Measure.measure_univ_eq_zero.1 hμ0
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, e, hlam_nn, hsumm, htrace, hsum⟩
    rw [hμ_zero, integral_zero_measure] at htrace
    have hall0 : ∀ k, lam k = 0 := fun k ↦
      le_antisymm ((hsumm.le_tsum k fun n _ ↦ hlam_nn n).trans_eq htrace) (hlam_nn k)
    let t₀ : Set.Icc a a := ⟨a, le_rfl, le_rfl⟩
    have h0 := (hsum t₀ t₀).tsum_eq
    simp [hall0, K] at h0
  · rintro ⟨e, horth⟩
    have h0 := horth 0 0
    rw [hμ_zero, integral_zero_measure] at h0
    simp at h0

end UnitIntervalExpansionWitnesses

end MeasureTheory
