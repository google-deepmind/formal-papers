module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Basic
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Law
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Moments

/-!
# Multi-Variable Laplace Transform Uniqueness and Squared-Gaussian Transforms

This module collects two foundational Laplace-transform results used in the Royen--Latała--Matlak
proof of the Gaussian correlation inequality:

1. **Multi-variable Laplace transform uniqueness on $[0, \infty)^\iota$**: two finite Borel
   measures supported almost everywhere on the nonnegative orthant $[0, \infty)^\iota$ agree
   whenever their Laplace transforms coincide at every nonnegative exponent vector
   $\lambda \in [0, \infty)^\iota$.
2. **Squared-Gaussian Laplace transform**: for any centered multivariate Gaussian distribution
   $\mathcal{N}(0, S)$ on $\mathbb{R}^\iota$ with positive-semidefinite covariance $S$ and any
   $\lambda \in [0, \infty)^\iota$,
   $$
     \int_{\mathbb{R}^\iota}
       \exp\!\left(-\sum_{i \in \iota} \lambda_i \frac{x_i^2}{2}\right)
       \mathrm{d}\mathcal{N}(0, S)(x)
     = \det\!\bigl(I + \mathrm{diag}(\lambda)\,S\bigr)^{-1/2}.
   $$

## Main declarations

- `ProbabilityTheory.eq_of_laplace_nonneg_orthant`: multi-variable Laplace uniqueness on
  $[0, \infty)^\iota$.
- `ProbabilityTheory.laplace_half_sq_multivariateGaussian`: Laplace transform of
  $(x_i^2 / 2)_{i \in \iota}$ under `multivariateGaussian 0 S`.

## References

* Volker Betz, Steffen Polzer, *A functional central limit theorem for Polaron path measures*,
  arXiv:2106.06447 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Multi-variable Laplace Transform Uniqueness on `[0, ∞)^ι` -/

section LaplaceUniqueness

private def expCubeMap (ι : Type*) (u : ι → ℝ) (i : ι) : unitInterval :=
  ⟨Real.exp (- max (u i) 0),
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩⟩

private lemma continuous_expCubeMap (ι : Type*) : Continuous (expCubeMap ι) := by
  refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
  fun_prop

private def monomialMap {ι : Type*} [Fintype ι] (k : ι → ℕ) : C(ι → unitInterval, ℝ) :=
  ⟨fun y ↦ ∏ i, (y i : ℝ) ^ k i, by fun_prop⟩

private def expMonomialSubalgebra (ι : Type*) [Fintype ι] :
    Subalgebra ℝ C(ι → unitInterval, ℝ) :=
  Algebra.adjoin ℝ (Set.range (monomialMap (ι := ι)))

private lemma submonoid_closure_monomialMap_subset (ι : Type*) [Fintype ι] :
    (Submonoid.closure (Set.range (monomialMap (ι := ι))) : Set C(ι → unitInterval, ℝ)) ⊆
      Set.range (monomialMap (ι := ι)) := by
  intro g hg
  refine Submonoid.closure_induction (fun _ h ↦ h) ?_ ?_ hg
  · refine ⟨0, ?_⟩
    ext y
    simp [monomialMap]
  · rintro _ _ _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    refine ⟨k₁ + k₂, ?_⟩
    ext y
    simp only [monomialMap, ContinuousMap.coe_mk, mul_apply, Pi.add_apply, pow_add,
      Finset.prod_mul_distrib]

private lemma separatesPoints_expMonomialSubalgebra (ι : Type*) [Fintype ι] :
    (expMonomialSubalgebra ι).SeparatesPoints := by
  intro y₁ y₂ hne
  have hex : ∃ i, y₁ i ≠ y₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  classical
  let k : ι → ℕ := fun j ↦ if j = i then 1 else 0
  have hprod : ∀ y : ι → unitInterval, monomialMap k y = (y i : ℝ) := fun y ↦ by
    simp only [monomialMap, ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single i]
    · simp [k]
    · intro j _ hji; simp [k, hji]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  refine ⟨monomialMap k, ⟨monomialMap k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩, ?_⟩
  rw [hprod, hprod]
  exact fun heq ↦ hi (Subtype.ext heq)

private lemma integrable_continuousMap_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (g : C(X, ℝ)) : Integrable g ν :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma eq_of_integral_prod_pow_unitInterval {ι : Type*} [Fintype ι]
    {ν₁ ν₂ : Measure (ι → unitInterval)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hmom : ∀ k : ι → ℕ,
      ∫ y, (∏ i, (y i : ℝ) ^ k i) ∂ν₁ = ∫ y, (∏ i, (y i : ℝ) ^ k i) ∂ν₂) :
    ν₁ = ν₂ := by
  have hA_eq : ∀ g ∈ expMonomialSubalgebra ι, ∫ y, g y ∂ν₁ = ∫ y, g y ∂ν₂ := by
    intro g hg
    change g ∈ (expMonomialSubalgebra ι).toSubmodule at hg
    rw [expMonomialSubalgebra, Algebra.adjoin_eq_span] at hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · intro h hh
      rcases submonoid_closure_monomialMap_subset ι hh with ⟨k, rfl⟩
      exact hmom k
    · simp
    · intro g₁ g₂ _ _ ih₁ ih₂
      simp only [add_apply]
      rw [integral_add (integrable_continuousMap_compact ν₁ g₁)
          (integrable_continuousMap_compact ν₁ g₂),
        integral_add (integrable_continuousMap_compact ν₂ g₁)
          (integrable_continuousMap_compact ν₂ g₂),
        ih₁, ih₂]
    · intro c g₀ _ ih
      simp only [smul_apply, smul_eq_mul, integral_const_mul, ih]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  by_contra hne
  set δ := |∫ y, f y ∂ν₁ - ∫ y, f y ∂ν₂| with hδ_def
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  set C := ν₁.real Set.univ + ν₂.real Set.univ + 1
  have hC : 0 < C := by positivity
  obtain ⟨⟨g, hgA⟩, hg_approx⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (expMonomialSubalgebra ι) (separatesPoints_expMonomialSubalgebra ι) f f.continuous
      (δ / (2 * C)) (div_pos hδ (by positivity))
  have hdiff₁ : |∫ y, g y ∂ν₁ - ∫ y, f y ∂ν₁| ≤ (δ / (2 * C)) * ν₁.real Set.univ := by
    rw [← integral_sub (integrable_continuousMap_compact ν₁ g) (f.integrable (μ := ν₁)),
      ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const
      (.of_forall fun y ↦ (hg_approx y).le)).trans_eq (by ring)
  have hdiff₂ : |∫ y, f y ∂ν₂ - ∫ y, g y ∂ν₂| ≤ (δ / (2 * C)) * ν₂.real Set.univ := by
    rw [← integral_sub (f.integrable (μ := ν₂)) (integrable_continuousMap_compact ν₂ g),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := δ / (2 * C))
      (.of_forall fun y ↦ ?_)).trans_eq (by ring)
    rw [norm_sub_rev]
    exact (hg_approx y).le
  have htri : δ ≤ |∫ y, g y ∂ν₁ - ∫ y, f y ∂ν₁| + |∫ y, f y ∂ν₂ - ∫ y, g y ∂ν₂| := by
    have heq := hA_eq g hgA
    have hsub : ∫ y, f y ∂ν₁ - ∫ y, f y ∂ν₂ =
        (∫ y, f y ∂ν₁ - ∫ y, g y ∂ν₁) + (∫ y, g y ∂ν₂ - ∫ y, f y ∂ν₂) := by linarith
    rw [hδ_def, hsub]
    calc
      |(∫ y, f y ∂ν₁ - ∫ y, g y ∂ν₁) + (∫ y, g y ∂ν₂ - ∫ y, f y ∂ν₂)|
          ≤ |∫ y, f y ∂ν₁ - ∫ y, g y ∂ν₁| + |∫ y, g y ∂ν₂ - ∫ y, f y ∂ν₂| := abs_add_le _ _
      _ = |∫ y, g y ∂ν₁ - ∫ y, f y ∂ν₁| + |∫ y, f y ∂ν₂ - ∫ y, g y ∂ν₂| := by
          rw [abs_sub_comm, abs_sub_comm (∫ y, g y ∂ν₂)]
  have hsum : (δ / (2 * C)) * ν₁.real Set.univ + (δ / (2 * C)) * ν₂.real Set.univ < δ := by
    have hlt : ν₁.real Set.univ + ν₂.real Set.univ < 2 * C := by
      have hnn₁ : 0 ≤ ν₁.real Set.univ := measureReal_nonneg
      have hnn₂ : 0 ≤ ν₂.real Set.univ := measureReal_nonneg
      linarith [show C = ν₁.real Set.univ + ν₂.real Set.univ + 1 from rfl]
    calc
      (δ / (2 * C)) * ν₁.real Set.univ + (δ / (2 * C)) * ν₂.real Set.univ
          = (δ / (2 * C)) * (ν₁.real Set.univ + ν₂.real Set.univ) := by ring
      _ < (δ / (2 * C)) * (2 * C) := mul_lt_mul_of_pos_left hlt (div_pos hδ (by positivity))
      _ = δ := div_mul_cancel₀ δ (by positivity)
  linarith

private lemma measure_inter_eq_self_of_compl_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (A Orth : Set α) (hnull : μ Orthᶜ = 0) :
    μ A = μ (A ∩ Orth) := by
  have hunion : A = (A ∩ Orth) ∪ (A ∩ Orthᶜ) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  conv_lhs => rw [hunion]
  refine le_antisymm ?_ (measure_mono subset_union_left)
  calc
    μ ((A ∩ Orth) ∪ (A ∩ Orthᶜ)) ≤ μ (A ∩ Orth) + μ (A ∩ Orthᶜ) := measure_union_le _ _
    _ ≤ μ (A ∩ Orth) + μ Orthᶜ := add_le_add_right (measure_mono inter_subset_right) _
    _ = μ (A ∩ Orth) := by rw [hnull, add_zero]

/-- **Multi-variable Laplace transform uniqueness on `[0, ∞)^ι`**: two finite Borel measures
carried almost everywhere on the nonnegative orthant `[0, ∞)^ι` are equal if their Laplace
transforms agree at all nonnegative exponent vectors `lam : ι → ℝ`. -/
theorem eq_of_laplace_nonneg_orthant {ι : Type*} [Fintype ι]
    {μ₁ μ₂ : Measure (ι → ℝ)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hsupp₁ : ∀ᵐ u ∂μ₁, ∀ i, 0 ≤ u i) (hsupp₂ : ∀ᵐ u ∂μ₂, ∀ i, 0 ≤ u i)
    (hlap : ∀ lam : ι → ℝ, (∀ i, 0 ≤ lam i) →
      ∫ u, Real.exp (- ∑ i, lam i * u i) ∂μ₁ = ∫ u, Real.exp (- ∑ i, lam i * u i) ∂μ₂) :
    μ₁ = μ₂ := by
  have hmap_eq : μ₁.map (expCubeMap ι) = μ₂.map (expCubeMap ι) := by
    have hmeas : Measurable (expCubeMap ι) := (continuous_expCubeMap ι).measurable
    apply eq_of_integral_prod_pow_unitInterval
    intro k
    have hcont_k : Continuous (fun y : ι → unitInterval ↦ ∏ i, (y i : ℝ) ^ k i) :=
      (monomialMap k).continuous
    rw [integral_map hmeas.aemeasurable hcont_k.aestronglyMeasurable,
      integral_map hmeas.aemeasurable hcont_k.aestronglyMeasurable]
    have hcongr : ∀ (ν : Measure (ι → ℝ)), (∀ᵐ u ∂ν, ∀ i, 0 ≤ u i) →
        ∫ u, (∏ i, (expCubeMap ι u i : ℝ) ^ k i) ∂ν =
          ∫ u, Real.exp (- ∑ i, (k i : ℝ) * u i) ∂ν := fun ν hsupp ↦ by
      refine integral_congr_ae ?_
      filter_upwards [hsupp] with u hu
      simp only [expCubeMap, max_eq_left (hu _)]
      simp_rw [← Real.exp_natCast_mul, ← Real.exp_sum, mul_neg, Finset.sum_neg_distrib]
    rw [hcongr μ₁ hsupp₁, hcongr μ₂ hsupp₂]
    exact hlap (fun i ↦ (k i : ℝ)) fun i ↦ Nat.cast_nonneg _
  ext B hB
  let Orth : Set (ι → ℝ) := {u | ∀ i, 0 ≤ u i}
  have hOrth_meas : MeasurableSet Orth := by
    have : Orth = ⋂ i, {u : ι → ℝ | 0 ≤ u i} := by ext u; simp [Orth]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  let invMap : (ι → unitInterval) → (ι → ℝ) := fun y i ↦ - Real.log (y i : ℝ)
  have hinv_meas : Measurable invMap :=
    measurable_pi_iff.mpr fun i ↦
      (Real.measurable_log.comp (measurable_subtypeVal.comp (measurable_pi_apply i))).neg
  let Cset : Set (ι → unitInterval) :=
    {y | ∀ i, (0 : ℝ) < (y i : ℝ)} ∩ invMap ⁻¹' (B ∩ Orth)
  have hCset_meas : MeasurableSet Cset := by
    refine MeasurableSet.inter ?_ (hinv_meas (hB.inter hOrth_meas))
    have : {y : ι → unitInterval | ∀ i, (0 : ℝ) < (y i : ℝ)} =
        ⋂ i, {y : ι → unitInterval | (0 : ℝ) < (y i : ℝ)} := by ext y; simp
    rw [this]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt measurable_const (measurable_subtypeVal.comp (measurable_pi_apply i))
  have hpre : ∀ u ∈ Orth, (expCubeMap ι u ∈ Cset ↔ u ∈ B) := by
    intro u hu
    simp only [Cset, mem_inter_iff, mem_ofPred_eq, mem_preimage, invMap, expCubeMap,
      max_eq_left (hu _), Real.log_exp, neg_neg]
    exact ⟨fun h ↦ h.2.1, fun huB ↦ ⟨fun _ ↦ Real.exp_pos _, huB, hu⟩⟩
  have hmeas_eq : ∀ (ν : Measure (ι → ℝ)), (∀ᵐ u ∂ν, ∀ i, 0 ≤ u i) →
      ν B = (ν.map (expCubeMap ι)) Cset := fun ν hsupp ↦ by
    have hnull : ν Orthᶜ = 0 := by rw [ae_iff] at hsupp; exact hsupp
    rw [Measure.map_apply (continuous_expCubeMap ι).measurable hCset_meas,
      measure_inter_eq_self_of_compl_null B Orth hnull,
      measure_inter_eq_self_of_compl_null (expCubeMap ι ⁻¹' Cset) Orth hnull]
    congr 1
    ext u
    simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨huB, huO⟩ ↦ ⟨(hpre u huO).mpr huB, huO⟩,
      fun ⟨huC, huO⟩ ↦ ⟨(hpre u huO).mp huC, huO⟩⟩
  rw [hmeas_eq μ₁ hsupp₁, hmeas_eq μ₂ hsupp₂, hmap_eq]

end LaplaceUniqueness

/-! ### Squared-Gaussian Laplace Transform -/

section SquaredGaussianLaplace

/-- The Laplace transform of the coordinatewise half-squares `(x i ^ 2 / 2)` under a centered
multivariate Gaussian `multivariateGaussian 0 S` (with `S.PosSemidef`) at any nonnegative
`lam : ι → ℝ` equals `(1 + Matrix.diagonal lam * S).det ^ (-1 / 2 : ℝ)`. -/
theorem laplace_half_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ∫ x, Real.exp (- ∑ i, lam i * (x i ^ 2 / 2)) ∂(multivariateGaussian 0 S) =
      (1 + Matrix.diagonal lam * S).det ^ (-1 / 2 : ℝ) := by
  let Θ : Matrix ι ι ℝ := Matrix.diagonal lam
  have hΘ : Θ.IsHermitian := Matrix.isHermitian_diagonal lam
  have hΘ_psd : Θ.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hΘ fun v ↦ ?_
    simp only [Θ, Matrix.mulVec_diagonal, dotProduct, star_trivial]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have : v i * (lam i * v i) = lam i * v i ^ 2 := by ring
    rw [this]
    exact mul_nonneg (hlam i) (sq_nonneg _)
  have hsand_psd : (CFC.sqrt S * Θ * CFC.sqrt S).PosSemidef := by
    have hsqrt_herm : (CFC.sqrt S).conjTranspose = CFC.sqrt S :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
    have h := hΘ_psd.mul_mul_conjTranspose_same (CFC.sqrt S)
    rwa [hsqrt_herm] at h
  have hpen_pd : (1 - (2 * (-1 / 2 : ℝ)) • (CFC.sqrt S * Θ * CFC.sqrt S)).PosDef := by
    have heq : 1 - (2 * (-1 / 2 : ℝ)) • (CFC.sqrt S * Θ * CFC.sqrt S) =
        1 + CFC.sqrt S * Θ * CFC.sqrt S := by
      ext i j; simp; ring
    rw [heq]
    exact Matrix.PosDef.one.add_posSemidef hsand_psd
  have hmgf := TauCeti.Probability.mgf_inner_toEuclideanLin_multivariateGaussian
    (t := (-1 / 2 : ℝ)) hS hΘ hpen_pd
  have hpen_eq : 1 - (2 * (-1 / 2 : ℝ)) • (Θ * S) = 1 + Matrix.diagonal lam * S := by
    ext i j; simp [Θ]; ring
  rw [hpen_eq] at hmgf
  rw [← hmgf, mgf]
  refine integral_congr_ae (.of_forall fun x ↦ congrArg Real.exp ?_)
  have hquad : ⟪x, Θ.toEuclideanLin x⟫ = ∑ i, lam i * x i ^ 2 := by
    simp only [Θ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have happly : ((Matrix.diagonal lam).toEuclideanLin x).ofLp i = lam i * x.ofLp i := by
      rw [Matrix.ofLp_toLpLin, Matrix.mulVec_diagonal]
    rw [happly]
    ring
  rw [hquad, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end SquaredGaussianLaplace

end ProbabilityTheory
