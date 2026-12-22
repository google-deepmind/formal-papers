module

public import PaperLib.Probability.PointProcess.MercerFredholm
public import PaperLib.Probability.PointProcess.VaguePointLaw

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.UrysohnsLemma

/-!
# Soshnikov Construction of Determinantal Point Processes

This module proves Soshnikov's determinantal point process existence and uniqueness theorem on a
proper metric Borel measure space `(X, μ)` for any locally continuous Hermitian
positive-semidefinite contraction kernel `K : X → X → ℂ` under standard Lean axioms.

The construction exhausts `X` by compact sets `B m`, extracts finite-rank Mercer spectral
approximations with `L¹(μ)` diagonal error `< 2⁻ᵐ`, establishes `μ`-almost-everywhere and product
almost-everywhere kernel convergence via a Borel–Cantelli summability argument, extracts a vaguely
convergent subsequence of the corresponding finite-rank Bernoulli-mixture determinantal laws, and
verifies almost-sure integer-valuedness, simplicity, exponential moments, the compactly supported
Laplace functional identity, full probability generating functional (PGF) extension, and uniqueness.

## Main declarations

* `PaperLib.ProbabilityTheory.soshnikov_determinantal_point_process_existence_proof`
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped BigOperators CompactlySupported ENNReal Matrix NNReal Topology

universe u

namespace PaperLib.ProbabilityTheory

/-! ### 1. Elementary spectral, integrability, and bridge helpers -/

section Helpers

private lemma cs_finset_sum_norm_le_sc {ι : Type*} {lam : ι → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (a b : ι → ℂ) (F : Finset ι) :
    ∑ i ∈ F, ‖(lam i : ℂ) * a i * starRingEnd ℂ (b i)‖ ≤
      Real.sqrt (∑ i ∈ F, lam i * ‖a i‖ ^ 2) * Real.sqrt (∑ i ∈ F, lam i * ‖b i‖ ^ 2) := by
  have hterm (i : ι) : ‖(lam i : ℂ) * a i * starRingEnd ℂ (b i)‖ =
      (Real.sqrt (lam i) * ‖a i‖) * (Real.sqrt (lam i) * ‖b i‖) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos i).le,
      RCLike.norm_conj]
    nth_rw 1 [← Real.mul_self_sqrt (hlam_pos i).le]; ring
  simp_rw [hterm]
  have hsq (c : ι → ℂ) : ∑ i ∈ F, (Real.sqrt (lam i) * ‖c i‖) ^ 2 = ∑ i ∈ F, lam i * ‖c i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hlam_pos i).le]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F (fun i ↦ Real.sqrt (lam i) * ‖a i‖)
    (fun i ↦ Real.sqrt (lam i) * ‖b i‖)
  rw [hsq a, hsq b] at hcs
  calc ∑ i ∈ F, (Real.sqrt (lam i) * ‖a i‖) * (Real.sqrt (lam i) * ‖b i‖)
      = Real.sqrt ((∑ i ∈ F, (Real.sqrt (lam i) * ‖a i‖) * (Real.sqrt (lam i) * ‖b i‖)) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ by positivity)).symm
    _ ≤ Real.sqrt ((∑ i ∈ F, lam i * ‖a i‖ ^ 2) * ∑ i ∈ F, lam i * ‖b i‖ ^ 2) :=
        Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ i ∈ F, lam i * ‖a i‖ ^ 2) * Real.sqrt (∑ i ∈ F, lam i * ‖b i‖ ^ 2) :=
        Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)) _

private lemma norm_sub_finset_sum_le_sqrt_tail {ι : Type*} {lam : ι → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) {a b : ι → ℂ} {sa sb : ℝ} {L : ℂ} (F : Finset ι)
    (ha : HasSum (fun i ↦ lam i * ‖a i‖ ^ 2) sa)
    (hb : HasSum (fun i ↦ lam i * ‖b i‖ ^ 2) sb)
    (hab : HasSum (fun i ↦ (lam i : ℂ) * a i * starRingEnd ℂ (b i)) L) :
    ‖L - ∑ i ∈ F, (lam i : ℂ) * a i * starRingEnd ℂ (b i)‖ ≤
      Real.sqrt (sa - ∑ i ∈ F, lam i * ‖a i‖ ^ 2) *
        Real.sqrt (sb - ∑ i ∈ F, lam i * ‖b i‖ ^ 2) := by
  classical
  have hlim : Tendsto (fun G : Finset ι ↦
      ‖(∑ i ∈ G, (lam i : ℂ) * a i * starRingEnd ℂ (b i)) -
        ∑ i ∈ F, (lam i : ℂ) * a i * starRingEnd ℂ (b i)‖) atTop
      (𝓝 ‖L - ∑ i ∈ F, (lam i : ℂ) * a i * starRingEnd ℂ (b i)‖) :=
    (Tendsto.sub hab tendsto_const_nhds).norm
  refine le_of_tendsto hlim (eventually_atTop.mpr ⟨F, fun G hFG ↦ ?_⟩)
  have hsub_eq : (∑ i ∈ G, (lam i : ℂ) * a i * starRingEnd ℂ (b i)) -
      ∑ i ∈ F, (lam i : ℂ) * a i * starRingEnd ℂ (b i) =
      ∑ i ∈ G \ F, (lam i : ℂ) * a i * starRingEnd ℂ (b i) :=
    sub_eq_iff_eq_add.mpr (Finset.sum_sdiff hFG).symm
  have htail_le {c : ι → ℂ} {sc : ℝ} (hc : HasSum (fun i ↦ lam i * ‖c i‖ ^ 2) sc) :
      ∑ i ∈ G \ F, lam i * ‖c i‖ ^ 2 ≤ sc - ∑ i ∈ F, lam i * ‖c i‖ ^ 2 := by
    have hsplit : ∑ i ∈ G \ F, lam i * ‖c i‖ ^ 2 + ∑ i ∈ F, lam i * ‖c i‖ ^ 2 =
        ∑ i ∈ G, lam i * ‖c i‖ ^ 2 := Finset.sum_sdiff hFG
    have hle : ∑ i ∈ G, lam i * ‖c i‖ ^ 2 ≤ sc := by
      rw [← hc.tsum_eq]
      exact hc.summable.sum_le_tsum G fun i _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)
    linarith
  rw [hsub_eq]
  exact (norm_sum_le _ _).trans <|
    (cs_finset_sum_norm_le_sc hlam_pos a b (G \ F)).trans <|
      mul_le_mul (Real.sqrt_le_sqrt (htail_le ha)) (Real.sqrt_le_sqrt (htail_le hb))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private lemma integrableOn_re_diag_of_isCompact
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {B : Set X} (hB : IsCompact B) :
    IntegrableOn (fun x ↦ (K x x).re) B μ := by
  have hK_meas : Measurable (fun x ↦ (K x x).re) :=
    Complex.continuous_re.measurable.comp
      ((isMercerContractionKernel_iff.mp hK).1.comp (measurable_id.prodMk measurable_id))
  have hK_cont : ContinuousOn (fun x ↦ (K x x).re) μ.support :=
    Complex.continuous_re.comp_continuousOn <|
      (isMercerContractionKernel_iff.mp hK).2.1.comp
        (continuous_id.prodMk continuous_id).continuousOn fun x hx ↦ ⟨hx, hx⟩
  let S : Set X := B ∩ μ.support
  have hS_comp : IsCompact S := hB.inter_right Measure.isClosed_support
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ S, ‖(K x x).re‖ ≤ M := by
    by_cases hne : S.Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hS_comp.exists_isMaxOn hne
        (continuous_norm.comp_continuousOn (hK_cont.mono Set.inter_subset_right))
      exact ⟨‖(K x₀ x₀).re‖, fun x hx ↦ hx₀ hx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun x hx ↦ by simp [hne] at hx⟩
  have hfin : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using hB.measure_lt_top⟩
  refine Integrable.of_bound hK_meas.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem hB.isClosed.measurableSet,
    ae_restrict_of_ae (ae_iff.mpr μ.measure_compl_support)] with x hxB hxS
  exact hM x ⟨hxB, hxS⟩

private lemma integrable_indicator_re_diag_of_isCompact
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {B : Set X} (hB : IsCompact B) :
    Integrable (fun x ↦ B.indicator (1 : X → ℝ) x * (K x x).re) μ := by
  rw [show (fun x ↦ B.indicator (1 : X → ℝ) x * (K x x).re) =
      B.indicator (fun x ↦ (K x x).re) by
    funext x; by_cases hx : x ∈ B <;> simp [hx]]
  exact (integrableOn_re_diag_of_isCompact hK hB).integrable_indicator hB.isClosed.measurableSet

private lemma exp_neg_integral_eq_pgf_of_simple
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {η : LocallyFiniteMeasure X} (hint : (η : Measure X).IsIntegerValued)
    (hsim : ∀ x : X, (η : Measure X) {x} ≤ 1) (f : C_c(X, ℝ))
    {hbdd : Bornology.IsBounded (Function.support fun x ↦ 1 - Real.exp (-f x))} :
    Real.exp (- ∫ x, f x ∂(η : Measure X)) =
      ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset,
        (1 - (1 - Real.exp (-f x))) := by
  classical
  let g (x : X) : ℝ := 1 - Real.exp (-f x)
  set ω := PointConfig.ofMeasure (η : Measure X)
  have hto : ω.toMeasure = (η : Measure X) := PointConfig.toMeasure_ofMeasure hint hsim
  have hts : Bornology.IsBounded (tsupport (f : X → ℝ)) := f.hasCompactSupport.isBounded
  have hf_int : Integrable (fun x ↦ f x) ω.toMeasure := by rw [hto]; exact f.integrable
  rw [← hto, ω.integral_toMeasure (f := fun x ↦ f x) f.continuous.measurable hf_int]
  have hfin := ω.finite_inter hts
  have hsum : ∑' x : ω.pts, f x.val = ∑ x ∈ hfin.toFinset, f x := by
    rw [tsum_eq_sum (s := hfin.toFinset.preimage Subtype.val Subtype.val_injective.injOn)
      fun ⟨x, hx⟩ hnot ↦ by
        by_contra hfx
        exact hnot (Finset.mem_preimage.mpr ((Set.Finite.mem_toFinset _).mpr
          ⟨hx, subset_tsupport _ hfx⟩))]
    refine Finset.sum_nbij (fun x : ω.pts ↦ x.val) (fun x hx ↦ Finset.mem_preimage.mp hx)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    exact ⟨⟨x, ((Set.Finite.mem_toFinset _).mp hx).1⟩, Finset.mem_preimage.mpr hx, rfl⟩
  rw [hsum, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hsub : (ω.finite_inter hbdd).toFinset ⊆ hfin.toFinset := fun x hx ↦ by
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact ⟨hx.1, subset_tsupport f fun hfx0 ↦ hx.2 (by simp [hfx0])⟩
  rw [Finset.prod_subset hsub]
  · exact Finset.prod_congr rfl fun x _ ↦ by ring
  · intro x hx hnx
    have hgx : 1 - Real.exp (-f x) = 0 := by
      by_contra hne
      exact hnx ((Set.Finite.mem_toFinset _).mpr ⟨((Set.Finite.mem_toFinset _).mp hx).1, hne⟩)
    rw [hgx, sub_zero]

end Helpers

/-! ### 2. Finite-rank Mercer approximation on a compact set -/

section FiniteRankApprox

private lemma exists_finiteRank_mercer_approx
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {B : Set X} (hB : IsCompact B)
    {ε : ℝ} (hε : 0 < ε) :
    let φ : X → ℝ := B.indicator (1 : X → ℝ)
    ∃ (P : ProbabilityMeasure (LocallyFiniteMeasure X)) (K_F : X → X → ℂ) (diag : X → ℝ),
      Measurable (Function.uncurry K_F) ∧
      Measurable diag ∧
      (∀ x, 0 ≤ diag x) ∧
      (∀ x, K_F x x = (diag x : ℂ)) ∧
      (∀ u v, ‖K_F u v‖ ≤ Real.sqrt (diag u) * Real.sqrt (diag v)) ∧
      (∀ᵐ x ∂μ, diag x ≤ φ x * (K x x).re) ∧
      Integrable (fun x ↦ φ x * (K x x).re - diag x) μ ∧
      (∫ x, (φ x * (K x x).re - diag x) ∂μ < ε) ∧
      (∀ᵐ u ∂μ, ∀ᵐ v ∂μ,
        ‖(Real.sqrt (φ u) : ℂ) * K u v * (Real.sqrt (φ v) : ℂ) - K_F u v‖ ≤
          Real.sqrt (φ u * (K u u).re - diag u) * Real.sqrt (φ v * (K v v).re - diag v)) ∧
      ((P : Measure (LocallyFiniteMeasure X))
        {η : LocallyFiniteMeasure X | (η : Measure X).IsIntegerValued}ᶜ = 0) ∧
      (∀ A : Set X, MeasurableSet A → Bornology.IsBounded A →
        ∫⁻ η : LocallyFiniteMeasure X, (η : Measure X) A
          ∂(P : Measure (LocallyFiniteMeasure X)) =
          ENNReal.ofReal (∫ x in A, diag x ∂μ)) ∧
      (∀ U : Set X, MeasurableSet U → Bornology.IsBounded U →
        (P : Measure (LocallyFiniteMeasure X))
          {η : LocallyFiniteMeasure X | 1 < (η : Measure X) U} ≤
          ENNReal.ofReal ((1 / 2 : ℝ) *
            ∫ p in U ×ˢ U, (K_F p.1 p.1 * K_F p.2 p.2 - K_F p.1 p.2 * K_F p.2 p.1).re
              ∂(μ.prod μ))) ∧
      (∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
        ∫⁻ η : LocallyFiniteMeasure X, ENNReal.ofReal (Real.exp (∫ x, f x ∂(η : Measure X)))
          ∂(P : Measure (LocallyFiniteMeasure X)) ≤
          ENNReal.ofReal (Real.exp (∫ x, (Real.exp (f x) - 1) * diag x ∂μ))) ∧
      (∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
        ((∫ η : LocallyFiniteMeasure X, Real.exp (- ∫ x, f x ∂(η : Measure X))
          ∂(P : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
          measureFredholmDetC μ (fun u v ↦ ((1 - Real.exp (-f u)) : ℂ) * K_F u v)) := by
  classical
  intro φ
  have hφ_meas : Measurable φ := measurable_const.indicator hB.isClosed.measurableSet
  have hφ_nn (x : X) : 0 ≤ φ x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hφ_le1 (x : X) : φ x ≤ 1 := by
    dsimp only [φ]; by_cases hx : x ∈ B <;> simp [hx]
  have hφ_int : Integrable (fun x ↦ φ x * (K x x).re) μ :=
    integrable_indicator_re_diag_of_isCompact hK hB
  obtain ⟨ι, hcnt, lam, e, hlam_pos, hlam_le, hlam_sum, he_meas, he_L2, _, hortho, _,
    hdiag_sum, hker_sum⟩ :=
    exists_mercer_eigenexpansion μ hK hφ_meas hφ_nn ⟨1, hφ_le1⟩ hφ_int
  have _ : Countable ι := hcnt
  have hS_norm : ‖l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))‖ ≤ 1 :=
    norm_l2BoundedRealMul_le μ zero_le_one fun x ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]; exact hφ_le1 x
  have hlam_unit (i : ι) : 0 ≤ lam i ∧ lam i ≤ 1 := by
    refine ⟨(hlam_pos i).le, (hlam_le i).trans ?_⟩
    calc ‖l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x)) ∘L mercerKernelOp hK ∘L
            l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))‖
        ≤ ‖l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))‖ *
            ‖mercerKernelOp hK ∘L l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))‖ *
            (‖mercerKernelOp hK‖ * ‖l2BoundedRealMul μ (fun x ↦ Real.sqrt (φ x))‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 1 * (1 * 1) := mul_le_mul hS_norm
          (mul_le_mul (norm_mercerKernelOp_le_one hK) hS_norm (norm_nonneg _) zero_le_one)
          (by positivity) zero_le_one
      _ = 1 := by norm_num
  have he_sq_int (i : ι) : Integrable (fun x ↦ ‖e i x‖ ^ 2) μ := (he_L2 i).norm.integrable_sq
  have he_sq_eq1 (i : ι) : ∫ x, ‖e i x‖ ^ 2 ∂μ = 1 := by
    apply Complex.ofReal_injective
    refine (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun x ↦ ‖e i x‖ ^ 2)).symm.trans ?_
    rw [Complex.ofReal_one]
    have h1 := hortho i i
    simp only [↓reduceIte] at h1
    rw [← h1]; congr 1; funext x
    change ((‖e i x‖ ^ 2 : ℝ) : ℂ) = _
    rw [Complex.ofReal_pow, mul_comm, Complex.mul_conj']
  have htrace_eq : ∫ x, φ x * (K x x).re ∂μ = ∑' i, lam i := by
    have hφK_nn : ∀ᵐ x ∂μ, 0 ≤ φ x * (K x x).re :=
      (ae_iff.mpr μ.measure_compl_support).mono fun x hx ↦
        mul_nonneg (hφ_nn x) (hK.re_diag_nonneg hx)
    have htsum_ae : (fun x ↦ ENNReal.ofReal (φ x * (K x x).re)) =ᵐ[μ]
        fun x ↦ ∑' i, ENNReal.ofReal (lam i * ‖e i x‖ ^ 2) :=
      hdiag_sum.mono fun x hx ↦ by
        dsimp only
        rw [← hx.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
          (fun i ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)) hx.summable]
    have h1 : ENNReal.ofReal (∫ x, φ x * (K x x).re ∂μ) = ENNReal.ofReal (∑' i, lam i) := by
      rw [ofReal_integral_eq_lintegral_ofReal hφ_int hφK_nn, lintegral_congr_ae htsum_ae,
        lintegral_tsum (f := fun i x ↦ ENNReal.ofReal (lam i * ‖e i x‖ ^ 2))
          fun i ↦ (ENNReal.measurable_ofReal.comp
            (((he_meas i).norm.pow_const 2).const_mul (lam i))).aemeasurable]
      have hterm (i : ι) : ∫⁻ x, ENNReal.ofReal (lam i * ‖e i x‖ ^ 2) ∂μ =
          ENNReal.ofReal (lam i) := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((he_sq_int i).const_mul (lam i))
            (Eventually.of_forall fun _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)),
          integral_const_mul, he_sq_eq1 i, mul_one]
      simp_rw [hterm]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (hlam_pos i).le) hlam_sum).symm
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hφK_nn)
      (tsum_nonneg fun i ↦ (hlam_pos i).le)).mp h1
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hlam_sum.hasSum ε hε
  have hF_err : (∑' i, lam i) - ∑ i ∈ F, lam i < ε := by
    have hdist := hF F le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact (le_abs_self _).trans_lt hdist
  let K_F (u v : X) : ℂ := ∑ i ∈ F, (lam i : ℂ) * e i u * starRingEnd ℂ (e i v)
  let diag (x : X) : ℝ := ∑ i ∈ F, lam i * ‖e i x‖ ^ 2
  have hP_prob : IsProbabilityMeasure (finiteRankMercerDppLaw μ F lam e) :=
    isProbabilityMeasure_finiteRankMercerDppLaw F (fun i _ ↦ hlam_unit i)
      (fun i _ ↦ he_L2 i) (fun i _ j _ ↦ hortho i j)
  let P : ProbabilityMeasure (LocallyFiniteMeasure X) :=
    ⟨finiteRankMercerDppLaw μ F lam e, hP_prob⟩
  have hdiag_int : Integrable diag μ :=
    integrable_finsetSum F fun i _ ↦ (he_sq_int i).const_mul (lam i)
  have hdiag_int_eq : ∫ x, diag x ∂μ = ∑ i ∈ F, lam i := by
    dsimp only [diag]
    rw [integral_finsetSum F fun i _ ↦ (he_sq_int i).const_mul (lam i)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, he_sq_eq1 i, mul_one]
  refine ⟨P, K_F, diag, ?_, ?_, ?_, ?_, ?_, ?_, hφ_int.sub hdiag_int, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.measurable_sum F fun i _ ↦
      (measurable_const.mul ((he_meas i).comp measurable_fst)).mul
        (Complex.conjCLE.continuous.measurable.comp ((he_meas i).comp measurable_snd))
  · exact Finset.measurable_sum F fun i _ ↦ measurable_const.mul ((he_meas i).norm.pow_const 2)
  · exact fun x ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)
  · intro x; dsimp only [K_F, diag]; rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Complex.ofReal_mul, mul_assoc, Complex.mul_conj', Complex.ofReal_pow]
  · intro u v
    exact (norm_sum_le _ _).trans
      (cs_finset_sum_norm_le_sc hlam_pos (fun i ↦ e i u) (fun i ↦ e i v) F)
  · filter_upwards [hdiag_sum] with x hx
    rw [← hx.tsum_eq]
    exact hx.summable.sum_le_tsum F fun i _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _)
  · rw [integral_sub hφ_int hdiag_int, htrace_eq, hdiag_int_eq]; exact hF_err
  · filter_upwards [hdiag_sum, hker_sum] with u hu hku
    filter_upwards [hdiag_sum, hku] with v hv hkuv
    exact norm_sub_finset_sum_le_sqrt_tail hlam_pos F hu hv hkuv
  · have h0 := finiteRankMercerDppLaw_simple_and_supported (μ := μ) F (lam := lam) (e := e)
      (B := Set.univ) MeasurableSet.univ (fun _ _ _ h ↦ False.elim (h trivial))
    have hsub : {η : LocallyFiniteMeasure X | (η : Measure X).IsIntegerValued}ᶜ ⊆
        {η : LocallyFiniteMeasure X |
          (η : Measure X).IsIntegerValued ∧ (∀ x : X, (η : Measure X) {x} ≤ 1) ∧
            (η : Measure X) Set.univᶜ = 0}ᶜ := fun _ hη ⟨h1, _, _⟩ ↦ hη h1
    exact measure_mono_null hsub h0
  · exact fun A hAm hAb ↦ lintegral_measure_eq_finiteRankMercerDppLaw F (fun i _ ↦ hlam_unit i)
      (fun i _ ↦ he_meas i) (fun i _ ↦ he_L2 i) (fun i _ j _ ↦ hortho i j) hAm hAb
  · exact fun U hUm hUb ↦ measure_one_lt_le_second_factorial_finiteRankMercerDppLaw F
      (fun i _ ↦ hlam_unit i) (fun i _ ↦ he_meas i) (fun i _ ↦ he_L2 i)
      (fun i _ j _ ↦ hortho i j) hUm hUb
  · exact fun f hf ↦ lintegral_exp_integral_le_finiteRankMercerDppLaw F (fun i _ ↦ hlam_unit i)
      (fun i _ ↦ he_meas i) (fun i _ ↦ he_L2 i) (fun i _ j _ ↦ hortho i j) f hf
  · intro f hf
    let g (x : X) : ℝ := 1 - Real.exp (-f x)
    have hg_meas : Measurable g :=
      measurable_const.sub (Real.continuous_exp.measurable.comp f.continuous.measurable.neg)
    have hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C := ⟨1, fun x ↦ by
      have hle : Real.exp (-f x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x))
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [Real.exp_pos (-f x)]⟩
    have hbdd : Bornology.IsBounded (Function.support g) :=
      f.hasCompactSupport.isBounded.subset fun x hx ↦
        subset_tsupport f fun hfx0 ↦ hx (by dsimp [g]; simp [hfx0])
    have hsimp : ∀ᵐ η : LocallyFiniteMeasure X ∂(P : Measure (LocallyFiniteMeasure X)),
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1 := by
      have h0 := finiteRankMercerDppLaw_simple_and_supported (μ := μ) F (lam := lam) (e := e)
        (B := Set.univ) MeasurableSet.univ (fun _ _ _ h ↦ False.elim (h trivial))
      have hsub : {η : LocallyFiniteMeasure X |
          ¬((η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1)} ⊆
        {η : LocallyFiniteMeasure X |
          (η : Measure X).IsIntegerValued ∧ (∀ x : X, (η : Measure X) {x} ≤ 1) ∧
            (η : Measure X) Set.univᶜ = 0}ᶜ := fun _ hη ⟨h1, h2, _⟩ ↦ hη ⟨h1, h2⟩
      exact ae_iff.mpr (measure_mono_null hsub h0)
    have hae : (fun η : LocallyFiniteMeasure X ↦ Real.exp (- ∫ x, f x ∂(η : Measure X))) =ᵐ[
        (P : Measure (LocallyFiniteMeasure X))]
        fun η : LocallyFiniteMeasure X ↦
          ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset,
            (1 - g x) :=
      hsimp.mono fun η ⟨hint, hsim⟩ ↦ exp_neg_integral_eq_pgf_of_simple hint hsim f (hbdd := hbdd)
    rw [integral_congr_ae hae]
    have hpgf := (integral_pgf_finiteRankMercerDppLaw F (fun i _ ↦ hlam_unit i)
      (fun i _ ↦ he_meas i) (fun i _ ↦ he_L2 i) (fun i _ j _ ↦ hortho i j)
      hg_meas hg_bdd hbdd).2
    refine hpgf.trans ?_; congr 1; funext u v
    simp [g, K_F]

end FiniteRankApprox

/-! ### 3. Hadamard dominated convergence and uniqueness -/

section ConvergenceAndUniqueness

private lemma ae_pi_pair_of_ae_prod_sc {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {P : X → X → Prop} (hPm : MeasurableSet {p : X × X | P p.1 p.2})
    (hP_prod : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, P u v) (hP_diag : ∀ᵐ u ∂μ, P u u) (k : ℕ) :
    ∀ᵐ x : Fin k → X ∂(Measure.pi fun _ : Fin k ↦ μ), ∀ i j : Fin k, P (x i) (x j) := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · subst hij
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin k ↦ μ) i).ae hP_diag
  · have hqmp : QuasiMeasurePreserving (fun x : Fin k → X ↦ (x i, x j))
        (Measure.pi fun _ : Fin k ↦ μ) (μ.prod μ) := by
      refine ⟨((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable,
        Measure.AbsolutelyContinuous.mk fun s hsm hs0 ↦ ?_⟩
      rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hsm]
      let e₁ : ({r : Fin k // r = i ∨ r = j} → X) ≃ᵐ X × X :=
        { toFun := fun f ↦ (f ⟨i, Or.inl rfl⟩, f ⟨j, Or.inr rfl⟩)
          invFun := fun p r ↦ if r.val = i then p.1 else p.2
          left_inv := fun f ↦ by ext ⟨r, hr⟩; rcases hr with rfl | rfl <;> simp [Ne.symm hij]
          right_inv := fun ⟨a, b⟩ ↦ by simp [Ne.symm hij]
          measurable_toFun := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
          measurable_invFun := Measurable.of_eval fun ⟨r, _⟩ ↦ by
            by_cases hri : r = i <;> simp [hri, measurable_fst, measurable_snd] }
      have hmp₁ : MeasurePreserving e₁
          (Measure.pi fun _ : {r : Fin k // r = i ∨ r = j} ↦ μ) (μ.prod μ) := by
        refine ⟨e₁.measurable, (Measure.prod_eq fun A B hAm hBm ↦ ?_).symm⟩
        rw [Measure.map_apply e₁.measurable (hAm.prod hBm)]
        have hpre : e₁ ⁻¹' (A ×ˢ B) = Set.univ.pi fun r : {r : Fin k // r = i ∨ r = j} ↦
            if r.val = i then A else B := by
          ext f; constructor
          · rintro ⟨hA, hB⟩ ⟨r, hr⟩ _; rcases hr with rfl | rfl <;> simpa [e₁, Ne.symm hij]
          · intro hf; exact ⟨by simpa [e₁] using hf ⟨i, Or.inl rfl⟩ (mem_univ _),
              by simpa [e₁, Ne.symm hij] using hf ⟨j, Or.inr rfl⟩ (mem_univ _)⟩
        have hfin : (Finset.univ : Finset {r : Fin k // r = i ∨ r = j}) =
            {⟨i, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩} := by ext ⟨r, hr⟩; simp [hr]
        rw [hpre, Measure.pi_pi, hfin,
          Finset.prod_pair (fun h ↦ hij (congrArg Subtype.val h))]; simp [Ne.symm hij]
      have hmp := (hmp₁.prod (MeasurePreserving.id _)).comp
        (measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin k ↦ X) (fun _ ↦ μ)
          (fun r : Fin k ↦ r = i ∨ r = j))
      have hcomp : (fun x : Fin k → X ↦ (x i, x j)) =
          Prod.fst ∘ (Prod.map e₁ id) ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ X)
            (fun r : Fin k ↦ r = i ∨ r = j) := by ext x <;> rfl
      rw [hcomp, Set.preimage_comp, hmp.measure_preimage (measurable_fst hsm).nullMeasurableSet,
        show (Prod.fst : (X × X) × ({r : Fin k // ¬(r = i ∨ r = j)} → X) → X × X) ⁻¹' s =
          s ×ˢ Set.univ by ext p; simp, Measure.prod_prod, hs0, zero_mul]
    exact hqmp.ae ((Measure.ae_prod_iff_ae_ae hPm).mpr hP_prod)

private lemma measurable_matrix_det_comp_sc {X : Type u} [MeasurableSpace X] {k : ℕ}
    {M : X → X → ℂ} (hM : Measurable (Function.uncurry M)) :
    Measurable (fun x : Fin k → X ↦ (Matrix.of fun i j : Fin k ↦ M (x i) (x j)).det) := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum _ fun σ _ ↦ (Finset.measurable_prod _ fun i _ ↦ ?_).const_smul _
  have hp : Measurable (fun x : Fin k → X ↦ (x (σ i), x i)) :=
    (measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i)
  simpa [Function.comp_def, Function.uncurry] using hM.comp hp

private lemma measurableSet_tendsto_complex_sc {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℂ} {g : α → ℂ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    MeasurableSet {p : α | Tendsto (fun n ↦ f n p) atTop (𝓝 (g p))} := by
  have heq : {p : α | Tendsto (fun n ↦ f n p) atTop (𝓝 (g p))} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n), {p : α | ‖f n p - g p‖ < ((k : ℝ) + 1)⁻¹} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.tendsto_atTop, dist_eq_norm]
    refine ⟨fun h k ↦ h ((k : ℝ) + 1)⁻¹ (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn ↦ (hN n hn).trans (by simpa [one_div] using hk)⟩
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt ((hf n).sub hg).norm measurable_const

private lemma tendsto_measureFredholmDetC_of_mercer_approx
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {K_m : ℕ → X → X → ℂ} {K : X → X → ℂ} {diag_m : ℕ → X → ℝ} {g : X → ℝ}
    (hKm_meas : ∀ m, Measurable (Function.uncurry (K_m m)))
    (hK_meas : Measurable (Function.uncurry K))
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hs_int : Integrable (fun x ↦ g x * (K x x).re) μ)
    (hKm_norm : ∀ m u v, ‖K_m m u v‖ ≤ Real.sqrt (diag_m m u) * Real.sqrt (diag_m m v))
    (hdiag_bound : ∀ᵐ x ∂μ, 0 ≤ (K x x).re ∧ ∀ m, diag_m m x ≤ (K x x).re)
    (hprod_lim : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, Tendsto (fun m ↦ K_m m u v) atTop (𝓝 (K u v)))
    (hdiag_lim : ∀ᵐ u ∂μ, Tendsto (fun m ↦ K_m m u u) atTop (𝓝 (K u u))) :
    Tendsto (fun m ↦ measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K_m m u v)) atTop
      (𝓝 (measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K u v))) := by
  let L_m (m : ℕ) (u v : X) : ℂ := (g u : ℂ) * K_m m u v
  let L (u v : X) : ℂ := (g u : ℂ) * K u v
  let s (x : X) : ℝ := g x * (K x x).re
  have hLm_meas (m : ℕ) : Measurable (Function.uncurry (L_m m)) :=
    ((Complex.continuous_ofReal.measurable.comp hg_meas).comp measurable_fst).mul (hKm_meas m)
  have hL_meas : Measurable (Function.uncurry L) :=
    ((Complex.continuous_ofReal.measurable.comp hg_meas).comp measurable_fst).mul hK_meas
  have hs_nn : ∀ᵐ x ∂μ, 0 ≤ s x := hdiag_bound.mono fun x hx ↦ mul_nonneg (hg_nn x) hx.1
  have hpt_ae (k m : ℕ) : ∀ᵐ x : Fin k → X ∂(Measure.pi fun _ : Fin k ↦ μ),
      ‖(Matrix.of fun i j : Fin k ↦ L_m m (x i) (x j)).det‖ ≤
        (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, s (x i) := by
    have hxi : ∀ᵐ x : Fin k → X ∂(Measure.pi fun _ : Fin k ↦ μ),
        ∀ i : Fin k, 0 ≤ (K (x i) (x i)).re ∧ ∀ n, diag_m n (x i) ≤ (K (x i) (x i)).re :=
      ae_all_iff.mpr fun i ↦
        (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin k ↦ μ) i).ae hdiag_bound
    filter_upwards [hxi] with x hx
    have hb := norm_det_le_of_le_mul_complex
      (M := Matrix.of fun i j : Fin k ↦ L_m m (x i) (x j))
      (a := fun i ↦ g (x i) * Real.sqrt (K (x i) (x i)).re)
      (b := fun j ↦ Real.sqrt (K (x j) (x j)).re)
      (fun i ↦ mul_nonneg (hg_nn (x i)) (Real.sqrt_nonneg _)) (fun _ ↦ Real.sqrt_nonneg _)
      fun i j ↦ by
        simp only [Matrix.of_apply, L_m]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_nn (x i)), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((hKm_norm m (x i) (x j)).trans
            (mul_le_mul (Real.sqrt_le_sqrt ((hx i).2 m)) (Real.sqrt_le_sqrt ((hx j).2 m))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (hg_nn (x i))
    rwa [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun i _ ↦ by
        rw [mul_assoc, Real.mul_self_sqrt (hx i).1]] at hb
  have hdom_pi (k : ℕ) : Integrable
      (fun x : Fin k → X ↦ (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, s (x i))
      (Measure.pi fun _ : Fin k ↦ μ) :=
    (Integrable.fintype_prod (f := fun _ : Fin k ↦ s) (fun _ ↦ hs_int)).const_mul _
  have hterm (k : ℕ) : Tendsto (fun m ↦ measureFredholmTermC μ (L_m m) k) atTop
      (𝓝 (measureFredholmTermC μ L k)) := by
    simp_rw [measureFredholmTermC_def]
    refine tendsto_integral_of_dominated_convergence _
      (fun m ↦ (measurable_matrix_det_comp_sc (hLm_meas m)).aestronglyMeasurable)
      (hdom_pi k) (hpt_ae k) ?_
    have hprod_L : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, Tendsto (fun m ↦ L_m m u v) atTop (𝓝 (L u v)) :=
      hprod_lim.mono fun u hu ↦ hu.mono fun v huv ↦ huv.const_mul (g u : ℂ)
    have hdiag_L : ∀ᵐ u ∂μ, Tendsto (fun m ↦ L_m m u u) atTop (𝓝 (L u u)) :=
      hdiag_lim.mono fun u hu ↦ hu.const_mul (g u : ℂ)
    filter_upwards [ae_pi_pair_of_ae_prod_sc (measurableSet_tendsto_complex_sc hLm_meas hL_meas)
      hprod_L hdiag_L k] with x hx
    simp_rw [Matrix.det_apply]
    have hcont : Continuous (fun M : Fin k → Fin k → ℂ ↦
        ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i) := by fun_prop
    exact (hcont.tendsto _).comp (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hx i j)
  simp_rw [measureFredholmDetC_def]
  refine tendsto_tsum_of_dominated_convergence
    (summable_pow_mul_rpow_div_factorial (∫ x, s x ∂μ))
    (fun k ↦ (hterm k).const_mul _) (Eventually.of_forall fun m k ↦ ?_)
  have hnorm_term : ‖measureFredholmTermC μ (L_m m) k‖ ≤
      (k : ℝ) ^ ((k : ℝ) / 2) * (∫ x, s x ∂μ) ^ k := by
    rw [measureFredholmTermC_def]
    calc _ ≤ ∫ x : Fin k → X, ‖(Matrix.of fun i j : Fin k ↦ L_m m (x i) (x j)).det‖
            ∂(Measure.pi fun _ : Fin k ↦ μ) := norm_integral_le_integral_norm _
      _ ≤ ∫ x : Fin k → X, (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, s (x i)
            ∂(Measure.pi fun _ : Fin k ↦ μ) :=
          integral_mono_ae
            ((hdom_pi k).mono'
              (measurable_matrix_det_comp_sc (hLm_meas m)).aestronglyMeasurable
              (hpt_ae k m)).norm (hdom_pi k) (hpt_ae k m)
      _ = (k : ℝ) ^ ((k : ℝ) / 2) * (∫ x, s x ∂μ) ^ k := by
          rw [integral_const_mul, integral_fintype_prod_eq_pow (f := s)]; simp
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
    abs_of_nonneg (integral_nonneg_of_ae hs_nn)]
  calc 1 / (k.factorial : ℝ) * ‖measureFredholmTermC μ (L_m m) k‖
      ≤ 1 / (k.factorial : ℝ) * ((k : ℝ) ^ ((k : ℝ) / 2) * (∫ x, s x ∂μ) ^ k) :=
        mul_le_mul_of_nonneg_left hnorm_term (by positivity)
    _ = (∫ x, s x ∂μ) ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ) := by ring

private lemma eq_of_simple_and_same_pgf_sc
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {P₁ P₂ : ProbabilityMeasure (LocallyFiniteMeasure X)}
    (hs₁ : (P₁ : Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0)
    (hs₂ : (P₂ : Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0)
    (hpgf : ∀ g : X → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      ∀ hbdd : Bornology.IsBounded (Function.support g),
      ∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
        ∂(P₁ : Measure (LocallyFiniteMeasure X)) =
      ∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
        ∂(P₂ : Measure (LocallyFiniteMeasure X))) :
    P₁ = P₂ := by
  have _ : IsProbabilityMeasure (P₁ : Measure (LocallyFiniteMeasure X)) := P₁.prop
  have _ : IsProbabilityMeasure (P₂ : Measure (LocallyFiniteMeasure X)) := P₂.prop
  have hmap_id (P : ProbabilityMeasure (LocallyFiniteMeasure X)) :
      ProbabilityMeasure.map P (id : LocallyFiniteMeasure X → LocallyFiniteMeasure X) = P := by
    ext s; simp [ProbabilityMeasure.toMeasure_map]
  rw [← hmap_id P₁, ← hmap_id P₂]
  refine (probabilityMeasure_map_eq_iff_forall_laplace_compactlySupported
    (P₁ := (P₁ : Measure (LocallyFiniteMeasure X)))
    (P₂ := (P₂ : Measure (LocallyFiniteMeasure X)))
    measurable_id measurable_id).mpr fun f hf ↦ ?_
  let g (x : X) : ℝ := 1 - Real.exp (-f x)
  have hg_meas : Measurable g :=
    measurable_const.sub (Real.continuous_exp.measurable.comp f.continuous.measurable.neg)
  have hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C := ⟨1, fun x ↦ by
    have hle : Real.exp (-f x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x))
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [Real.exp_pos (-f x)]⟩
  have hg_supp : Bornology.IsBounded (Function.support g) :=
    f.hasCompactSupport.isBounded.subset fun x hx ↦
      subset_tsupport f fun hfx0 ↦ hx (by dsimp [g]; simp [hfx0])
  have hae₁ : (fun η : LocallyFiniteMeasure X ↦ Real.exp (- ∫ x, f x ∂(η : Measure X))) =ᵐ[
      (P₁ : Measure (LocallyFiniteMeasure X))]
      fun η : LocallyFiniteMeasure X ↦
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hg_supp).toFinset,
          (1 - g x) :=
    (ae_iff.mpr hs₁).mono fun _ hη ↦ exp_neg_integral_eq_pgf_of_simple hη.1 hη.2 f (hbdd := hg_supp)
  have hae₂ : (fun η : LocallyFiniteMeasure X ↦ Real.exp (- ∫ x, f x ∂(η : Measure X))) =ᵐ[
      (P₂ : Measure (LocallyFiniteMeasure X))]
      fun η : LocallyFiniteMeasure X ↦
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hg_supp).toFinset,
          (1 - g x) :=
    (ae_iff.mpr hs₂).mono fun _ hη ↦ exp_neg_integral_eq_pgf_of_simple hη.1 hη.2 f (hbdd := hg_supp)
  dsimp only [id_eq]; rw [integral_congr_ae hae₁, integral_congr_ae hae₂]
  exact hpgf g hg_meas hg_bdd hg_supp

end ConvergenceAndUniqueness

/-! ### 4. Main theorem: Soshnikov's DPP existence and uniqueness -/

/-- **Soshnikov's determinantal point process existence and uniqueness theorem** proved under
standard Lean axioms: for any locally continuous Hermitian positive-semidefinite contraction
kernel `K : X → X → ℂ` on a proper metric Borel measure space `(X, μ)`, there exists a unique
probability law `P` on `LocallyFiniteMeasure X` concentrated on simple integer-valued point
configurations whose probability generating functional on bounded measurable functions with bounded
support is given by the complex Plemelj–Fredholm determinant `measureFredholmDetC μ (g · K)`. -/
theorem soshnikov_determinantal_point_process_existence_proof
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) :
    ∃! P : ProbabilityMeasure (LocallyFiniteMeasure X),
      (P : Measure (LocallyFiniteMeasure X))
        {η : LocallyFiniteMeasure X |
          (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0 ∧
      ∀ g : X → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
        ∀ hbdd : Bornology.IsBounded (Function.support g),
        Integrable
          (fun η : LocallyFiniteMeasure X ↦
            ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x))
          (P : Measure (LocallyFiniteMeasure X)) ∧
        ((∫ η : LocallyFiniteMeasure X,
            ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
          ∂(P : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
          measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K u v) := by
  classical
  let C_exh := CompactExhaustion.choice X
  let B (m : ℕ) : Set X := C_exh m
  let φ (m : ℕ) : X → ℝ := (B m).indicator (1 : X → ℝ)
  have hφ_ev (x : X) : ∀ᶠ m in atTop, φ m x = 1 := by
    have hmem : x ∈ ⋃ m : ℕ, B m := by rw [C_exh.iUnion_eq]; trivial
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp hmem
    exact eventually_atTop.mpr ⟨m₀, fun m hm ↦ by
      dsimp only [φ]; rw [Set.indicator_of_mem (C_exh.subset hm hm₀), Pi.one_apply]⟩
  choose P K_m diag_m hKm_meas hdiag_meas hdiag_nn hKm_diag hKm_norm hdiag_le hdiff_int
    hdiff_lt hKm_tail hP_int hP_first hP_second hP_exp hP_lap using
    fun m : ℕ ↦ exists_finiteRank_mercer_approx μ hK (C_exh.isCompact m)
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m)
  let d_m (m : ℕ) (x : X) : ℝ := φ m x * (K x x).re - diag_m m x
  have hd_meas (m : ℕ) : Measurable (d_m m) :=
    ((measurable_const.indicator (C_exh.isCompact m).isClosed.measurableSet).mul
      (Complex.continuous_re.measurable.comp
        ((isMercerContractionKernel_iff.mp hK).1.comp (measurable_id.prodMk measurable_id)))).sub
      (hdiag_meas m)
  have hd_nn (m : ℕ) : ∀ᵐ x ∂μ, 0 ≤ d_m m x :=
    (hdiag_le m).mono fun x hx ↦ sub_nonneg.mpr hx
  have hbc_lt_top : ∫⁻ x, ∑' m : ℕ, ENNReal.ofReal (d_m m x) ∂μ < ⊤ := by
    rw [lintegral_tsum (f := fun m x ↦ ENNReal.ofReal (d_m m x))
      fun m ↦ (ENNReal.measurable_ofReal.comp (hd_meas m)).aemeasurable]
    calc ∑' m : ℕ, ∫⁻ x, ENNReal.ofReal (d_m m x) ∂μ
        ≤ ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := tsum_le_tsum fun m ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hdiff_int m) (hd_nn m)]
          exact ENNReal.ofReal_le_ofReal (hdiff_lt m).le
      _ = ENNReal.ofReal (∑' m : ℕ, (1 / 2 : ℝ) ^ m) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hd_tendsto : ∀ᵐ x ∂μ, Tendsto (fun m ↦ d_m m x) atTop (𝓝 0) := by
    have htsum_meas : Measurable fun x ↦ ∑' m : ℕ, ENNReal.ofReal (d_m m x) := by
      simp_rw [tsum_eq_iSup_sum]
      exact Measurable.iSup fun s ↦
        Finset.measurable_sum s fun m _ ↦ ENNReal.measurable_ofReal.comp (hd_meas m)
    have hfin := ae_lt_top htsum_meas hbc_lt_top.ne
    filter_upwards [hfin, ae_all_iff.mpr hd_nn] with x hfx hnn
    have hsum := ENNReal.summable_toReal hfx.ne
    exact hsum.tendsto_atTop_zero.congr fun m ↦ ENNReal.toReal_ofReal (hnn m)
  have hdiag_bound : ∀ᵐ x ∂μ, 0 ≤ (K x x).re ∧ ∀ m : ℕ, diag_m m x ≤ (K x x).re := by
    filter_upwards [ae_iff.mpr μ.measure_compl_support, ae_all_iff.mpr hdiag_le] with x hx hle
    refine ⟨hK.re_diag_nonneg hx, fun m ↦ (hle m).trans ?_⟩
    have hφ1 : φ m x ≤ 1 := by dsimp only [φ]; by_cases h : x ∈ B m <;> simp [h]
    exact mul_le_of_le_one_left (hK.re_diag_nonneg hx) hφ1
  have hdiag_lim : ∀ᵐ u ∂μ, Tendsto (fun m ↦ K_m m u u) atTop (𝓝 (K u u)) := by
    filter_upwards [ae_iff.mpr μ.measure_compl_support, hd_tendsto] with u hu hd
    have hre : Tendsto (fun m ↦ diag_m m u) atTop (𝓝 (K u u).re) := by
      have hsub : Tendsto (fun m ↦ (K u u).re - d_m m u) atTop (𝓝 ((K u u).re - 0)) :=
        tendsto_const_nhds.sub hd
      rw [sub_zero] at hsub
      exact hsub.congr' ((hφ_ev u).mono fun m hm ↦ by dsimp only [d_m]; rw [hm, one_mul]; ring)
    have hKuu : K u u = ((K u u).re : ℂ) :=
      Complex.ext rfl (by simp [hK.im_diag_eq_zero hu])
    rw [hKuu]
    exact ((Complex.continuous_ofReal.tendsto _).comp hre).congr fun m ↦ (hKm_diag m u).symm
  have hprod_lim : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, Tendsto (fun m ↦ K_m m u v) atTop (𝓝 (K u v)) := by
    have hall : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, ∀ m : ℕ,
        ‖(Real.sqrt (φ m u) : ℂ) * K u v * (Real.sqrt (φ m v) : ℂ) - K_m m u v‖ ≤
          Real.sqrt (d_m m u) * Real.sqrt (d_m m v) :=
      (ae_all_iff.mpr hKm_tail).mono fun _ hu ↦ ae_all_iff.mpr hu
    filter_upwards [hd_tendsto, hall] with u hdu hallu
    filter_upwards [hd_tendsto, hallu] with v hdv halluv
    have h0 : Tendsto (fun m ↦ Real.sqrt (d_m m u) * Real.sqrt (d_m m v)) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hdu).mul
        (Real.continuous_sqrt.tendsto 0 |>.comp hdv)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [hφ_ev u, hφ_ev v] with m hmu hmv
    have hle := halluv m
    rw [hmu, hmv, Real.sqrt_one, Complex.ofReal_one, one_mul, mul_one, norm_sub_rev] at hle
    exact hle
  -- Step 3: Vague tightness and subsequential limit Q
  obtain ⟨sub, Q, hsub_mono, hQ_lim⟩ :=
    exists_subseq_tendsto_of_bdd_expected_compact P fun S hS ↦ by
      refine ⟨∫ x in S, (K x x).re ∂μ, fun m ↦ ?_⟩
      rw [hP_first m S hS.isClosed.measurableSet hS.isBounded]
      have hK_intS := integrableOn_re_diag_of_isCompact hK hS
      have hdiag_intS : IntegrableOn (diag_m m) S μ :=
        hK_intS.mono' (hdiag_meas m).aestronglyMeasurable
          ((ae_restrict_of_ae hdiag_bound).mono fun x hx ↦ by
            rw [Real.norm_of_nonneg (hdiag_nn m x)]; exact hx.2 m)
      exact ENNReal.ofReal_le_ofReal (integral_mono_ae hdiag_intS hK_intS
        ((ae_restrict_of_ae hdiag_bound).mono fun x hx ↦ hx.2 m))
  -- Step 4a: Integer-valuedness of Q
  have hQ_int : (Q : Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X | (η : Measure X).IsIntegerValued}ᶜ = 0 :=
    tendsto_integerValued_ae hQ_lim (fun k ↦ hP_int (sub k))
  -- Step 4b: Simplicity of Q via second-factorial dominated convergence
  have hQ_simp_only : (Q : Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X | ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0 := by
    let ρ₂ (u v : X) : ℝ := (1 / 2 : ℝ) * (K u u * K v v - K u v * K v u).re
    have hK_cont := (isMercerContractionKernel_iff.mp hK).2.1
    have hρ₂_cont : ContinuousOn (Function.uncurry ρ₂) (μ.support ×ˢ μ.support) := by
      have h1 : ContinuousOn (fun p : X × X ↦ K p.1 p.1) (μ.support ×ˢ μ.support) :=
        hK_cont.comp (continuous_fst.prodMk continuous_fst).continuousOn fun _ hp ↦ ⟨hp.1, hp.1⟩
      have h2 : ContinuousOn (fun p : X × X ↦ K p.2 p.2) (μ.support ×ˢ μ.support) :=
        hK_cont.comp (continuous_snd.prodMk continuous_snd).continuousOn fun _ hp ↦ ⟨hp.2, hp.2⟩
      have h3 : ContinuousOn (fun p : X × X ↦ K p.1 p.2) (μ.support ×ˢ μ.support) := hK_cont
      have h4 : ContinuousOn (fun p : X × X ↦ K p.2 p.1) (μ.support ×ˢ μ.support) :=
        hK_cont.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
      exact continuousOn_const.mul
        (Complex.continuous_re.comp_continuousOn ((h1.mul h2).sub (h3.mul h4)))
    have hρ₂_diag : ∀ x ∈ μ.support, ρ₂ x x ≤ 0 := fun x _ ↦ by simp [ρ₂]
    refine ae_simple_of_isIntegerValued_of_second_factorial_le hρ₂_cont hρ₂_diag
      fun U hU hU_bdd ↦ ?_
    have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ_lim
      (isOpen_setOf_lt_measure_of_isOpen hU 1)
    have hdom_int : IntegrableOn (fun p : X × X ↦ 2 * ((K p.1 p.1).re * (K p.2 p.2).re))
        (U ×ˢ U) (μ.prod μ) := by
      have hKU : IntegrableOn (fun x ↦ (K x x).re) U μ :=
        (integrableOn_re_diag_of_isCompact hK hU_bdd.isCompact_closure).mono_set subset_closure
      change Integrable _ ((μ.prod μ).restrict (U ×ˢ U))
      rw [← Measure.prod_restrict]
      exact (hKU.mul_prod hKU).const_mul 2
    have hae_prod_bound : ∀ᵐ p : X × X ∂(μ.prod μ),
        (0 ≤ (K p.1 p.1).re ∧ ∀ m, diag_m m p.1 ≤ (K p.1 p.1).re) ∧
        (0 ≤ (K p.2 p.2).re ∧ ∀ m, diag_m m p.2 ≤ (K p.2 p.2).re) :=
      (Measure.quasiMeasurePreserving_fst.ae hdiag_bound).and
        (Measure.quasiMeasurePreserving_snd.ae hdiag_bound)
    have hae_uv : ∀ᵐ p : X × X ∂(μ.prod μ),
        Tendsto (fun m ↦ K_m m p.1 p.2) atTop (𝓝 (K p.1 p.2)) :=
      (Measure.ae_prod_iff_ae_ae
        (measurableSet_tendsto_complex_sc hKm_meas (isMercerContractionKernel_iff.mp hK).1)).mpr
        hprod_lim
    have hae_vu : ∀ᵐ p : X × X ∂(μ.prod μ),
        Tendsto (fun m ↦ K_m m p.2 p.1) atTop (𝓝 (K p.2 p.1)) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_uv
    have hae_uu : ∀ᵐ p : X × X ∂(μ.prod μ),
        Tendsto (fun m ↦ K_m m p.1 p.1) atTop (𝓝 (K p.1 p.1)) :=
      Measure.quasiMeasurePreserving_fst.ae hdiag_lim
    have hae_vv : ∀ᵐ p : X × X ∂(μ.prod μ),
        Tendsto (fun m ↦ K_m m p.2 p.2) atTop (𝓝 (K p.2 p.2)) :=
      Measure.quasiMeasurePreserving_snd.ae hdiag_lim
    have h2_tendsto : Tendsto (fun m ↦ ∫ p in U ×ˢ U,
        (K_m m p.1 p.1 * K_m m p.2 p.2 - K_m m p.1 p.2 * K_m m p.2 p.1).re ∂(μ.prod μ)) atTop
        (𝓝 (∫ p in U ×ˢ U, (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1).re ∂(μ.prod μ))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun p : X × X ↦ 2 * ((K p.1 p.1).re * (K p.2 p.2).re))
        (fun m ↦ (Complex.continuous_re.measurable.comp
          ((((hKm_meas m).comp (measurable_fst.prodMk measurable_fst)).mul
            ((hKm_meas m).comp (measurable_snd.prodMk measurable_snd))).sub
          ((hKm_meas m).mul ((hKm_meas m).comp measurable_swap)))).aestronglyMeasurable)
        hdom_int (fun m ↦ (ae_restrict_of_ae hae_prod_bound).mono fun p ⟨⟨h1nn, h1le⟩, ⟨h2nn,
          h2le⟩⟩ ↦ by
          have hre_le : ‖(K_m m p.1 p.1 * K_m m p.2 p.2 - K_m m p.1 p.2 * K_m m p.2 p.1).re‖ ≤
              ‖K_m m p.1 p.1 * K_m m p.2 p.2 - K_m m p.1 p.2 * K_m m p.2 p.1‖ :=
            Complex.abs_re_le_norm _
          have h11 : ‖K_m m p.1 p.1‖ ≤ (K p.1 p.1).re := by
            rw [hKm_diag m p.1, Complex.norm_real, Real.norm_of_nonneg (hdiag_nn m p.1)]
            exact h1le m
          have h22 : ‖K_m m p.2 p.2‖ ≤ (K p.2 p.2).re := by
            rw [hKm_diag m p.2, Complex.norm_real, Real.norm_of_nonneg (hdiag_nn m p.2)]
            exact h2le m
          have h12 : ‖K_m m p.1 p.2‖ ≤ Real.sqrt (K p.1 p.1).re * Real.sqrt (K p.2 p.2).re :=
            (hKm_norm m p.1 p.2).trans
              (mul_le_mul (Real.sqrt_le_sqrt (h1le m)) (Real.sqrt_le_sqrt (h2le m))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          have h21 : ‖K_m m p.2 p.1‖ ≤ Real.sqrt (K p.2 p.2).re * Real.sqrt (K p.1 p.1).re :=
            (hKm_norm m p.2 p.1).trans
              (mul_le_mul (Real.sqrt_le_sqrt (h2le m)) (Real.sqrt_le_sqrt (h1le m))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          have hprod12 : ‖K_m m p.1 p.2‖ * ‖K_m m p.2 p.1‖ ≤ (K p.1 p.1).re * (K p.2 p.2).re := by
            calc ‖K_m m p.1 p.2‖ * ‖K_m m p.2 p.1‖
                ≤ (Real.sqrt (K p.1 p.1).re * Real.sqrt (K p.2 p.2).re) *
                    (Real.sqrt (K p.2 p.2).re * Real.sqrt (K p.1 p.1).re) :=
                  mul_le_mul h12 h21 (norm_nonneg _) (by positivity)
              _ = (Real.sqrt (K p.1 p.1).re * Real.sqrt (K p.1 p.1).re) *
                    (Real.sqrt (K p.2 p.2).re * Real.sqrt (K p.2 p.2).re) := by ring
              _ = (K p.1 p.1).re * (K p.2 p.2).re := by
                  rw [Real.mul_self_sqrt h1nn, Real.mul_self_sqrt h2nn]
          calc _ ≤ ‖K_m m p.1 p.1 * K_m m p.2 p.2‖ + ‖K_m m p.1 p.2 * K_m m p.2 p.1‖ :=
                hre_le.trans (norm_sub_le _ _)
            _ = ‖K_m m p.1 p.1‖ * ‖K_m m p.2 p.2‖ + ‖K_m m p.1 p.2‖ * ‖K_m m p.2 p.1‖ := by
                rw [norm_mul, norm_mul]
            _ ≤ (K p.1 p.1).re * (K p.2 p.2).re + (K p.1 p.1).re * (K p.2 p.2).re :=
                add_le_add (mul_le_mul h11 h22 (norm_nonneg _) h1nn) hprod12
            _ = 2 * ((K p.1 p.1).re * (K p.2 p.2).re) := by ring) ?_
      filter_upwards [ae_restrict_of_ae hae_uu, ae_restrict_of_ae hae_vv,
        ae_restrict_of_ae hae_uv, ae_restrict_of_ae hae_vu] with p huu hvv huv hvu
      exact Complex.continuous_re.continuousAt.tendsto.comp ((huu.mul hvv).sub (huv.mul hvu))
    have hrhs_lim : Tendsto (fun k ↦ ENNReal.ofReal ((1 / 2 : ℝ) *
        ∫ p in U ×ˢ U, (K_m (sub k) p.1 p.1 * K_m (sub k) p.2 p.2 -
          K_m (sub k) p.1 p.2 * K_m (sub k) p.2 p.1).re ∂(μ.prod μ))) atTop
        (𝓝 (ENNReal.ofReal (∫ p in U ×ˢ U, ρ₂ p.1 p.2 ∂(μ.prod μ)))) := by
      have heq : ∫ p in U ×ˢ U, ρ₂ p.1 p.2 ∂(μ.prod μ) =
          (1 / 2 : ℝ) * ∫ p in U ×ˢ U, (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1).re
            ∂(μ.prod μ) := integral_const_mul (1 / 2 : ℝ) _
      rw [heq]
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        ((h2_tendsto.comp hsub_mono.tendsto_atTop).const_mul (1 / 2 : ℝ))
    refine hliminf.trans ?_
    rw [← hrhs_lim.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun k ↦
      hP_second (sub k) U hU.measurableSet hU_bdd)
  have hQ_simple : (Q : Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0 := by
    have hsub : {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ ⊆
      {η : LocallyFiniteMeasure X | (η : Measure X).IsIntegerValued}ᶜ ∪
      {η : LocallyFiniteMeasure X | ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ := by
      intro η hη; by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
      exact hη hnot
    exact measure_mono_null hsub (measure_union_null hQ_int hQ_simp_only)
  -- Step 4c: Exponential moments of Q
  have hQ_exp : ∀ A : Set X, Bornology.IsBounded A → MeasurableSet A → ∀ R : ℝ, 0 ≤ R →
      Integrable (fun η : LocallyFiniteMeasure X ↦
        Real.exp (R * (η : Measure X).real A)) (Q : Measure (LocallyFiniteMeasure X)) := by
    intro A hA_bdd hA_meas R hR
    let K_A : Set X := closure A
    have hK_A : IsCompact K_A := hA_bdd.isCompact_closure
    obtain ⟨χ, hχ1, hχcomp, _, hχIcc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK_A isOpen_univ (subset_univ K_A)
    let f : C_c(X, ℝ) := R • (⟨χ, hχcomp⟩ : C_c(X, ℝ))
    have hf_apply (x : X) : f x = R * χ x := rfl
    have hf_nn (x : X) : 0 ≤ f x := by rw [hf_apply]; exact mul_nonneg hR (hχIcc x).1
    have hle_exp (η : LocallyFiniteMeasure X) :
        Real.exp (R * (η : Measure X).real A) ≤ Real.exp (∫ x, f x ∂(η : Measure X)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : R * (η : Measure X).real A = ∫ _ in A, R ∂(η : Measure X) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h2 : ∫ _ in A, R ∂(η : Measure X) = ∫ x in A, f x ∂(η : Measure X) :=
        setIntegral_congr_fun hA_meas fun x hx ↦ by
          rw [hf_apply, hχ1 (subset_closure hx), Pi.one_apply, mul_one]
      rw [h1, h2]
      exact setIntegral_le_integral f.integrable (Eventually.of_forall hf_nn)
    let w (x : X) : ℝ := Real.exp (f x) - 1
    have hw_cont : Continuous w := (Real.continuous_exp.comp f.continuous).sub continuous_const
    have hw_nn (x : X) : 0 ≤ w x := sub_nonneg.mpr (Real.one_le_exp (hf_nn x))
    have hw_supp : Function.support w ⊆ tsupport f := fun x hx ↦
      subset_tsupport f fun hfx0 ↦ hx (by simp [w, hfx0])
    have hw_comp : HasCompactSupport w :=
      HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport.isCompact hw_supp
    obtain ⟨Cw, hCw⟩ := hw_cont.bounded_above_of_compact_support hw_comp
    have hwK_int : Integrable (fun x ↦ w x * (K x x).re) μ := by
      have hK_ts : IntegrableOn (fun x ↦ (K x x).re) (tsupport f) μ :=
        integrableOn_re_diag_of_isCompact hK f.hasCompactSupport.isCompact
      rw [← integrable_indicator_iff f.hasCompactSupport.isClosed.measurableSet] at hK_ts
      refine (hK_ts.norm.const_mul (max Cw 0)).mono'
        (hw_cont.measurable.mul (Complex.continuous_re.measurable.comp
          ((isMercerContractionKernel_iff.mp hK).1.comp
            (measurable_id.prodMk measurable_id)))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ tsupport f
      · rw [Set.indicator_of_mem hx, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (hw_nn x)]
        have hwx : w x ≤ max Cw 0 := by
          have := hCw x; rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn x)] at this
          exact this.trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right hwx (norm_nonneg _)
      · have hwx0 : w x = 0 := by by_contra hne; exact hx (hw_supp hne)
        simp [hx, hwx0]
    have hbound_k (k : ℕ) :
        ∫⁻ η : LocallyFiniteMeasure X, ENNReal.ofReal (Real.exp (∫ x, f x ∂(η : Measure X)))
          ∂(P (sub k) : Measure (LocallyFiniteMeasure X)) ≤
        ENNReal.ofReal (Real.exp (∫ x, w x * (K x x).re ∂μ)) := by
      refine (hP_exp (sub k) f hf_nn).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have hwd_int : Integrable (fun x ↦ w x * diag_m (sub k) x) μ :=
        hwK_int.mono' (hw_cont.measurable.mul (hdiag_meas (sub k))).aestronglyMeasurable
          (hdiag_bound.mono fun x hx ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hw_nn x) (hdiag_nn (sub k) x))]
            exact mul_le_mul_of_nonneg_left (hx.2 (sub k)) (hw_nn x))
      exact integral_mono_ae hwd_int hwK_int
        (hdiag_bound.mono fun x hx ↦ mul_le_mul_of_nonneg_left (hx.2 (sub k)) (hw_nn x))
    have hlint_lt_top : ∫⁻ η : LocallyFiniteMeasure X,
        ENNReal.ofReal (Real.exp (R * (η : Measure X).real A))
          ∂(Q : Measure (LocallyFiniteMeasure X)) < ⊤ := by
      calc ∫⁻ η : LocallyFiniteMeasure X,
              ENNReal.ofReal (Real.exp (R * (η : Measure X).real A))
                ∂(Q : Measure (LocallyFiniteMeasure X))
          ≤ ∫⁻ η : LocallyFiniteMeasure X,
              ENNReal.ofReal (Real.exp (∫ x, f x ∂(η : Measure X)))
                ∂(Q : Measure (LocallyFiniteMeasure X)) :=
            lintegral_mono fun η ↦ ENNReal.ofReal_le_ofReal (hle_exp η)
        _ ≤ liminf (fun k ↦ ∫⁻ η : LocallyFiniteMeasure X,
              ENNReal.ofReal (Real.exp (∫ x, f x ∂(η : Measure X)))
                ∂(P (sub k) : Measure (LocallyFiniteMeasure X))) atTop :=
            lintegral_exp_integral_le_liminf hQ_lim f
        _ ≤ ENNReal.ofReal (Real.exp (∫ x, w x * (K x x).re ∂μ)) := by
            rw [← liminf_const (f := (atTop : Filter ℕ))
              (ENNReal.ofReal (Real.exp (∫ x, w x * (K x x).re ∂μ)))]
            exact liminf_le_liminf (Eventually.of_forall hbound_k)
        _ < ⊤ := ENNReal.ofReal_lt_top
    refine ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul
      (ENNReal.measurable_toReal.comp ((Measure.measurable_coe hA_meas).comp
        LocallyFiniteMeasure.measurable_toMeasure)))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simpa [Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hlint_lt_top
  -- Step 4d: Laplace functional of Q on nonnegative C_c(X, ℝ)
  have hQ_lap : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
      ((∫ η : LocallyFiniteMeasure X, Real.exp (- ∫ x, f x ∂(η : Measure X))
        ∂(Q : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
      measureFredholmDetC μ (fun u v ↦ ((1 - Real.exp (-f u)) : ℂ) * K u v) := by
    intro f hf
    let F_bcf : BoundedContinuousFunction (LocallyFiniteMeasure X) ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun η : LocallyFiniteMeasure X ↦ Real.exp (- ∫ x, f x ∂(η : Measure X)),
          LocallyFiniteMeasure.continuous_exp_neg_integral f⟩ 1 fun η₁ η₂ ↦ by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        have h1pos : 0 < Real.exp (- ∫ x, f x ∂(η₁ : Measure X)) := Real.exp_pos _
        have h2pos : 0 < Real.exp (- ∫ x, f x ∂(η₂ : Measure X)) := Real.exp_pos _
        have h1le : Real.exp (- ∫ x, f x ∂(η₁ : Measure X)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))
        have h2le : Real.exp (- ∫ x, f x ∂(η₂ : Measure X)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))
        rw [abs_le]; constructor <;> linarith
    have hLHS : Tendsto (fun k ↦
        ((∫ η : LocallyFiniteMeasure X, Real.exp (- ∫ x, f x ∂(η : Measure X))
          ∂(P (sub k) : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ)) atTop
        (𝓝 ((∫ η : LocallyFiniteMeasure X, Real.exp (- ∫ x, f x ∂(η : Measure X))
          ∂(Q : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ_lim F_bcf)
    let g (x : X) : ℝ := 1 - Real.exp (-f x)
    have hg_meas : Measurable g :=
      measurable_const.sub (Real.continuous_exp.measurable.comp f.continuous.measurable.neg)
    have hg_nn (x : X) : 0 ≤ g x :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x)))
    have hg_le1 (x : X) : g x ≤ 1 := by dsimp only [g]; linarith [Real.exp_pos (-f x)]
    have hg_int : Integrable (fun x ↦ g x * (K x x).re) μ := by
      have hK_ts : IntegrableOn (fun x ↦ (K x x).re) (tsupport f) μ :=
        integrableOn_re_diag_of_isCompact hK f.hasCompactSupport.isCompact
      rw [← integrable_indicator_iff f.hasCompactSupport.isClosed.measurableSet] at hK_ts
      refine hK_ts.norm.mono'
        (hg_meas.mul (Complex.continuous_re.measurable.comp
          ((isMercerContractionKernel_iff.mp hK).1.comp
            (measurable_id.prodMk measurable_id)))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ tsupport f
      · rw [Set.indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (hg_nn x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hg_le1 x)
      · have hgx0 : g x = 0 := by
          have hfx0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp [g, hfx0]
        simp [hx, hgx0]
    have hRHS : Tendsto (fun k ↦
        measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K_m (sub k) u v)) atTop
        (𝓝 (measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K u v))) :=
      (tendsto_measureFredholmDetC_of_mercer_approx hKm_meas
        (isMercerContractionKernel_iff.mp hK).1 hg_meas hg_nn hg_int hKm_norm hdiag_bound
        hprod_lim hdiag_lim).comp hsub_mono.tendsto_atTop
    have hLHS' : Tendsto (fun k ↦
        measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K_m (sub k) u v)) atTop
        (𝓝 ((∫ η : LocallyFiniteMeasure X, Real.exp (- ∫ x, f x ∂(η : Measure X))
          ∂(Q : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ)) :=
      hLHS.congr fun k ↦ by
        rw [hP_lap (sub k) f hf]; congr 1; funext u v; simp [g]
    have heq := tendsto_nhds_unique hLHS' hRHS
    refine heq.trans ?_; congr 1; funext u v; simp [g]
  -- Step 4e: PGF extension and uniqueness
  have hQ_pgf := pgf_eq_measureFredholmDetC_of_laplace_compactlySupported hK hQ_simple hQ_lap hQ_exp
  exact ⟨Q, ⟨hQ_simple, hQ_pgf⟩, fun P' ⟨hP'_simp, hP'_pgf⟩ ↦
    eq_of_simple_and_same_pgf_sc hP'_simp hQ_simple fun g hgm hgb hbdd ↦
      Complex.ofReal_injective ((hP'_pgf g hgm hgb hbdd).2.trans (hQ_pgf g hgm hgb hbdd).2.symm)⟩

end PaperLib.ProbabilityTheory
