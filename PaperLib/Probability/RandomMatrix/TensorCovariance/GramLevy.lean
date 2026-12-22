module

public import PaperLib.Probability.Cdf.LevyDistance
public import PaperLib.Probability.RandomMatrix.SpectralPerturbation
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Matrix.SpectralMeasure.SingularValues
import TauCeti.Analysis.Matrix.SpectralMeasure.Wasserstein
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Lévy Metric Metrization, Bai's Gram-Matrix Perturbation, and Spherical Normalization

This module establishes four foundational pillars for random matrix and tensor covariance spectral
asymptotics:

1. **Lévy metric metrization and convergence in probability**: equivalence between weak convergence
   on `ProbabilityMeasure ℝ` and convergence of `ProbabilityTheory.levyDist` to `0`, joint
   continuity and Borel measurability of `levyDist`, almost-everywhere measurability of empirical
   spectral Lévy distances for random Hermitian matrices, and `TendstoInMeasure` bridges to
   `ProbabilityTheory.TendstoSpectralDistributionInProb` and pointwise CDF convergence at
   continuity points.
2. **Bai's Gram-matrix $L^4$ Lévy distance inequality**: deterministic bound on the fourth power of
   the Lévy distance between the empirical spectral measures of two rectangular Gram matrices
   `A * Aᴴ` and `B * Bᴴ` in terms of `tr((A - B)(A - B)ᴴ)` and `tr(A Aᴴ + B Bᴴ)`.
3. **Column normalization and weighted trace bounds**: Euclidean column normalization
   `PaperLib.Matrix.normalizeCols`, the exact weighted trace identity comparing `(√m)⁻¹ • A` with
   `normalizeCols A` when columns are nonzero, and unconditional trace norm inequalities even when
   columns vanish.
4. **Standard proper complex Gaussian radial projection**: almost-sure nonvanishing, uniform
   distribution on the unit sphere `Metric.sphere (0 : EuclideanSpace ℂ ι) 1` of the Euclidean
   direction of `TauCeti.Probability.properComplexGaussianMeasure 0 1`, and coordinatewise
   independence, centering, unit variance, and `L^p` integrability.

## Main declarations

* `PaperLib.ProbabilityTheory.tendsto_levyDist_zero_of_tendsto`,
  `PaperLib.ProbabilityTheory.tendsto_of_tendsto_levyDist_zero`,
  `PaperLib.ProbabilityTheory.tendsto_iff_tendsto_levyDist_zero`: metrization of weak convergence on
  `ProbabilityMeasure ℝ` by `ProbabilityTheory.levyDist`.
* `PaperLib.ProbabilityTheory.continuous_levyDist_probabilityMeasure`,
  `PaperLib.ProbabilityTheory.measurable_levyDist_probabilityMeasure`: joint continuity and Borel
  measurability of `levyDist` on `ProbabilityMeasure ℝ × ProbabilityMeasure ℝ`.
* `PaperLib.ProbabilityTheory.aemeasurable_spectralMeasure`,
  `PaperLib.ProbabilityTheory.aemeasurable_levyDist_spectralMeasure_const`,
  `PaperLib.ProbabilityTheory.aestronglyMeasurable_levyDist_spectralMeasure_const`,
  `PaperLib.ProbabilityTheory.aemeasurable_levyDist_spectralMeasure`,
  `PaperLib.ProbabilityTheory.aestronglyMeasurable_levyDist_spectralMeasure`: measurability of
  empirical spectral Lévy distances under entrywise `AEMeasurable` hypotheses.
* In `PaperLib.ProbabilityTheory`: `tendstoSpectralDistributionInProb_of_levyDist`,
  `tendstoSpectralDistributionInProb_iff_levyDist`,
  `tendstoSpectralDistributionInProb_of_tendstoInMeasure_levyDist`,
  `tendstoInMeasure_levyDist_of_tendstoSpectralDistributionInProb`,
  `tendstoSpectralDistributionInProb_iff_tendstoInMeasure_levyDist`,
  `tendstoInMeasure_cdf_spectralMeasure_of_tendstoInMeasure_levyDist`,
  `tendstoInMeasure_cdf_spectralMeasure_of_tendstoSpectralDistributionInProb`:
  in-probability equivalence between `levyDist`, `TendstoSpectralDistributionInProb`, and CDFs.
* `PaperLib.Matrix.levyDist_spectralMeasure_sq_le`,
  `PaperLib.Matrix.levyDist_spectralMeasure_mul_conjTranspose_pow_four_le`: Hermitian `L¹`
  eigenvalue bound and Bai's Gram-matrix $L^4$ Lévy distance inequality.
* `PaperLib.Matrix.normalizeCols`, `PaperLib.Matrix.normalizeCols_def`,
  `PaperLib.Matrix.normalizeCols_apply`, `PaperLib.Matrix.normalizeCols_zero`: Euclidean `ℓ²`
  column normalization of rectangular matrices.
* `PaperLib.Matrix.trace_sub_normalizeCols_mul_diagonal`,
  `PaperLib.Matrix.norm_trace_sub_normalizeCols_mul_diagonal_le`,
  `PaperLib.Matrix.re_trace_normalizeCols_mul_diagonal_nonneg`,
  `PaperLib.Matrix.re_trace_normalizeCols_mul_diagonal_le`,
  `PaperLib.Matrix.trace_normalizeCols_mul_diagonal_of_ne_zero`,
  `PaperLib.Matrix.re_trace_normalizeCols_mul_diagonal_of_ne_zero`: exact identity and unconditional
  bounds for weighted Gram traces of column-normalized matrices.
* `PaperLib.ProbabilityTheory.ae_ne_zero_properComplexGaussianMeasure_one`,
  `PaperLib.ProbabilityTheory.map_sphereDirection_properComplexGaussianMeasure_one`,
  `PaperLib.ProbabilityTheory.map_norm_inv_smul_properComplexGaussianMeasure_one`,
  `PaperLib.ProbabilityTheory.iIndepFun_eval_properComplexGaussianMeasure_one`,
  `PaperLib.ProbabilityTheory.integral_eval_properComplexGaussianMeasure`,
  `PaperLib.ProbabilityTheory.integral_eval_properComplexGaussianMeasure_zero`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_eval_properComplexGaussianMeasure_one`,
  `PaperLib.ProbabilityTheory.memLp_eval_properComplexGaussianMeasure_nat`: spherical direction law
  and coordinate moments/independence of standard proper complex Gaussian vectors.

## References

* Wangjun Yuan, *On spectrum of sample correlation matrices from large fold tensor vectors*,
  arXiv:2604.06823 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter _root_.Matrix MeasureTheory _root_.ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ComplexOrder ENNReal NNReal Topology ComplexConjugate InnerProductSpace

/-! ### 1. Lévy metric metrization, measurability, and convergence in probability -/

namespace PaperLib.ProbabilityTheory

private lemma eventually_levyDist_le_of_tendsto {α : Type*} {l : Filter α}
    {μ : α → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} (h : Tendsto μ l (𝓝 ν))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, levyDist (μ a : Measure ℝ) (ν : Measure ℝ) ≤ ε := by
  set F : ℝ → ℝ := ⇑(cdf (ν : Measure ℝ))
  set δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  set η : ℝ := δ / 2
  have hη : 0 < η := by positivity
  obtain ⟨A, hA⟩ := eventually_atBot.mp
    ((tendsto_cdf_atBot (ν : Measure ℝ)).eventually (gt_mem_nhds hδ))
  obtain ⟨B', hB'⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop (ν : Measure ℝ)).eventually (lt_mem_nhds (by linarith : 1 - δ < 1)))
  set B : ℝ := max (A + δ) B'
  have hFA : F A < δ := hA A le_rfl
  have hFB : 1 - δ < F B := hB' B (le_max_right _ _)
  have hAB : 0 ≤ B - A := by linarith [le_max_left (A + δ) B']
  have hD : Dense {x : ℝ | ¬ContinuousAt F x}ᶜ :=
    ((cdf (ν : Measure ℝ)).mono.countable_not_continuousAt).dense_compl ℝ
  have hex (k : ℕ) : ∃ y : ℝ,
      (A - η + (k : ℝ) * η < y ∧ y < A + (k : ℝ) * η) ∧ ContinuousAt F y := by
    obtain ⟨y, hyI, hyD⟩ := hD.inter_open_nonempty (Ioo (A - η + (k : ℝ) * η) (A + (k : ℝ) * η))
      isOpen_Ioo (nonempty_Ioo.2 (by linarith))
    exact ⟨y, hyI, not_not.mp hyD⟩
  choose g hgI hgD using hex
  set K : ℕ := ⌈(B - A) / η⌉₊ + 1
  have hg0 : F (g 0) < δ := by
    have h0 : g 0 < A := by have := (hgI 0).2; norm_num at this; linarith
    exact (monotone_cdf (ν : Measure ℝ) h0.le).trans_lt hFA
  have hgK : 1 - δ < F (g K) := by
    have hK_ge : B - A + η ≤ (K : ℝ) * η := by
      have hceil : (B - A) / η ≤ (⌈(B - A) / η⌉₊ : ℝ) := Nat.le_ceil _
      have hmul : ((B - A) / η + 1) * η ≤ (K : ℝ) * η := by
        dsimp only [K]; push_cast; gcongr
      rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at hmul
    have hBgK : B < g K := by linarith [(hgI K).1]
    exact hFB.trans_le (monotone_cdf (ν : Measure ℝ) hBgK.le)
  have hg_step (m : ℕ) : g (m + 1) - g m < δ := by
    have h1 := (hgI (m + 1)).2
    have h2 := (hgI m).1
    push_cast at h1
    dsimp only [η] at h1 h2 ⊢
    linarith
  have hev : ∀ᶠ a in l, ∀ k ∈ Finset.range (K + 1),
      |cdf (μ a : Measure ℝ) (g k) - F (g k)| < δ := by
    rw [Finset.eventually_all]
    intro k _
    have htk := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt h (hgD k)
    exact (htk.eventually (Metric.ball_mem_nhds _ hδ)).mono fun a ha ↦ by
      simpa [Real.dist_eq, F] using ha
  filter_upwards [hev] with a ha
  refine levyDist_le_of_forall_cdf hε fun x ↦ ?_
  set G : ℝ → ℝ := ⇑(cdf (μ a : Measure ℝ))
  have hG_mono := monotone_cdf (μ a : Measure ℝ)
  have hF_mono := monotone_cdf (ν : Measure ℝ)
  have hδε : 3 * δ = ε := by dsimp only [δ]; ring
  have hgrid : ∀ y : ℝ, g 0 ≤ y → y < g K →
      ∃ m : ℕ, m < K ∧ g m ≤ y ∧ y < g (m + 1) := fun y hy0 hyK ↦ by
    classical
    let S : Finset ℕ := (Finset.range (K + 1)).filter (fun k ↦ y < g k)
    have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self K), hyK⟩
    let k : ℕ := S.min' ⟨K, hKS⟩
    have hkS : k ∈ S := Finset.min'_mem S ⟨K, hKS⟩
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkS).1)
    have hyk : y < g k := (Finset.mem_filter.mp hkS).2
    have hk0 : k ≠ 0 := by
      intro hk0
      rw [hk0] at hyk
      exact not_lt_of_ge hy0 hyk
    obtain ⟨m, hkm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hmK : m < K := Nat.lt_of_succ_le (hkm ▸ hk_le)
    have hm_not : m ∉ S := fun hmS ↦
      Nat.lt_irrefl _ ((Nat.lt_succ_self m).trans_le (hkm ▸ Finset.min'_le S m hmS))
    have hmy : g m ≤ y := by
      by_contra hlt
      exact hm_not (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hmK), not_le.mp hlt⟩)
    rw [hkm] at hyk
    exact ⟨m, hmK, hmy, hyk⟩
  constructor
  · by_cases hx0 : x - ε ≤ g 0
    · have h1 : G (x - ε) ≤ G (g 0) := hG_mono hx0
      have h2 : G (g 0) - F (g 0) < δ :=
        (abs_lt.mp (ha 0 (Finset.mem_range.mpr (Nat.zero_lt_succ K)))).2
      linarith [cdf_nonneg (ν : Measure ℝ) x]
    · by_cases hxK : g K ≤ x
      · have h1 : F (g K) ≤ F x := hF_mono hxK
        linarith [cdf_le_one (μ a : Measure ℝ) (x - ε)]
      · obtain ⟨m, hmK, hmx, hxgm1⟩ := hgrid x (by linarith) (not_le.mp hxK)
        have hstep := hg_step m
        have hx_le_gm : x - ε ≤ g m := by linarith
        have h1 : G (x - ε) ≤ G (g m) := hG_mono hx_le_gm
        have h2 : G (g m) - F (g m) < δ :=
          (abs_lt.mp (ha m (Finset.mem_range.mpr (Nat.lt_succ_of_lt hmK)))).2
        have h3 : F (g m) ≤ F x := hF_mono hmx
        linarith
  · by_cases hx0 : x < g 0
    · have h1 : F x ≤ F (g 0) := hF_mono hx0.le
      linarith [cdf_nonneg (μ a : Measure ℝ) (x + ε)]
    · by_cases hxK : g K ≤ x + ε
      · have h1 : G (g K) ≤ G (x + ε) := hG_mono hxK
        have h2 : -(δ) < G (g K) - F (g K) :=
          (abs_lt.mp (ha K (Finset.mem_range.mpr (Nat.lt_succ_self K)))).1
        linarith [cdf_le_one (ν : Measure ℝ) x]
      · obtain ⟨m, hmK, hmx, hxgm1⟩ := hgrid x (not_lt.mp hx0) (by linarith)
        have hstep := hg_step m
        have hgm1_le : g (m + 1) ≤ x + ε := by linarith
        have h1 : F x ≤ F (g (m + 1)) := hF_mono hxgm1.le
        have h2 : -(δ) < G (g (m + 1)) - F (g (m + 1)) :=
          (abs_lt.mp (ha (m + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ hmK)))).1
        have h3 : G (g (m + 1)) ≤ G (x + ε) := hG_mono hgm1_le
        linarith

/-- Weak convergence of real probability measures implies convergence of their Lévy distance to
zero. -/
theorem tendsto_levyDist_zero_of_tendsto {α : Type*} {l : Filter α}
    {μ : α → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} (h : Tendsto μ l (𝓝 ν)) :
    Tendsto (fun a ↦ levyDist (μ a : Measure ℝ) (ν : Measure ℝ)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_levyDist_le_of_tendsto h (half_pos hε)] with a ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (levyDist_nonneg _ _)]
  linarith

private lemma abs_cdf_sub_lt_of_levyDist_lt {μ ν : Measure ℝ} {x ε η : ℝ}
    (hη_pos : 0 < η) (hη_ε : η ≤ ε / 2)
    (hcont : ∀ y : ℝ, |y - x| ≤ η → |cdf ν y - cdf ν x| < ε / 2)
    (hL : levyDist μ ν < η) :
    |cdf μ x - cdf ν x| < ε := by
  have hL' : levyDist ν μ < η := by rwa [levyDist_symm]
  have hboth := forall_cdf_of_levyDist_lt hL' x
  have hc1 : |cdf ν (x - η) - cdf ν x| < ε / 2 :=
    hcont (x - η) (by rw [show x - η - x = -η by ring, abs_neg, abs_of_pos hη_pos])
  have hc2 : |cdf ν (x + η) - cdf ν x| < ε / 2 :=
    hcont (x + η) (by rw [show x + η - x = η by ring, abs_of_pos hη_pos])
  rw [abs_lt] at hc1 hc2 ⊢
  exact ⟨by linarith [hboth.1, hc1.1], by linarith [hboth.2, hc2.2]⟩

private lemma exists_levyDist_lt_mem_of_mem_nhds {ν : ProbabilityMeasure ℝ}
    {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ProbabilityMeasure ℝ,
      levyDist (ρ : Measure ℝ) (ν : Measure ℝ) < δ → ρ ∈ U := by
  by_contra hno
  push Not at hno
  have hex (n : ℕ) : ∃ ρ : ProbabilityMeasure ℝ,
      levyDist (ρ : Measure ℝ) (ν : Measure ℝ) < ((n : ℝ) + 1)⁻¹ ∧ ρ ∉ U :=
    hno ((n : ℝ) + 1)⁻¹ (by positivity)
  choose ρ hρ_lt hρU using hex
  have hL0 : Tendsto (fun n : ℕ ↦ levyDist (ρ n : Measure ℝ) (ν : Measure ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ levyDist_nonneg _ _) (fun n ↦ (hρ_lt n).le)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hcdf : ∀ x : ℝ, ContinuousAt (cdf (ν : Measure ℝ)) x →
      Tendsto (fun n : ℕ ↦ cdf (ρ n : Measure ℝ) x) atTop (𝓝 (cdf (ν : Measure ℝ) x)) := by
    intro x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hc⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
    set η : ℝ := min (δ₁ / 2) (ε / 2)
    have hη : 0 < η := lt_min (half_pos hδ₁) (half_pos hε)
    filter_upwards [hL0.eventually (gt_mem_nhds hη)] with n hn
    rw [Real.dist_eq]
    refine abs_cdf_sub_lt_of_levyDist_lt hη (min_le_right _ _) (fun y hy ↦ ?_) hn
    have hy' : dist y x < δ₁ := by
      rw [Real.dist_eq]
      exact hy.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
    simpa [Real.dist_eq] using hc hy'
  have hρ : Tendsto ρ atTop (𝓝 ν) :=
    ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf.mpr hcdf
  obtain ⟨n, hn⟩ := (hρ.eventually hU).exists
  exact hρU n hn

/-- Convergence of the Lévy distance to zero implies weak convergence of real probability
measures along an arbitrary filter. -/
theorem tendsto_of_tendsto_levyDist_zero {α : Type*} {l : Filter α}
    {μ : α → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : Tendsto (fun a ↦ levyDist (μ a : Measure ℝ) (ν : Measure ℝ)) l (𝓝 0)) :
    Tendsto μ l (𝓝 ν) := by
  rw [tendsto_def]
  intro U hU
  obtain ⟨δ, hδ, hδU⟩ := exists_levyDist_lt_mem_of_mem_nhds hU
  exact (h.eventually (gt_mem_nhds hδ)).mono fun a ha ↦ hδU (μ a) ha

/-- Weak convergence on `ProbabilityMeasure ℝ` is equivalent to convergence of `levyDist` to `0`. -/
theorem tendsto_iff_tendsto_levyDist_zero {α : Type*} {l : Filter α}
    {μ : α → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} :
    Tendsto μ l (𝓝 ν) ↔
      Tendsto (fun a ↦ levyDist (μ a : Measure ℝ) (ν : Measure ℝ)) l (𝓝 0) :=
  ⟨tendsto_levyDist_zero_of_tendsto, tendsto_of_tendsto_levyDist_zero⟩

/-- The Lévy distance is jointly continuous for the weak topology on
`ProbabilityMeasure ℝ × ProbabilityMeasure ℝ`. -/
@[fun_prop]
theorem continuous_levyDist_probabilityMeasure :
    Continuous (fun p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
      levyDist (p.1 : Measure ℝ) (p.2 : Measure ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro q
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
      levyDist (p.1 : Measure ℝ) (q.1 : Measure ℝ)) (𝓝 q) (𝓝 0) :=
    tendsto_levyDist_zero_of_tendsto continuous_fst.continuousAt
  have h2 : Tendsto (fun p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
      levyDist (p.2 : Measure ℝ) (q.2 : Measure ℝ)) (𝓝 q) (𝓝 0) :=
    tendsto_levyDist_zero_of_tendsto continuous_snd.continuousAt
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) (by simpa using h1.add h2)
  rw [Real.norm_eq_abs, abs_le]
  have hsym1 := levyDist_symm (q.2 : Measure ℝ) (p.2 : Measure ℝ)
  have hsym2 := levyDist_symm (q.1 : Measure ℝ) (p.1 : Measure ℝ)
  exact ⟨by linarith [levyDist_triangle (q.1 : Measure ℝ) (p.1 : Measure ℝ) (q.2 : Measure ℝ),
      levyDist_triangle (p.1 : Measure ℝ) (p.2 : Measure ℝ) (q.2 : Measure ℝ)],
    by linarith [levyDist_triangle (p.1 : Measure ℝ) (q.1 : Measure ℝ) (p.2 : Measure ℝ),
      levyDist_triangle (q.1 : Measure ℝ) (q.2 : Measure ℝ) (p.2 : Measure ℝ)]⟩

/-- The Lévy distance is jointly measurable on `ProbabilityMeasure ℝ × ProbabilityMeasure ℝ`. -/
@[fun_prop]
theorem measurable_levyDist_probabilityMeasure :
    Measurable (fun p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
      levyDist (p.1 : Measure ℝ) (p.2 : Measure ℝ)) :=
  continuous_levyDist_probabilityMeasure.measurable

section SpectralMeasurability

private def hermitianPart {n 𝕜 : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜) :
    {B : Matrix n n 𝕜 // B.IsHermitian} :=
  ⟨(2 : 𝕜)⁻¹ • (A + Aᴴ), by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      RCLike.star_def, map_inv₀, map_ofNat, add_comm]⟩

private lemma hermitianPart_eq_of_isHermitian {n 𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    hermitianPart A = ⟨A, hA⟩ := by
  ext i j
  change (2 : 𝕜)⁻¹ * (A i j + Aᴴ i j) = A i j
  rw [hA.eq, ← two_mul, inv_mul_cancel_left₀ (two_ne_zero' 𝕜)]

private lemma measurable_hermitianPart {n 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (hermitianPart : Matrix n n 𝕜 → {B : Matrix n n 𝕜 // B.IsHermitian}) := by
  refine Measurable.subtype_mk (Measurable.of_eval_matrix _ fun i j ↦ ?_)
  change Measurable (fun A : Matrix n n 𝕜 ↦ (2 : 𝕜)⁻¹ * (A i j + star (A j i)))
  exact measurable_const.mul
    (Matrix.measurable_apply.add (continuous_star.measurable.comp Matrix.measurable_apply))

/-- Entrywise almost-everywhere measurability of a Hermitian random matrix implies
almost-everywhere measurability of its empirical spectral measure. -/
theorem aemeasurable_spectralMeasure {Ω n 𝕜 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype n] [DecidableEq n] [Nonempty n] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {M : Ω → Matrix n n 𝕜} (hM : ∀ ω, (M ω).IsHermitian)
    (hM_meas : ∀ i j, AEMeasurable (fun ω ↦ M ω i j) P) :
    AEMeasurable (fun ω ↦ (M ω).spectralMeasure (hM ω)) P := by
  have hM_ae : AEMeasurable M P :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hM_meas i j
  have hmeas : Measurable (fun A : Matrix n n 𝕜 ↦
      (hermitianPart A).val.spectralMeasure (hermitianPart A).property) :=
    Matrix.measurable_spectralMeasure.comp measurable_hermitianPart
  have heq : (fun ω ↦ (M ω).spectralMeasure (hM ω)) =
      fun ω ↦ (hermitianPart (M ω)).val.spectralMeasure (hermitianPart (M ω)).property := by
    funext ω
    simp only [hermitianPart_eq_of_isHermitian (hM ω)]
  rw [heq]
  exact hmeas.comp_aemeasurable hM_ae

/-- Almost-everywhere measurability of the Lévy distance from the empirical spectral measure of an
entrywise `AEMeasurable` Hermitian random matrix to a deterministic probability measure `ν`. -/
theorem aemeasurable_levyDist_spectralMeasure_const {Ω n 𝕜 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype n] [DecidableEq n] [Nonempty n] [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {M : Ω → Matrix n n 𝕜} (hM : ∀ ω, (M ω).IsHermitian)
    (hM_meas : ∀ i j, AEMeasurable (fun ω ↦ M ω i j) P) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    AEMeasurable (fun ω ↦ levyDist ((M ω).spectralMeasure (hM ω) : Measure ℝ) ν) P := by
  let νP : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  exact measurable_levyDist_probabilityMeasure.comp_aemeasurable
    ((aemeasurable_spectralMeasure hM hM_meas).prodMk
      (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ νP) P))

/-- Strong almost-everywhere measurability of the Lévy distance from the empirical spectral
measure of an entrywise `AEMeasurable` Hermitian random matrix to a probability measure `ν`. -/
theorem aestronglyMeasurable_levyDist_spectralMeasure_const {Ω n 𝕜 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype n] [DecidableEq n] [Nonempty n] [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {M : Ω → Matrix n n 𝕜} (hM : ∀ ω, (M ω).IsHermitian)
    (hM_meas : ∀ i j, AEMeasurable (fun ω ↦ M ω i j) P) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    AEStronglyMeasurable (fun ω ↦ levyDist ((M ω).spectralMeasure (hM ω) : Measure ℝ) ν) P :=
  (aemeasurable_levyDist_spectralMeasure_const hM hM_meas ν).aestronglyMeasurable

/-- Almost-everywhere measurability of the Lévy distance between the empirical spectral measures
of two entrywise `AEMeasurable` Hermitian random matrices. -/
theorem aemeasurable_levyDist_spectralMeasure {Ω n₁ n₂ 𝕜 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype n₁] [DecidableEq n₁] [Nonempty n₁]
    [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {M₁ : Ω → Matrix n₁ n₁ 𝕜} {M₂ : Ω → Matrix n₂ n₂ 𝕜}
    (hM₁ : ∀ ω, (M₁ ω).IsHermitian) (hM₂ : ∀ ω, (M₂ ω).IsHermitian)
    (hM₁_meas : ∀ i j, AEMeasurable (fun ω ↦ M₁ ω i j) P)
    (hM₂_meas : ∀ i j, AEMeasurable (fun ω ↦ M₂ ω i j) P) :
    AEMeasurable (fun ω ↦ levyDist ((M₁ ω).spectralMeasure (hM₁ ω) : Measure ℝ)
      ((M₂ ω).spectralMeasure (hM₂ ω) : Measure ℝ)) P :=
  measurable_levyDist_probabilityMeasure.comp_aemeasurable
    ((aemeasurable_spectralMeasure hM₁ hM₁_meas).prodMk
      (aemeasurable_spectralMeasure hM₂ hM₂_meas))

/-- Strong almost-everywhere measurability of the Lévy distance between the empirical spectral
measures of two entrywise `AEMeasurable` Hermitian random matrices. -/
theorem aestronglyMeasurable_levyDist_spectralMeasure {Ω n₁ n₂ 𝕜 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype n₁] [DecidableEq n₁] [Nonempty n₁]
    [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {M₁ : Ω → Matrix n₁ n₁ 𝕜} {M₂ : Ω → Matrix n₂ n₂ 𝕜}
    (hM₁ : ∀ ω, (M₁ ω).IsHermitian) (hM₂ : ∀ ω, (M₂ ω).IsHermitian)
    (hM₁_meas : ∀ i j, AEMeasurable (fun ω ↦ M₁ ω i j) P)
    (hM₂_meas : ∀ i j, AEMeasurable (fun ω ↦ M₂ ω i j) P) :
    AEStronglyMeasurable (fun ω ↦ levyDist ((M₁ ω).spectralMeasure (hM₁ ω) : Measure ℝ)
      ((M₂ ω).spectralMeasure (hM₂ ω) : Measure ℝ)) P :=
  (aemeasurable_levyDist_spectralMeasure hM₁ hM₂ hM₁_meas hM₂_meas).aestronglyMeasurable

end SpectralMeasurability

section TendstoInProbLevy

/-- Varying-space convergence in probability of `levyDist` implies weak convergence in probability
of empirical spectral measures. -/
theorem tendstoSpectralDistributionInProb_of_levyDist
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Nonempty (ι n)] {𝕜 : Type*} [RCLike 𝕜] {M : ∀ n, Ω n → Matrix (ι n) (ι n) 𝕜}
    (hM : ∀ n ω, (M n ω).IsHermitian) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL : ∀ {δ : ℝ}, 0 < δ → Tendsto (fun n ↦ (P n).real {ω : Ω n |
      δ ≤ levyDist ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) μ}) atTop (𝓝 0)) :
    TendstoSpectralDistributionInProb P M hM μ := by
  rw [tendstoSpectralDistributionInProb_iff_levyProkhorov]
  intro ε hε
  let μP : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  have hU : {ν : ProbabilityMeasure ℝ | levyProkhorovDist (ν : Measure ℝ) μ < ε} ∈ 𝓝 μP := by
    refine (((LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := ℝ)).tendsto μP).eventually
      (Metric.ball_mem_nhds _ hε)).mono fun ν hν ↦ ?_
    simpa [LevyProkhorov.dist_probabilityMeasure_def, μP] using hν
  obtain ⟨δ, hδ, hδU⟩ := exists_levyDist_lt_mem_of_mem_nhds hU
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (fun ω hω ↦ ?_)
    (measure_ne_top (P n) _)) (hL hδ)
  by_contra hlt
  simp only [Set.mem_ofPred_eq, not_le] at hlt
  exact not_lt_of_ge (show ε ≤ levyProkhorovDist _ μ from hω) (hδU _ hlt)

/-- Equivalence between varying-space empirical spectral convergence in probability and
convergence in probability of `levyDist`. -/
theorem tendstoSpectralDistributionInProb_iff_levyDist
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Nonempty (ι n)] {𝕜 : Type*} [RCLike 𝕜] {M : ∀ n, Ω n → Matrix (ι n) (ι n) 𝕜}
    (hM : ∀ n ω, (M n ω).IsHermitian) {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    TendstoSpectralDistributionInProb P M hM μ ↔
      ∀ {δ : ℝ}, 0 < δ → Tendsto (fun n ↦ (P n).real {ω : Ω n |
        δ ≤ levyDist ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) μ}) atTop (𝓝 0) := by
  refine ⟨fun hlim {δ} hδ ↦ ?_, tendstoSpectralDistributionInProb_of_levyDist hM⟩
  rw [tendstoSpectralDistributionInProb_iff_levyProkhorov] at hlim
  let μP : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  have hcont : Continuous (fun q : LevyProkhorov (ProbabilityMeasure ℝ) ↦
      levyDist ((LevyProkhorov.toMeasure q : ProbabilityMeasure ℝ) : Measure ℝ) μ) :=
    continuous_levyDist_probabilityMeasure.comp
      (LevyProkhorov.continuous_toMeasure_probabilityMeasure.prodMk
        (continuous_const (y := μP)))
  obtain ⟨η, hη, hη_lt⟩ := Metric.continuousAt_iff.mp
    (hcont.continuousAt (x := LevyProkhorov.ofMeasure μP)) δ hδ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (fun ω hω ↦ ?_)
    (measure_ne_top (P n) _)) (hlim hη)
  by_contra hlt
  simp only [Set.mem_ofPred_eq, not_le] at hlt
  have hdist : dist (LevyProkhorov.ofMeasure ((M n ω).spectralMeasure (hM n ω)))
      (LevyProkhorov.ofMeasure μP) < η := by
    simpa [LevyProkhorov.dist_probabilityMeasure_def, μP] using hlt
  have hval : dist (levyDist ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) μ)
      (levyDist μ μ) < δ := hη_lt hdist
  rw [levyDist_self, Real.dist_eq, sub_zero, abs_of_nonneg (levyDist_nonneg _ _)] at hval
  exact not_lt_of_ge (show δ ≤ _ from hω) hval

/-- On a finite measure space `(Ω, P)`, `TendstoInMeasure` of the empirical spectral Lévy distance
to `0` implies `TendstoSpectralDistributionInProb`. -/
theorem tendstoSpectralDistributionInProb_of_tendstoInMeasure_levyDist
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    {𝕜 : Type*} [RCLike 𝕜] {M : ∀ n, Ω → Matrix (ι n) (ι n) 𝕜}
    (hM : ∀ n ω, (M n ω).IsHermitian) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL : TendstoInMeasure P
      (fun n ω ↦ levyDist ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) μ) atTop 0) :
    TendstoSpectralDistributionInProb (fun _ ↦ P) M hM μ := by
  refine tendstoSpectralDistributionInProb_of_levyDist hM fun {δ} hδ ↦ ?_
  have h := (tendstoInMeasure_iff_measureReal_norm.mp hL) δ hδ
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (levyDist_nonneg _ _)] using h

/-- On a finite measure space `(Ω, P)`, `TendstoSpectralDistributionInProb` implies
`TendstoInMeasure` of the empirical spectral Lévy distance to `0`. -/
theorem tendstoInMeasure_levyDist_of_tendstoSpectralDistributionInProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    {𝕜 : Type*} [RCLike 𝕜] {M : ∀ n, Ω → Matrix (ι n) (ι n) 𝕜}
    (hM : ∀ n ω, (M n ω).IsHermitian) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hlim : TendstoSpectralDistributionInProb (fun _ ↦ P) M hM μ) :
    TendstoInMeasure P
      (fun n ω ↦ levyDist ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) μ) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have h := (tendstoSpectralDistributionInProb_iff_levyDist hM).mp hlim hε
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (levyDist_nonneg _ _)] using h

/-- Equivalence on a finite measure space `(Ω, P)` between `TendstoSpectralDistributionInProb` and
`TendstoInMeasure` of the empirical spectral Lévy distance to `0`. -/
theorem tendstoSpectralDistributionInProb_iff_tendstoInMeasure_levyDist
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    {𝕜 : Type*} [RCLike 𝕜] {M : ∀ n, Ω → Matrix (ι n) (ι n) 𝕜}
    (hM : ∀ n ω, (M n ω).IsHermitian) {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    TendstoSpectralDistributionInProb (fun _ ↦ P) M hM μ ↔
      TendstoInMeasure P
        (fun n ω ↦ levyDist ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) μ) atTop 0 :=
  ⟨tendstoInMeasure_levyDist_of_tendstoSpectralDistributionInProb hM,
    tendstoSpectralDistributionInProb_of_tendstoInMeasure_levyDist hM⟩

/-- Convergence in measure of the empirical spectral Lévy distance to `0` implies convergence in
measure of the empirical spectral CDF at every continuity point `x` of `cdf μ`. -/
theorem tendstoInMeasure_cdf_spectralMeasure_of_tendstoInMeasure_levyDist
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    {𝕜 : Type*} [RCLike 𝕜] {M : ∀ n, Ω → Matrix (ι n) (ι n) 𝕜}
    (hM : ∀ n ω, (M n ω).IsHermitian) {μ : Measure ℝ}
    (hL : TendstoInMeasure P
      (fun n ω ↦ levyDist ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) μ) atTop 0)
    {x : ℝ} (hx : ContinuousAt (cdf μ) x) :
    TendstoInMeasure P
      (fun n ω ↦ cdf ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) x)
      atTop (fun _ ↦ cdf μ x) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hL ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hc⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
  set η : ℝ := min (δ₁ / 2) (ε / 2)
  have hη : 0 < η := lt_min (half_pos hδ₁) (half_pos hε)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (fun ω hω ↦ ?_)
    (measure_ne_top P _)) (hL η hη)
  by_contra hlt
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (levyDist_nonneg _ _), not_le] at hlt
  have hcdf_lt : |cdf ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) x - cdf μ x| < ε := by
    refine abs_cdf_sub_lt_of_levyDist_lt hη (min_le_right _ _) (fun y hy ↦ ?_) hlt
    have hy' : dist y x < δ₁ := by
      rw [Real.dist_eq]
      exact hy.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
    simpa [Real.dist_eq] using hc hy'
  have hω' : ε ≤ |cdf ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) x - cdf μ x| := by
    simpa [Real.norm_eq_abs] using hω
  exact not_lt_of_ge hω' hcdf_lt

/-- Empirical spectral convergence in probability implies convergence in measure of the empirical
spectral CDF at every continuity point `x` of `cdf μ`. -/
theorem tendstoInMeasure_cdf_spectralMeasure_of_tendstoSpectralDistributionInProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    {𝕜 : Type*} [RCLike 𝕜] {M : ∀ n, Ω → Matrix (ι n) (ι n) 𝕜}
    (hM : ∀ n ω, (M n ω).IsHermitian) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hlim : TendstoSpectralDistributionInProb (fun _ ↦ P) M hM μ)
    {x : ℝ} (hx : ContinuousAt (cdf μ) x) :
    TendstoInMeasure P
      (fun n ω ↦ cdf ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) x)
      atTop (fun _ ↦ cdf μ x) :=
  tendstoInMeasure_cdf_spectralMeasure_of_tendstoInMeasure_levyDist hM
    (tendstoInMeasure_levyDist_of_tendstoSpectralDistributionInProb hM hlim) hx

end TendstoInProbLevy

end PaperLib.ProbabilityTheory

/-! ### 2. Bai's Gram-matrix $L^4$ Lévy distance inequality -/

namespace PaperLib.Matrix

/-- **Hermitian `L¹` eigenvalue bound for the squared Lévy distance.** For `m × m` Hermitian
matrices `A` and `B`, the squared Lévy distance between their empirical spectral measures is
bounded by the normalized `ℓ¹` distance between their decreasingly sorted eigenvalues. -/
theorem levyDist_spectralMeasure_sq_le {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [RCLike 𝕜] (A B : Matrix m m 𝕜) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ProbabilityTheory.levyDist (A.spectralMeasure hA : Measure ℝ)
        (B.spectralMeasure hB : Measure ℝ) ^ 2 ≤
      (Fintype.card m : ℝ)⁻¹ * ∑ i, |hA.eigenvalues₀ i - hB.eigenvalues₀ i| := by
  set S : ℝ := (Fintype.card m : ℝ)⁻¹ * ∑ i, |hA.eigenvalues₀ i - hB.eigenvalues₀ i|
  have hm_pos : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos (α := m)
  have hS_nonneg : 0 ≤ S :=
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
  · have hsum0 : ∑ i, |hA.eigenvalues₀ i - hB.eigenvalues₀ i| = 0 := by
      have := mul_eq_zero.mp hS0.symm
      exact this.resolve_left (inv_ne_zero hm_pos.ne')
    have heig : hA.eigenvalues₀ = hB.eigenvalues₀ := by
      funext i
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _).mp hsum0 i
        (Finset.mem_univ i)
      exact sub_eq_zero.mp (abs_eq_zero.mp hi0)
    have hspec : A.spectralMeasure hA = B.spectralMeasure hB := by
      rw [spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
        spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀, heig]
    rw [hspec, ProbabilityTheory.levyDist_self, ← hS0]
    norm_num
  · set y : ℝ := Real.sqrt S
    have hy_pos : 0 < y := Real.sqrt_pos.mpr hS_pos
    let π : Measure (ℝ × ℝ) := (spectralCoupling A B hA hB : Measure (ℝ × ℝ))
    set E : Set (ℝ × ℝ) := {p : ℝ × ℝ | y < |p.1 - p.2|}
    have hE_meas : MeasurableSet E :=
      measurableSet_lt measurable_const
        (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
    have hπE : π E = (Fintype.card m : ℝ≥0∞)⁻¹ *
        ∑ i, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (hA.eigenvalues₀ i, hB.eigenvalues₀ i) := by
      rw [← lintegral_indicator_one hE_meas, lintegral_spectralCoupling]
    have hπ_real : π.real E = (Fintype.card m : ℝ)⁻¹ *
        ∑ i, E.indicator (1 : ℝ × ℝ → ℝ) (hA.eigenvalues₀ i, hB.eigenvalues₀ i) := by
      rw [Measure.real, hπE, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun i _ ↦ by
          by_cases hi : (hA.eigenvalues₀ i, hB.eigenvalues₀ i) ∈ E <;> simp [hi])]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : (hA.eigenvalues₀ i, hB.eigenvalues₀ i) ∈ E <;> simp [hi]
    have hmarkov : y * π.real E ≤ S := by
      rw [hπ_real, ← mul_assoc, mul_comm y, mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hm_pos.le)
      by_cases hi : (hA.eigenvalues₀ i, hB.eigenvalues₀ i) ∈ E
      · simp only [Set.indicator_of_mem hi, Pi.one_apply, mul_one]
        exact ( show y < |hA.eigenvalues₀ i - hB.eigenvalues₀ i| from hi ).le
      · simp only [Set.indicator_of_notMem hi, mul_zero]
        exact abs_nonneg _
    have hprob : π.real E ≤ y := by
      have hy2 : y * π.real E ≤ y * y := by
        calc y * π.real E ≤ S := hmarkov
          _ = y ^ 2 := (Real.sq_sqrt hS_nonneg).symm
          _ = y * y := sq y
      exact le_of_mul_le_mul_left hy2 hy_pos
    have hL : ProbabilityTheory.levyDist (A.spectralMeasure hA : Measure ℝ)
        (B.spectralMeasure hB : Measure ℝ) ≤ y := by
      have hc := ProbabilityTheory.levyDist_le_of_coupling
        (by simpa [Measure.fst, π] using fst_spectralCoupling A B hA hB)
        (by simpa [Measure.snd, π] using snd_spectralCoupling A B hA hB)
        hy_pos.le hprob
      rwa [max_self] at hc
    calc ProbabilityTheory.levyDist (A.spectralMeasure hA : Measure ℝ)
          (B.spectralMeasure hB : Measure ℝ) ^ 2
        ≤ y ^ 2 := pow_le_pow_left₀ (ProbabilityTheory.levyDist_nonneg _ _) hL 2
      _ = S := Real.sq_sqrt hS_nonneg

private lemma sqrt_eigenvalues₀_mul_conjTranspose_self {m n 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [RCLike 𝕜] (A : Matrix m n 𝕜) (i : Fin (Fintype.card m)) :
    Real.sqrt ((isHermitian_mul_conjTranspose_self A).eigenvalues₀ i) =
      (toEuclideanLin A).singularValues i := by
  have hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 m) = Fintype.card m := finrank_euclideanSpace
  have hop : toEuclideanLin A ∘ₗ LinearMap.adjoint (toEuclideanLin A) =
      toEuclideanLin (A * Aᴴ) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact (toLpLin_mul_same 2 A Aᴴ).symm
  have hsq : (toEuclideanLin A).singularValues i ^ 2 =
      (isHermitian_mul_conjTranspose_self A).eigenvalues₀ i := by
    rw [(toEuclideanLin A).sq_singularValues_eq_eigenvalues_self_comp_adjoint hm i.isLt]
    simp only [Matrix.IsHermitian.eigenvalues₀]
    exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr hop _ _ hm) i
  rw [← hsq, Real.sqrt_sq ((toEuclideanLin A).singularValues_nonneg i)]

private lemma re_trace_mul_conjTranspose_self_eq_frobenius_norm_sq {m n 𝕜 : Type*}
    [Fintype m] [Fintype n] [RCLike 𝕜] (D : Matrix m n 𝕜) :
    RCLike.re (D * Dᴴ).trace = (open scoped Matrix.Norms.Frobenius in ‖D‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  have htr : (D * Dᴴ).trace = ⟪Dᴴ, Dᴴ⟫_𝕜 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_conjTranspose]
  rw [htr, ← norm_sq_eq_re_inner, frobenius_norm_conjTranspose]

private lemma sum_eigenvalues₀_eq_re_trace {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [RCLike 𝕜] (H : Matrix m m 𝕜) (hH : H.IsHermitian) :
    ∑ i, hH.eigenvalues₀ i = RCLike.re H.trace := by
  have hm : (Fintype.card m : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := m)).ne'
  have h1 := integral_pow_spectralMeasure H hH 1
  have h2 := integral_spectralMeasure_eq_sum_eigenvalues₀ H hH (fun x : ℝ ↦ x ^ 1)
  simp only [pow_one, smul_eq_mul] at h1 h2
  have heq := h2.symm.trans h1
  exact mul_left_cancel₀ (inv_ne_zero hm) heq

/-- **Bai's Gram-matrix $L^4$ Lévy distance inequality.** For rectangular matrices
`A, B : Matrix m n 𝕜` with `m` nonempty, the fourth power of the Lévy distance between the
empirical spectral measures of `A * Aᴴ` and `B * Bᴴ` is bounded by
`(2 / (card m) ^ 2) * Re tr((A - B)(A - B)ᴴ) * Re tr(A Aᴴ + B Bᴴ)`. -/
theorem levyDist_spectralMeasure_mul_conjTranspose_pow_four_le
    {m n 𝕜 : Type*} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n]
    [RCLike 𝕜] (A B : Matrix m n 𝕜) :
    ProbabilityTheory.levyDist
        ((A * Aᴴ).spectralMeasure (Matrix.isHermitian_mul_conjTranspose_self A) : Measure ℝ)
        ((B * Bᴴ).spectralMeasure (Matrix.isHermitian_mul_conjTranspose_self B) : Measure ℝ) ^ 4 ≤
      (2 / (Fintype.card m : ℝ) ^ 2) *
        RCLike.re ((A - B) * (A - B)ᴴ).trace *
        RCLike.re (A * Aᴴ + B * Bᴴ).trace := by
  classical
  open scoped Matrix.Norms.Frobenius in
  set hAA := Matrix.isHermitian_mul_conjTranspose_self A
  set hBB := Matrix.isHermitian_mul_conjTranspose_self B
  have hL2 := levyDist_spectralMeasure_sq_le (A * Aᴴ) (B * Bᴴ) hAA hBB
  have hfac (i : Fin (Fintype.card m)) :
      |hAA.eigenvalues₀ i - hBB.eigenvalues₀ i| =
        |Real.sqrt (hAA.eigenvalues₀ i) - Real.sqrt (hBB.eigenvalues₀ i)| *
          (Real.sqrt (hAA.eigenvalues₀ i) + Real.sqrt (hBB.eigenvalues₀ i)) := by
    have ha : 0 ≤ hAA.eigenvalues₀ i := (posSemidef_self_mul_conjTranspose A).eigenvalues₀_nonneg i
    have hb : 0 ≤ hBB.eigenvalues₀ i := (posSemidef_self_mul_conjTranspose B).eigenvalues₀_nonneg i
    have hdiff : hAA.eigenvalues₀ i - hBB.eigenvalues₀ i =
        (Real.sqrt (hAA.eigenvalues₀ i) - Real.sqrt (hBB.eigenvalues₀ i)) *
          (Real.sqrt (hAA.eigenvalues₀ i) + Real.sqrt (hBB.eigenvalues₀ i)) := by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs : (∑ i, |hAA.eigenvalues₀ i - hBB.eigenvalues₀ i|) ^ 2 ≤
      (∑ i, (Real.sqrt (hAA.eigenvalues₀ i) - Real.sqrt (hBB.eigenvalues₀ i)) ^ 2) *
        (∑ i, (Real.sqrt (hAA.eigenvalues₀ i) + Real.sqrt (hBB.eigenvalues₀ i)) ^ 2) := by
    simp_rw [hfac, ← sq_abs (Real.sqrt (hAA.eigenvalues₀ _) - Real.sqrt (hBB.eigenvalues₀ _))]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hsing_le : ∑ i, (Real.sqrt (hAA.eigenvalues₀ i) - Real.sqrt (hBB.eigenvalues₀ i)) ^ 2 ≤
      RCLike.re ((A - B) * (A - B)ᴴ).trace := by
    simp_rw [sqrt_eigenvalues₀_mul_conjTranspose_self]
    rw [re_trace_mul_conjTranspose_self_eq_frobenius_norm_sq (A - B)]
    exact sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq A B
  have hsum_le : ∑ i, (Real.sqrt (hAA.eigenvalues₀ i) + Real.sqrt (hBB.eigenvalues₀ i)) ^ 2 ≤
      2 * RCLike.re (A * Aᴴ + B * Bᴴ).trace := by
    calc ∑ i, (Real.sqrt (hAA.eigenvalues₀ i) + Real.sqrt (hBB.eigenvalues₀ i)) ^ 2
        ≤ ∑ i, 2 * (hAA.eigenvalues₀ i + hBB.eigenvalues₀ i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have ha := (posSemidef_self_mul_conjTranspose A).eigenvalues₀_nonneg i
          have hb := (posSemidef_self_mul_conjTranspose B).eigenvalues₀_nonneg i
          nlinarith [sq_nonneg (Real.sqrt (hAA.eigenvalues₀ i) - Real.sqrt (hBB.eigenvalues₀ i)),
            Real.sq_sqrt ha, Real.sq_sqrt hb]
      _ = 2 * ((∑ i, hAA.eigenvalues₀ i) + ∑ i, hBB.eigenvalues₀ i) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * RCLike.re (A * Aᴴ + B * Bᴴ).trace := by
          rw [sum_eigenvalues₀_eq_re_trace (A * Aᴴ) hAA,
            sum_eigenvalues₀_eq_re_trace (B * Bᴴ) hBB, Matrix.trace_add, map_add]
  have hprod_le : (∑ i, |hAA.eigenvalues₀ i - hBB.eigenvalues₀ i|) ^ 2 ≤
      2 * RCLike.re ((A - B) * (A - B)ᴴ).trace * RCLike.re (A * Aᴴ + B * Bᴴ).trace := by
    have h1_nn : 0 ≤ ∑ i,
        (Real.sqrt (hAA.eigenvalues₀ i) - Real.sqrt (hBB.eigenvalues₀ i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have htr_nn : 0 ≤ RCLike.re ((A - B) * (A - B)ᴴ).trace := h1_nn.trans hsing_le
    have hmul := mul_le_mul hsing_le hsum_le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) htr_nn
    linarith [hcs]
  have hL4 : ProbabilityTheory.levyDist ((A * Aᴴ).spectralMeasure hAA : Measure ℝ)
      ((B * Bᴴ).spectralMeasure hBB : Measure ℝ) ^ 4 =
      (ProbabilityTheory.levyDist ((A * Aᴴ).spectralMeasure hAA : Measure ℝ)
        ((B * Bᴴ).spectralMeasure hBB : Measure ℝ) ^ 2) ^ 2 := by ring
  rw [hL4]
  calc (ProbabilityTheory.levyDist ((A * Aᴴ).spectralMeasure hAA : Measure ℝ)
          ((B * Bᴴ).spectralMeasure hBB : Measure ℝ) ^ 2) ^ 2
      ≤ ((Fintype.card m : ℝ)⁻¹ * ∑ i, |hAA.eigenvalues₀ i - hBB.eigenvalues₀ i|) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hL2 2
    _ = ((Fintype.card m : ℝ) ^ 2)⁻¹ * (∑ i, |hAA.eigenvalues₀ i - hBB.eigenvalues₀ i|) ^ 2 := by
        rw [mul_pow, inv_pow]
    _ ≤ ((Fintype.card m : ℝ) ^ 2)⁻¹ *
          (2 * RCLike.re ((A - B) * (A - B)ᴴ).trace * RCLike.re (A * Aᴴ + B * Bᴴ).trace) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (2 / (Fintype.card m : ℝ) ^ 2) *
          RCLike.re ((A - B) * (A - B)ᴴ).trace *
          RCLike.re (A * Aᴴ + B * Bᴴ).trace := by ring

/-! ### 3. Column normalization and weighted Gram trace bounds -/

section NormalizeCols

/-- Euclidean `ℓ²` column normalization of a rectangular matrix `A : Matrix m n 𝕜`: each entry in
column `j` is divided by the Euclidean norm of column `j` (mapping zero columns to zero via
`0⁻¹ = 0`). -/
def normalizeCols {m n 𝕜 : Type*} [Fintype m] [RCLike 𝕜] (A : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  Matrix.of fun i j ↦ ((‖WithLp.toLp 2 (fun r ↦ A r j)‖ : ℝ) : 𝕜)⁻¹ * A i j

/-- Definitional unfolding of `PaperLib.Matrix.normalizeCols`. -/
theorem normalizeCols_def {m n 𝕜 : Type*} [Fintype m] [RCLike 𝕜] (A : Matrix m n 𝕜) :
    normalizeCols A =
      Matrix.of fun i j ↦ ((‖WithLp.toLp 2 (fun r ↦ A r j)‖ : ℝ) : 𝕜)⁻¹ * A i j := by
  rw [normalizeCols]

@[simp, grind =]
theorem normalizeCols_apply {m n 𝕜 : Type*} [Fintype m] [RCLike 𝕜] (A : Matrix m n 𝕜)
    (i : m) (j : n) :
    normalizeCols A i j = ((‖WithLp.toLp 2 (fun r ↦ A r j)‖ : ℝ) : 𝕜)⁻¹ * A i j := by
  rw [normalizeCols, Matrix.of_apply]

/-- Column normalization sends the zero matrix to zero. -/
@[simp]
theorem normalizeCols_zero {m n 𝕜 : Type*} [Fintype m] [RCLike 𝕜] :
    normalizeCols (0 : Matrix m n 𝕜) = 0 := by
  ext i j
  simp

private lemma trace_mul_diagonal_mul_conjTranspose {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (X : Matrix m n 𝕜) (Λ : n → 𝕜) :
    (X * Matrix.diagonal Λ * Xᴴ).trace =
      ∑ j : n, Λ j * ((‖WithLp.toLp 2 (fun i : m ↦ X i j)‖ ^ 2 : ℝ) : 𝕜) := by
  have hdiag (i : m) : (X * Matrix.diagonal Λ * Xᴴ) i i =
      ∑ j : n, Λ j * ((‖X i j‖ ^ 2 : ℝ) : 𝕜) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, RCLike.star_def,
      mul_comm (X i j) (Λ j), mul_assoc, RCLike.mul_conj, RCLike.ofReal_pow]
  simp_rw [Matrix.trace, Matrix.diag_apply, hdiag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
  push_cast
  rfl

private lemma norm_sq_col_sub_normalizeCols_of_ne_zero {m n 𝕜 : Type*} [Fintype m] [RCLike 𝕜]
    (A : Matrix m n 𝕜) {j : n} (hj : (fun i : m ↦ A i j) ≠ 0) :
    ‖WithLp.toLp 2 (fun i : m ↦
        (((Real.sqrt (Fintype.card m : ℝ) : 𝕜)⁻¹ • A - normalizeCols A) i j))‖ ^ 2 =
      (‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ / Real.sqrt (Fintype.card m : ℝ) - 1) ^ 2 := by
  set c : EuclideanSpace 𝕜 m := WithLp.toLp 2 (fun i : m ↦ A i j)
  have hc_ne : c ≠ 0 := fun h0 ↦ hj (congrArg WithLp.ofLp h0)
  have hr_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc_ne
  set s : ℝ := (Real.sqrt (Fintype.card m : ℝ))⁻¹ - ‖c‖⁻¹
  have hcol : WithLp.toLp 2 (fun i : m ↦
      (((Real.sqrt (Fintype.card m : ℝ) : 𝕜)⁻¹ • A - normalizeCols A) i j)) =
      (s : 𝕜) • c := by
    ext i
    change (Real.sqrt (Fintype.card m : ℝ) : 𝕜)⁻¹ * A i j - normalizeCols A i j = (s : 𝕜) * A i j
    rw [normalizeCols_apply]
    dsimp only [c, s]
    push_cast
    ring
  rw [hcol, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
  have hs_mul : s * ‖c‖ = ‖c‖ / Real.sqrt (Fintype.card m : ℝ) - 1 := by
    dsimp only [s]
    rw [sub_mul, inv_mul_cancel₀ hr_ne, div_eq_inv_mul]
  rw [← mul_pow, hs_mul]

/-- **Weighted Gram trace identity for column normalization.** When every column of
`A : Matrix m n 𝕜` is nonzero, the weighted Gram trace of `(√(card m))⁻¹ • A - normalizeCols A`
against `Matrix.diagonal Λ` decomposes linearly into squared-norm and norm deviations from `1`. -/
theorem trace_sub_normalizeCols_mul_diagonal {m n 𝕜 : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [RCLike 𝕜] (A : Matrix m n 𝕜)
    (hcol : ∀ j : n, (fun i : m ↦ A i j) ≠ 0) (Λ : n → 𝕜) :
    (((Real.sqrt (Fintype.card m : ℝ) : 𝕜)⁻¹ • A - normalizeCols A) *
        Matrix.diagonal Λ *
        ((Real.sqrt (Fintype.card m : ℝ) : 𝕜)⁻¹ • A - normalizeCols A)ᴴ).trace =
      (∑ j : n, Λ j *
          (((‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 / (Fintype.card m : ℝ) - 1 : ℝ) : 𝕜))) -
        2 * (∑ j : n, Λ j *
          (((‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ /
            Real.sqrt (Fintype.card m : ℝ) - 1 : ℝ) : 𝕜))) := by
  rw [trace_mul_diagonal_mul_conjTranspose, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_sq_col_sub_normalizeCols_of_ne_zero A (hcol j)]
  have hsq : (‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ / Real.sqrt (Fintype.card m : ℝ)) ^ 2 =
      ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 / (Fintype.card m : ℝ) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have halg : (‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ / Real.sqrt (Fintype.card m : ℝ) - 1) ^ 2 =
      (‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 / (Fintype.card m : ℝ) - 1) -
        2 * (‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ / Real.sqrt (Fintype.card m : ℝ) - 1) := by
    nlinarith [hsq]
  rw [halg]
  push_cast
  ring

/-- **Unconditional weighted Gram trace bound for column normalization.** Even when some columns of
`A : Matrix m n 𝕜` vanish, for nonnegative weights `τ : n → ℝ` the weighted Gram trace of
`(√(card m))⁻¹ • A - normalizeCols A` is bounded by
`∑ j, τ j * |‖col_j A‖₂ ^ 2 / card m - 1|`. -/
theorem norm_trace_sub_normalizeCols_mul_diagonal_le {m n 𝕜 : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] [RCLike 𝕜] (A : Matrix m n 𝕜) {τ : n → ℝ} (hτ : ∀ j, 0 ≤ τ j) :
    ‖(((Real.sqrt (Fintype.card m : ℝ) : 𝕜)⁻¹ • A - normalizeCols A) *
        Matrix.diagonal (fun j ↦ (τ j : 𝕜)) *
        ((Real.sqrt (Fintype.card m : ℝ) : 𝕜)⁻¹ • A - normalizeCols A)ᴴ).trace‖ ≤
      ∑ j : n, τ j * |‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 / (Fintype.card m : ℝ) - 1| := by
  rw [trace_mul_diagonal_mul_conjTranspose]
  have hcast : (∑ j : n, (τ j : 𝕜) *
      ((‖WithLp.toLp 2 (fun i : m ↦
        (((Real.sqrt (Fintype.card m : ℝ) : 𝕜)⁻¹ • A - normalizeCols A) i j))‖ ^ 2 : ℝ) : 𝕜)) =
      ((∑ j : n, τ j * ‖WithLp.toLp 2 (fun i : m ↦
        (((Real.sqrt (Fintype.card m : ℝ) : 𝕜)⁻¹ • A - normalizeCols A) i j))‖ ^ 2 : ℝ) : 𝕜) := by
    push_cast; rfl
  rw [hcast, RCLike.norm_ofReal,
    abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hτ j) (sq_nonneg _))]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hτ j)
  by_cases hj : (fun i : m ↦ A i j) = 0
  · have hA0 (i : m) : A i j = 0 := congrFun hj i
    have hX0 : WithLp.toLp 2 (fun i : m ↦
        (((Real.sqrt (Fintype.card m : ℝ) : 𝕜)⁻¹ • A - normalizeCols A) i j)) = 0 := by
      ext i; simp [hA0]
    have hc0 : WithLp.toLp 2 (fun i : m ↦ A i j) = 0 := by ext i; simp [hA0]
    rw [hX0, hc0, norm_zero]
    norm_num
  · rw [norm_sq_col_sub_normalizeCols_of_ne_zero A hj]
    set t : ℝ := ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ / Real.sqrt (Fintype.card m : ℝ)
    have ht_nn : 0 ≤ t := by positivity
    have ht_sq : t ^ 2 = ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 / (Fintype.card m : ℝ) := by
      dsimp only [t]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [← ht_sq]
    rcases le_or_gt 1 t with ht1 | ht1
    · rw [abs_of_nonneg (by nlinarith : 0 ≤ t ^ 2 - 1)]
      nlinarith
    · rw [abs_of_nonpos (by nlinarith : t ^ 2 - 1 ≤ 0)]
      nlinarith

private lemma norm_sq_col_normalizeCols {m n 𝕜 : Type*} [Fintype m] [RCLike 𝕜]
    (A : Matrix m n 𝕜) (j : n) :
    ‖WithLp.toLp 2 (fun i : m ↦ normalizeCols A i j)‖ ^ 2 =
      if (fun i : m ↦ A i j) = 0 then 0 else 1 := by
  classical
  split_ifs with hj
  · have h0 : WithLp.toLp 2 (fun i : m ↦ normalizeCols A i j) = 0 := by
      ext i
      have hAi : A i j = 0 := by simpa only [Pi.zero_apply] using congrFun hj i
      simp [hAi]
    rw [h0, norm_zero, sq, mul_zero]
  · set c : EuclideanSpace 𝕜 m := WithLp.toLp 2 (fun i : m ↦ A i j)
    have hc_ne : c ≠ 0 := fun h0 ↦ hj (congrArg WithLp.ofLp h0)
    have hr_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc_ne
    have hcol : WithLp.toLp 2 (fun i : m ↦ normalizeCols A i j) = ((‖c‖⁻¹ : ℝ) : 𝕜) • c := by
      ext i
      change normalizeCols A i j = ((‖c‖⁻¹ : ℝ) : 𝕜) * A i j
      rw [normalizeCols_apply, RCLike.ofReal_inv]
    rw [hcol, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ hr_ne, one_pow]

/-- For nonnegative weights `τ : n → ℝ`, the real part of the weighted Gram trace of
`normalizeCols A` is nonnegative. -/
theorem re_trace_normalizeCols_mul_diagonal_nonneg {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (A : Matrix m n 𝕜) {τ : n → ℝ} (hτ : ∀ j, 0 ≤ τ j) :
    0 ≤ RCLike.re (normalizeCols A * Matrix.diagonal (fun j ↦ (τ j : 𝕜)) *
      (normalizeCols A)ᴴ).trace := by
  rw [trace_mul_diagonal_mul_conjTranspose, map_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [← RCLike.ofReal_mul, RCLike.ofReal_re]
  exact mul_nonneg (hτ j) (sq_nonneg _)

/-- For nonnegative weights `τ : n → ℝ`, the real part of the weighted Gram trace of
`normalizeCols A` is at most `∑ j, τ j` (unconditionally, even if columns vanish). -/
theorem re_trace_normalizeCols_mul_diagonal_le {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (A : Matrix m n 𝕜) {τ : n → ℝ} (hτ : ∀ j, 0 ≤ τ j) :
    RCLike.re (normalizeCols A * Matrix.diagonal (fun j ↦ (τ j : 𝕜)) *
      (normalizeCols A)ᴴ).trace ≤ ∑ j : n, τ j := by
  classical
  rw [trace_mul_diagonal_mul_conjTranspose, map_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← RCLike.ofReal_mul, RCLike.ofReal_re, norm_sq_col_normalizeCols]
  split_ifs <;> nlinarith [hτ j]

/-- When every column of `A` is nonzero, the weighted Gram trace of `normalizeCols A` against
`Matrix.diagonal Λ` equals `∑ j, Λ j`. -/
theorem trace_normalizeCols_mul_diagonal_of_ne_zero {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (A : Matrix m n 𝕜) (hcol : ∀ j : n, (fun i : m ↦ A i j) ≠ 0)
    (Λ : n → 𝕜) :
    (normalizeCols A * Matrix.diagonal Λ * (normalizeCols A)ᴴ).trace = ∑ j : n, Λ j := by
  classical
  rw [trace_mul_diagonal_mul_conjTranspose]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_sq_col_normalizeCols, ite_eq_right (hcol j), RCLike.ofReal_one, mul_one]

/-- When every column of `A` is nonzero, the real part of the real-weighted Gram trace of
`normalizeCols A` equals `∑ j, τ j`. -/
theorem re_trace_normalizeCols_mul_diagonal_of_ne_zero {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (A : Matrix m n 𝕜) (hcol : ∀ j : n, (fun i : m ↦ A i j) ≠ 0)
    (τ : n → ℝ) :
    RCLike.re (normalizeCols A * Matrix.diagonal (fun j ↦ (τ j : 𝕜)) *
      (normalizeCols A)ᴴ).trace = ∑ j : n, τ j := by
  rw [trace_normalizeCols_mul_diagonal_of_ne_zero A hcol, map_sum]
  simp

end NormalizeCols

end PaperLib.Matrix

/-! ### 4. Standard proper complex Gaussian direction and coordinate properties -/

namespace PaperLib.ProbabilityTheory

section ProperComplexSphere

private def realSplitToComplexEuclidean (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ (ι ⊕ ι) ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 ((complexToRealEuclidean ι).symm x)
  invFun w := complexToRealEuclidean ι w.ofLp
  left_inv x := (complexToRealEuclidean ι).apply_symm_apply x
  right_inv w := by
    ext i
    exact congrFun ((complexToRealEuclidean ι).symm_apply_apply w.ofLp) i
  map_add' x y := by
    rw [map_add, WithLp.toLp_add]
  map_smul' r x := by
    rw [map_smul, WithLp.toLp_smul]
    rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(complexToRealEuclidean ι).symm x i‖ ^ 2 =
      ‖x.ofLp (Sum.inl i)‖ ^ 2 + ‖x.ofLp (Sum.inr i)‖ ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply,
      complexToRealEuclidean_symm_apply_re, complexToRealEuclidean_symm_apply_im]
    simp [Real.norm_eq_abs, sq]

private lemma map_toLp_properComplexGaussianMeasure_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).map (WithLp.toLp 2) =
      (stdGaussian (EuclideanSpace ℂ ι)).map
        (fun w : EuclideanSpace ℂ ι ↦ Real.sqrt (2⁻¹) • w) := by
  have hcov : complexGaussianRealCovariance (1 : Matrix ι ι ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply, apply_ite Complex.re, apply_ite Complex.im,
      div_eq_inv_mul]
  have hmult : multivariateGaussian 0 (complexGaussianRealCovariance (1 : Matrix ι ι ℂ)) =
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ Real.sqrt (2⁻¹) • x) := by
    have hscale := map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι ⊕ ι)) Matrix.PosSemidef.one 0 (Real.sqrt (2⁻¹))
    rw [multivariateGaussian_zero_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at hscale
    rw [hcov]
    simpa only [zero_add, smul_zero] using hscale.symm
  rw [properComplexGaussianMeasure_def, map_zero, hmult,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rw [← stdGaussian_map (realSplitToComplexEuclidean ι),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  change WithLp.toLp 2 ((complexToRealEuclidean ι).symm (Real.sqrt 2⁻¹ • x)) =
    Real.sqrt 2⁻¹ • realSplitToComplexEuclidean ι x
  exact (realSplitToComplexEuclidean ι).map_smul (Real.sqrt 2⁻¹) x

/-- On a nonempty finite index type `ι`, a standard proper complex Gaussian vector in `ι → ℂ`
is almost surely nonzero. -/
theorem ae_ne_zero_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    ∀ᵐ z : ι → ℂ ∂properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ), z ≠ 0 := by
  rw [ae_iff]
  have hset : {z : ι → ℂ | ¬ z ≠ 0} = (WithLp.toLp 2 : (ι → ℂ) → EuclideanSpace ℂ ι) ⁻¹' {0} := by
    ext z
    simp [WithLp.toLp_eq_zero]
  rw [hset, ← Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
    map_toLp_properComplexGaussianMeasure_one,
    Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  have hpre : (fun w : EuclideanSpace ℂ ι ↦ Real.sqrt (2⁻¹) • w) ⁻¹' {(0 : EuclideanSpace ℂ ι)} =
      {0} := by
    ext w
    simp only [mem_preimage, mem_singleton_iff, smul_eq_zero,
      (by positivity : Real.sqrt (2⁻¹) ≠ 0), false_or]
  rw [hpre, stdGaussian_eq_withDensity_norm, withDensity_apply _ (measurableSet_singleton 0)]
  have : Nontrivial (EuclideanSpace ℂ ι) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨0, EuclideanSpace.single i₀ (1 : ℂ), fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) ?_⟩
    simpa using congrArg (fun w : EuclideanSpace ℂ ι ↦ w i₀) h.symm
  simp [measure_singleton (0 : EuclideanSpace ℂ ι)]

/-- The Euclidean direction of a standard proper complex Gaussian vector in `ι → ℂ` has the
uniform probability distribution on the unit sphere of `EuclideanSpace ℂ ι`. -/
theorem map_sphereDirection_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Metric.sphere (0 : EuclideanSpace ℂ ι) 1) :
    (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).map
        (fun z : ι → ℂ ↦ sphereDirection e (WithLp.toLp 2 z)) =
      uniformSphereMeasure (EuclideanSpace ℂ ι) := by
  have hcomp : (fun z : ι → ℂ ↦ sphereDirection e (WithLp.toLp 2 z)) =
      sphereDirection e ∘ (WithLp.toLp 2 : (ι → ℂ) → EuclideanSpace ℂ ι) := rfl
  rw [hcomp, ← Measure.map_map (measurable_sphereDirection e) (by fun_prop),
    map_toLp_properComplexGaussianMeasure_one,
    Measure.map_map (measurable_sphereDirection e) (by fun_prop)]
  have hscale : (sphereDirection e ∘ fun w : EuclideanSpace ℂ ι ↦ Real.sqrt (2⁻¹) • w) =
      sphereDirection e := by
    funext w
    simp only [Function.comp_apply]
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have hr : 0 < Real.sqrt (2⁻¹) * ‖w‖ :=
        mul_pos (by positivity) (norm_pos_iff.mpr hw)
      conv_lhs => rw [← norm_smul_sphereDirection e w, smul_smul]
      exact sphereDirection_smul_of_pos e hr (sphereDirection e w)
  rw [hscale]
  exact stdGaussian_map_sphereDirection e

/-- Normalizing a standard proper complex Gaussian vector by its Euclidean norm yields the
embedded uniform sphere law on `EuclideanSpace ℂ ι`. -/
theorem map_norm_inv_smul_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] :
    (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).map
        (fun z : ι → ℂ ↦ ‖WithLp.toLp 2 z‖⁻¹ • WithLp.toLp 2 z) =
      (uniformSphereMeasure (EuclideanSpace ℂ ι)).map Subtype.val := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : Metric.sphere (0 : EuclideanSpace ℂ ι) 1 :=
    ⟨EuclideanSpace.single i₀ (1 : ℂ), by simp⟩
  rw [← map_sphereDirection_properComplexGaussianMeasure_one e,
    Measure.map_map (f := fun z : ι → ℂ ↦ sphereDirection e (WithLp.toLp 2 z))
      continuous_subtypeVal.measurable
      ((measurable_sphereDirection e).comp (by fun_prop))]
  refine Measure.map_congr ?_
  filter_upwards [ae_ne_zero_properComplexGaussianMeasure_one (ι := ι)] with z hz
  have hw : (WithLp.toLp 2 z : EuclideanSpace ℂ ι) ≠ 0 := by
    simpa [WithLp.toLp_eq_zero] using hz
  simp only [Function.comp_apply, coe_sphereDirection_of_ne_zero e hw, NormedSpace.normalize]

/-- The coordinates of a standard proper complex Gaussian vector in `ι → ℂ` are mutually
independent. -/
theorem iIndepFun_eval_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    iIndepFun (fun (i : ι) (z : ι → ℂ) ↦ z i)
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  let S := complexGaussianRealCovariance (1 : Matrix ι ι ℂ)
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) S
  have hS : S.PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff (1 : Matrix ι ι ℂ)).mpr Matrix.PosSemidef.one
  let L : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] (ι → Bool → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun b ↦
      EuclideanSpace.proj (bif b then Sum.inl i else Sum.inr i)
  have hG : HasGaussianLaw L μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun L
  have hind_real : iIndepFun (fun (i : ι) (x : EuclideanSpace ℝ (ι ⊕ ι)) (b : Bool) ↦
      L x i b) μ := by
    refine hG.iIndepFun_of_covariance_eval fun i j hij b₁ b₂ ↦ ?_
    change cov[fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x (bif b₁ then Sum.inl i else Sum.inr i),
      fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x (bif b₂ then Sum.inl j else Sum.inr j); μ] = 0
    rw [covariance_eval_multivariateGaussian hS]
    cases b₁ <;> cases b₂ <;> simp [S, hij]
  let recomb : (Bool → ℝ) → ℂ := fun u ↦ (u true : ℂ) + (u false : ℂ) * Complex.I
  have hrecomb : Measurable recomb := by
    unfold recomb
    fun_prop
  have hind_eq : iIndepFun (fun (i : ι) (x : EuclideanSpace ℝ (ι ⊕ ι)) ↦
      (complexToRealEuclidean ι).symm x i) μ := by
    refine (hind_real.comp (fun _ ↦ recomb) (fun _ ↦ hrecomb)).congr fun i ↦ ae_of_all _ fun x ↦ ?_
    simp [Function.comp_apply, recomb, L, complexToRealEuclidean_symm_apply]
  have hm_symm : Measurable ⇑(complexToRealEuclidean ι).symm := by fun_prop
  have hm_eval (i : ι) : Measurable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦
      (complexToRealEuclidean ι).symm x i) := (measurable_pi_apply i).comp hm_symm
  have hpi := iIndepFun.map_fun_eq_pi_map (fun i ↦ (hm_eval i).aemeasurable) hind_eq
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply i).aemeasurable)).mpr ?_
  rw [properComplexGaussianMeasure_def, map_zero]
  change (μ.map (complexToRealEuclidean ι).symm).map id =
    Measure.pi fun i ↦ (μ.map (complexToRealEuclidean ι).symm).map (fun z : ι → ℂ ↦ z i)
  rw [Measure.map_id]
  have hpi' : (Measure.pi fun i ↦ (μ.map (complexToRealEuclidean ι).symm).map
      (fun z : ι → ℂ ↦ z i)) =
      Measure.pi fun i ↦ μ.map (fun x ↦ (complexToRealEuclidean ι).symm x i) := by
    congr 1
    funext i
    exact Measure.map_map (measurable_pi_apply i) hm_symm
  rw [hpi', ← hpi]

/-- Each coordinate of `properComplexGaussianMeasure m C` has expectation equal to the
corresponding coordinate of the mean vector `m`. -/
@[scoped simp]
theorem integral_eval_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) (C : Matrix ι ι ℂ) (i : ι) :
    ∫ z, z i ∂properComplexGaussianMeasure m C = m i := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i).integral_comp_id_comm
    (IsGaussian.integrable_id (μ := properComplexGaussianMeasure m C))
  rw [integral_id_properComplexGaussianMeasure] at h
  exact h

/-- Each coordinate of a centered proper complex Gaussian has mean zero. -/
theorem integral_eval_properComplexGaussianMeasure_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (i : ι) :
    ∫ z, z i ∂properComplexGaussianMeasure 0 C = 0 := by
  simp

/-- Each coordinate of a standard proper complex Gaussian has unit second absolute moment. -/
@[scoped simp]
theorem integral_norm_sq_eval_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : ι) :
    ∫ z, ‖z i‖ ^ 2 ∂properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) = 1 := by
  simpa using integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : ι → ℂ) (C := (1 : Matrix ι ι ℂ)) Matrix.PosSemidef.one i

/-- Every coordinate of a proper complex Gaussian belongs to `L^p` for every natural exponent
`p : ℕ`. -/
theorem memLp_eval_properComplexGaussianMeasure_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) (C : Matrix ι ι ℂ) (i : ι) (p : ℕ) :
    MemLp (fun z : ι → ℂ ↦ z i) p (properComplexGaussianMeasure m C) :=
  memLp_apply_properComplexGaussianMeasure m C i p (ENNReal.natCast_ne_top p)

end ProperComplexSphere

end PaperLib.ProbabilityTheory

end
