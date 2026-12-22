module

public import PaperLib.Analysis.Fourier.SpectralMeasure.ProductSpectrality

import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Product Spectrum Projection and Difference-Avoiding Obstructions

Formalizes the Kolountzakis / Greenfeld–Lev product-spectrum projection theorem and its
difference-avoiding volume obstruction on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. **Product spectrum projection (`isSpectralSet_of_prodEuclideanSet_spectral`)**: if
   $E, D \subseteq \mathbb{R}^m$ and $F \subseteq \mathbb{R}^n$ are measurable sets of measure
   $1$ such that $\widehat{\mathbf{1}_E}(d_1 - d_2) \neq 0$ for all $d_1, d_2 \in D$, and
   `prodEuclideanSet E F` is spectral in $\mathbb{R}^{m + n}$, then $F$ is spectral in
   $\mathbb{R}^n$ (with no boundedness assumption on $D$ or $F$).
2. **Product volume obstruction (`not_isSpectralSet_of_prodEuclideanSet_of_volume_gt_one`)**:
   under the same hypotheses except $\mathrm{vol}(D) > 1$, `prodEuclideanSet E F` cannot be
   spectral.
3. **Difference-avoiding obstruction (`not_isSpectralSet_of_difference_avoiding`)**:
   specializing to $n = 0$ and $F = \{0\}$, if $E \subseteq \mathbb{R}^m$ has measure $1$ and
   $D \subseteq \mathbb{R}^m$ has $\mathrm{vol}(D) > 1$ with
   $\widehat{\mathbf{1}_E}(d_1 - d_2) \neq 0$ for all $d_1, d_2 \in D$, then $E$ is not spectral.

## Main declarations

* `MeasureTheory.isSpectralSet_of_prodEuclideanSet_spectral`
* `MeasureTheory.not_isSpectralSet_of_prodEuclideanSet_of_volume_gt_one`
* `MeasureTheory.not_isSpectralSet_of_difference_avoiding`

## References

* Aditya Ramabadran, Johannes van Vliet, *Spectrality of Product Sets with a Perturbed Interval
  Factor*, arXiv:2508.15159 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric Set Topology
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Plancherel Identity for Restricted Lebesgue Measure -/

section Plancherel

private lemma lintegral_enorm_sq_fourierMeasure_restrict {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_meas : MeasurableSet E)
    (hE_fin : volume E < ⊤) :
    ∫⁻ y, ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 ∂volume = volume E := by
  let f : EuclideanSpace ℝ (Fin d) → ℂ := E.indicator (fun _ ↦ (1 : ℂ))
  have hf_eq : ∀ y, 𝓕 f y = fourierMeasure (volume.restrict E) y := fun y ↦ by
    rw [Real.fourier_eq', fourierMeasure_def, ← integral_indicator hE_meas]
    refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
    by_cases hx : x ∈ E
    · simp only [f, Set.indicator_of_mem hx, smul_eq_mul, mul_one, expChar_def,
        real_inner_comm y x]
      congr 1
      push_cast
      ring
    · simp [f, hx]
  have hf_int : Integrable f volume :=
    (integrableOn_const (C := (1 : ℂ)) hE_fin.ne).integrable_indicator hE_meas
  have hf_meas : AEStronglyMeasurable f volume := aestronglyMeasurable_const.indicator hE_meas
  have heLp_f_eq : eLpNorm f 2 volume = (volume E) ^ (2 : ℝ)⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf_meas]
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    have hint : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume) = volume E := by
      rw [show (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ)) = E.indicator (fun _ ↦ (1 : ℝ≥0∞)) from
          funext fun x ↦ by by_cases hx : x ∈ E <;> simp [f, hx],
        lintegral_indicator hE_meas, setLIntegral_one]
    rw [h2, one_div, hint]
  have hf_memLp : MemLp f 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), heLp_f_eq]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE_fin.ne
  have hhat_meas : AEStronglyMeasurable (𝓕 f) volume := by
    have : IsFiniteMeasure (volume.restrict E) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hE_fin⟩
    rw [show 𝓕 f = fourierMeasure (volume.restrict E) from funext hf_eq]
    exact (continuous_fourierMeasure _).aestronglyMeasurable
  have heLp_hat : eLpNorm (𝓕 f) 2 volume =
      (∫⁻ y, ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 ∂volume) ^ (2 : ℝ)⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hhat_meas]
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simp_rw [h2, one_div, hf_eq, ENNReal.rpow_two]
  have hpow := congrArg (· ^ (2 : ℝ)) ((hf_int.eLpNorm_fourier_two_eq hf_memLp).trans heLp_f_eq)
  rw [heLp_hat, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  exact hpow

end Plancherel

/-! ### 2. Closed-Span Parseval Characterization and Exponential Continuity -/

section ClosedSpanParseval

private lemma continuous_expCharLp {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] : Continuous (expCharLp μ) := by
  rw [continuous_iff_continuousAt]
  intro ζ₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun ζ ↦ ‖expCharLp μ ζ - expCharLp μ ζ₀‖ ^ 2) (𝓝 ζ₀) (𝓝 0) := by
    have hform : (fun ζ ↦ ‖expCharLp μ ζ - expCharLp μ ζ₀‖ ^ 2) =
        fun ζ ↦ 2 * μ.real Set.univ - 2 * (fourierMeasure μ (ζ₀ - ζ)).re := funext fun ζ ↦ by
      rw [@norm_sub_sq ℂ, norm_expCharLp_sq, norm_expCharLp_sq, inner_expCharLp]
      change μ.real Set.univ - 2 * (fourierMeasure μ (ζ₀ - ζ)).re + μ.real Set.univ = _
      ring
    rw [hform]
    have hlim : Tendsto (fun ζ ↦ (fourierMeasure μ (ζ₀ - ζ)).re) (𝓝 ζ₀)
        (𝓝 (fourierMeasure μ 0).re) := by
      refine Complex.continuous_re.continuousAt.tendsto.comp ?_
      have hsub : Tendsto (fun ζ ↦ ζ₀ - ζ) (𝓝 ζ₀) (𝓝 0) := by
        have hc : ContinuousAt (fun ζ ↦ ζ₀ - ζ) ζ₀ := continuousAt_const.sub continuousAt_id
        simpa only [sub_self] using hc.tendsto
      exact (continuous_fourierMeasure μ).continuousAt.tendsto.comp hsub
    rw [fourierMeasure_zero, Complex.ofReal_re] at hlim
    have h0 := (tendsto_const_nhds (x := 2 * μ.real Set.univ)).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hlim)
    simpa only [sub_self] using h0
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr
    (fun ζ ↦ Real.sqrt_sq (norm_nonneg (expCharLp μ ζ - expCharLp μ ζ₀)))
  rwa [Real.sqrt_zero] at hsqrt

private lemma pythagorean_finset_sum_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} {v : ι → E} (hv : Orthonormal ℂ v)
    (s : Finset ι) (x : E) :
    ‖x - ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
  have h₂ : (∑ i ∈ s, ∑ j ∈ s, ⟪v i, x⟫_ℂ * ⟪x, v j⟫_ℂ * ⟪v j, v i⟫_ℂ) =
      ∑ k ∈ s, ⟪v k, x⟫_ℂ * ⟪x, v k⟫_ℂ := hv.inner_left_right_finset
  have h₃ : ∀ z : ℂ, RCLike.re (z * conj z) = ‖z‖ ^ 2 := fun z ↦ by
    simp only [RCLike.mul_conj]
    norm_cast
  rw [@norm_sub_sq ℂ, sub_add]
  simp only [@InnerProductSpace.norm_sq_eq_re_inner ℂ E, inner_sum, sum_inner]
  simp only [inner_smul_right, two_mul, inner_smul_left, inner_conj_symm, ← mul_assoc, h₂,
    add_sub_cancel_right, sub_right_inj]
  simp only [map_sum, ← inner_conj_symm x, ← h₃]

private lemma finset_proj_eq_of_mem_span {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} {v : ι → E} (hv : Orthonormal ℂ v)
    {y : E} (hy : y ∈ Submodule.span ℂ (Set.range v)) :
    ∃ s : Finset ι, ∑ i ∈ s, ⟪v i, y⟫_ℂ • v i = y := by
  classical
  obtain ⟨c, hcy⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  refine ⟨c.support, ?_⟩
  have hy_eq : y = ∑ i ∈ c.support, c i • v i := hcy.symm
  have hcoeff : ∀ j ∈ c.support, ⟪v j, y⟫_ℂ = c j := fun j hj ↦ by
    rw [hy_eq, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp hv]
    simp [hj]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcoeff j hj], ← hy_eq]

private lemma tsum_norm_inner_sq_eq_of_mem_topologicalClosure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*} {v : ι → E}
    (hv : Orthonormal ℂ v)
    {x : E} (hx : x ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure) :
    ∑' i : ι, ‖⟪v i, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
  have hle : ∑' i : ι, ‖⟪v i, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := hv.tsum_inner_products_le x
  have hsumm : Summable (fun i : ι ↦ ‖⟪v i, x⟫_ℂ‖ ^ 2) := hv.inner_products_summable x
  refine le_antisymm hle (le_of_forall_pos_lt_add fun δ hδ ↦ ?_)
  let ε : ℝ := Real.sqrt δ
  have hε : 0 < ε := Real.sqrt_pos.mpr hδ
  change x ∈ closure (Submodule.span ℂ (Set.range v) : Set E) at hx
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hx ε hε
  obtain ⟨s, hs⟩ := finset_proj_eq_of_mem_span hv hy_span
  have hproj_sub : (x - ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i) =
      (x - y) - ∑ i ∈ s, ⟪v i, x - y⟫_ℂ • v i := by
    simp_rw [inner_sub_right, sub_smul, Finset.sum_sub_distrib, hs]
    abel
  have hpyth_x := pythagorean_finset_sum_sub hv s x
  have hpyth_xy := pythagorean_finset_sum_sub hv s (x - y)
  have hdiff_le : ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [← hpyth_x, hproj_sub, hpyth_xy]
    exact sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_le : ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 ≤ ∑' i : ι, ‖⟪v i, x⟫_ℂ‖ ^ 2 :=
    hsumm.sum_le_tsum s fun _ _ ↦ sq_nonneg _
  have hsq_lt : ‖x - y‖ ^ 2 < δ := by
    rw [← dist_eq_norm, ← Real.sq_sqrt hδ.le]
    nlinarith [dist_nonneg (x := x) (y := y)]
  linarith

private lemma norm_inner_expCharLp_neg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (l ξ : EuclideanSpace ℝ (Fin d)) :
    ‖⟪expCharLp μ l, expCharLp μ (-ξ)⟫_ℂ‖ = ‖fourierMeasure μ (ξ + l)‖ := by
  rw [inner_expCharLp, show -ξ - l = -(ξ + l) by abel, fourierMeasure_neg, norm_star]

private lemma mem_topologicalClosure_expCharLp_of_spectralSum_eq_one {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : Orthonormal ℂ (fun η : Λ ↦ expCharLp μ η.val))
    {s : EuclideanSpace ℝ (Fin d)} (hs : spectralSum μ Λ s = 1) :
    expCharLp μ (-s) ∈
      (Submodule.span ℂ (Set.range fun η : Λ ↦ expCharLp μ η.val)).topologicalClosure := by
  have hhas : HasSum (fun η : Λ ↦ ‖⟪expCharLp μ η.val, expCharLp μ (-s)⟫_ℂ‖ ^ 2) 1 := by
    have h' : HasSum (fun η : Λ ↦ ‖fourierMeasure μ (s + η.val)‖ ^ 2) 1 := by
      rw [← hs, spectralSum_def]
      exact (summable_of_spectralSum_eq_one hs).hasSum
    exact h'.congr_fun fun η ↦ by rw [norm_inner_expCharLp_neg]
  change expCharLp μ (-s) ∈
    closure (Submodule.span ℂ (Set.range fun η : Λ ↦ expCharLp μ η.val) : Set (Lp ℂ 2 μ))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u, hu⟩ := Metric.tendsto_atTop.mp hhas (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨∑ η ∈ u, ⟪expCharLp μ η.val, expCharLp μ (-s)⟫_ℂ • expCharLp μ η.val,
    Submodule.sum_mem _ fun η _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨η, rfl⟩), ?_⟩
  have hpyth := pythagorean_finset_sum_sub horth u (expCharLp μ (-s))
  rw [norm_expCharLp_eq_one, one_pow] at hpyth
  have hu' := hu u le_rfl
  rw [Real.dist_eq, abs_sub_comm] at hu'
  have hdist : dist (expCharLp μ (-s))
      (∑ η ∈ u, ⟪expCharLp μ η.val, expCharLp μ (-s)⟫_ℂ • expCharLp μ η.val) ^ 2 < ε ^ 2 := by
    rw [dist_eq_norm, hpyth]
    exact lt_of_le_of_lt (le_abs_self _) hu'
  nlinarith [dist_nonneg (x := expCharLp μ (-s))
    (y := ∑ η ∈ u, ⟪expCharLp μ η.val, expCharLp μ (-s)⟫_ℂ • expCharLp μ η.val)]

private lemma isSpectralPair_of_orthonormal_and_dense_spectralSum_eq_one {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {Λ S : Set (EuclideanSpace ℝ (Fin d))}
    (horth : Orthonormal ℂ (fun η : Λ ↦ expCharLp μ η.val))
    (hS_dense : Dense S) (hS_sum : ∀ s ∈ S, spectralSum μ Λ s = 1) :
    IsSpectralPair μ Λ := by
  let W := (Submodule.span ℂ (Set.range fun η : Λ ↦ expCharLp μ η.val)).topologicalClosure
  have hW_closed : IsClosed {ζ : EuclideanSpace ℝ (Fin d) | expCharLp μ (-ζ) ∈ W} :=
    (Submodule.isClosed_topologicalClosure _).preimage
      ((continuous_expCharLp μ).comp continuous_neg)
  have hS_sub : S ⊆ {ζ : EuclideanSpace ℝ (Fin d) | expCharLp μ (-ζ) ∈ W} :=
    fun s hs ↦ mem_topologicalClosure_expCharLp_of_spectralSum_eq_one horth (hS_sum s hs)
  have hmem : ∀ ζ : EuclideanSpace ℝ (Fin d), expCharLp μ (-ζ) ∈ W := fun ζ ↦ by
    have hclosure : closure S ⊆ {ζ : EuclideanSpace ℝ (Fin d) | expCharLp μ (-ζ) ∈ W} :=
      closure_minimal hS_sub hW_closed
    rw [hS_dense.closure_eq] at hclosure
    exact hclosure (Set.mem_univ ζ)
  refine (isSpectralPair_iff_spectralSum_eq_one μ Λ).mpr fun ζ ↦ ?_
  have htsum := tsum_norm_inner_sq_eq_of_mem_topologicalClosure horth (hmem ζ)
  rw [norm_expCharLp_eq_one, one_pow] at htsum
  rw [spectralSum_def]
  simpa only [norm_inner_expCharLp_neg] using htsum

end ClosedSpanParseval

/-! ### 3. Product Spectrum Fiber Decomposition and Tonelli Bound -/

section FiberDecomposition

private def fiberSlice (m n : ℕ) (y : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m))) (Λ : Set (EuclideanSpace ℝ (Fin (m + n)))) :
    Set (EuclideanSpace ℝ (Fin (m + n))) :=
  {w ∈ Λ | y - ((prodEuclideanEquiv m n).symm w).1 ∈ D}

private def fiberSpectrum (m n : ℕ) (y : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m))) (Λ : Set (EuclideanSpace ℝ (Fin (m + n)))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (fun w ↦ ((prodEuclideanEquiv m n).symm w).2) '' fiberSlice m n y D Λ

private def fiberSum (m n : ℕ) (y : EuclideanSpace ℝ (Fin m))
    (ζ : EuclideanSpace ℝ (Fin n)) (D : Set (EuclideanSpace ℝ (Fin m)))
    (Λ : Set (EuclideanSpace ℝ (Fin (m + n)))) (F : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∑' l : Λ,
    D.indicator
      (fun _ ↦
        ‖fourierMeasure (volume.restrict F) (ζ + ((prodEuclideanEquiv m n).symm l.val).2)‖ₑ ^ 2)
      (y - ((prodEuclideanEquiv m n).symm l.val).1)

private lemma isSpectralPair_restrict_prod_of_isSpectralSet {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hE_vol : volume E = 1) (hF_vol : volume F = 1)
    {Λ : Set (EuclideanSpace ℝ (Fin (m + n)))}
    (hΛ : IsSpectralPair ((volume (prodEuclideanSet E F))⁻¹ •
      volume.restrict (prodEuclideanSet E F)) Λ) :
    IsSpectralPair (volume.restrict (prodEuclideanSet E F)) Λ := by
  have hEF : volume (prodEuclideanSet E F) = 1 := by
    rw [volume_prodEuclideanSet, hE_vol, hF_vol, one_mul]
  rwa [hEF, inv_one, one_smul] at hΛ

private lemma fiberSlice_injOn {m n : ℕ}
    {E D : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict F)]
    (hdiff : ∀ d₁ ∈ D, ∀ d₂ ∈ D, fourierMeasure (volume.restrict E) (d₁ - d₂) ≠ 0)
    {Λ : Set (EuclideanSpace ℝ (Fin (m + n)))}
    (hΛ : IsSpectralPair (volume.restrict (prodEuclideanSet E F)) Λ)
    (y : EuclideanSpace ℝ (Fin m)) :
    Set.InjOn (fun w ↦ ((prodEuclideanEquiv m n).symm w).2) (fiberSlice m n y D Λ) := by
  have : IsProbabilityMeasure (volume.restrict (prodEuclideanSet E F)) := hΛ.isProbabilityMeasure
  intro w₁ hw₁ w₂ hw₂ h2
  dsimp only at h2
  by_contra hne
  have horth := (orthonormal_expCharLp_iff _ Λ).mp hΛ.orthonormal w₁ hw₁.1 w₂ hw₂.1 hne
  rw [fourierMeasure_restrict_prodEuclideanSet, map_sub, Prod.snd_sub, h2, sub_self,
    fourierMeasure_zero_eq_one, mul_one] at horth
  have hdiff_eq : ((prodEuclideanEquiv m n).symm w₂ - (prodEuclideanEquiv m n).symm w₁).1 =
      (y - ((prodEuclideanEquiv m n).symm w₁).1) -
        (y - ((prodEuclideanEquiv m n).symm w₂).1) := by
    rw [Prod.fst_sub]
    abel
  rw [hdiff_eq] at horth
  exact hdiff _ hw₁.2 _ hw₂.2 horth

private lemma orthonormal_fiberSpectrum {m n : ℕ}
    {E D : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict F)]
    (hdiff : ∀ d₁ ∈ D, ∀ d₂ ∈ D, fourierMeasure (volume.restrict E) (d₁ - d₂) ≠ 0)
    {Λ : Set (EuclideanSpace ℝ (Fin (m + n)))}
    (hΛ : IsSpectralPair (volume.restrict (prodEuclideanSet E F)) Λ)
    (y : EuclideanSpace ℝ (Fin m)) :
    Orthonormal ℂ (fun η : fiberSpectrum m n y D Λ ↦ expCharLp (volume.restrict F) η.val) := by
  have : IsProbabilityMeasure (volume.restrict (prodEuclideanSet E F)) := hΛ.isProbabilityMeasure
  rw [orthonormal_expCharLp_iff]
  rintro η₁ ⟨w₁, hw₁, rfl⟩ η₂ ⟨w₂, hw₂, rfl⟩ hne
  have hwne : w₁ ≠ w₂ :=
    fun heq ↦ hne (congrArg (fun w ↦ ((prodEuclideanEquiv m n).symm w).2) heq)
  have horth := (orthonormal_expCharLp_iff _ Λ).mp hΛ.orthonormal w₁ hw₁.1 w₂ hw₂.1 hwne
  rw [fourierMeasure_restrict_prodEuclideanSet, map_sub, Prod.fst_sub, Prod.snd_sub] at horth
  have hdiff_ne : fourierMeasure (volume.restrict E)
      (((prodEuclideanEquiv m n).symm w₂).1 - ((prodEuclideanEquiv m n).symm w₁).1) ≠ 0 := by
    rw [show ((prodEuclideanEquiv m n).symm w₂).1 - ((prodEuclideanEquiv m n).symm w₁).1 =
        (y - ((prodEuclideanEquiv m n).symm w₁).1) -
          (y - ((prodEuclideanEquiv m n).symm w₂).1) by abel]
    exact hdiff _ hw₁.2 _ hw₂.2
  exact (mul_eq_zero.mp horth).resolve_left hdiff_ne

private lemma fiberSum_eq_ofReal_spectralSum {m n : ℕ}
    {E D : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict F)]
    (hdiff : ∀ d₁ ∈ D, ∀ d₂ ∈ D, fourierMeasure (volume.restrict E) (d₁ - d₂) ≠ 0)
    {Λ : Set (EuclideanSpace ℝ (Fin (m + n)))}
    (hΛ : IsSpectralPair (volume.restrict (prodEuclideanSet E F)) Λ)
    (y : EuclideanSpace ℝ (Fin m)) (ζ : EuclideanSpace ℝ (Fin n)) :
    fiberSum m n y ζ D Λ F =
      ENNReal.ofReal (spectralSum (volume.restrict F) (fiberSpectrum m n y D Λ) ζ) := by
  let inj : fiberSlice m n y D Λ → Λ := fun w ↦ ⟨w.val, w.property.1⟩
  have hinj : Function.Injective inj := fun _ _ h ↦ Subtype.ext (congrArg (fun l : Λ ↦ l.val) h)
  have hzero : ∀ l : Λ, l ∉ Set.range inj →
      D.indicator
        (fun _ ↦ ‖fourierMeasure (volume.restrict F)
          (ζ + ((prodEuclideanEquiv m n).symm l.val).2)‖ₑ ^ 2)
        (y - ((prodEuclideanEquiv m n).symm l.val).1) = 0 := by
    rintro ⟨l, hl⟩ hnot
    by_cases hlD : y - ((prodEuclideanEquiv m n).symm l).1 ∈ D
    · exact absurd ⟨⟨l, hl, hlD⟩, rfl⟩ hnot
    · exact Set.indicator_of_notMem hlD _
  have h1 : fiberSum m n y ζ D Λ F =
      ∑' w : fiberSlice m n y D Λ,
        ‖fourierMeasure (volume.restrict F)
          (ζ + ((prodEuclideanEquiv m n).symm w.val).2)‖ₑ ^ 2 := by
    rw [fiberSum, ← hinj.tsum_eq (Function.support_subset_iff'.mpr hzero)]
    refine tsum_congr fun w ↦ ?_
    exact Set.indicator_of_mem w.property.2 _
  let e : fiberSlice m n y D Λ ≃ fiberSpectrum m n y D Λ :=
    Equiv.Set.imageOfInjOn (fun w ↦ ((prodEuclideanEquiv m n).symm w).2)
      (fiberSlice m n y D Λ) (fiberSlice_injOn hdiff hΛ y)
  have h2 : (∑' w : fiberSlice m n y D Λ,
      ‖fourierMeasure (volume.restrict F) (ζ + ((prodEuclideanEquiv m n).symm w.val).2)‖ₑ ^ 2) =
      ∑' η : fiberSpectrum m n y D Λ,
        ‖fourierMeasure (volume.restrict F) (ζ + η.val)‖ₑ ^ 2 := by
    rw [← e.tsum_eq]
    rfl
  have horth := orthonormal_fiberSpectrum hdiff hΛ y
  have hsumm := summable_norm_fourierMeasure_sq_of_orthonormal horth ζ
  have h3 : (∑' η : fiberSpectrum m n y D Λ,
      ‖fourierMeasure (volume.restrict F) (ζ + η.val)‖ₑ ^ 2) =
      ENNReal.ofReal (spectralSum (volume.restrict F) (fiberSpectrum m n y D Λ) ζ) := by
    rw [spectralSum_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm]
    refine tsum_congr fun η ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact h1.trans (h2.trans h3)

private lemma fiberSum_le_one {m n : ℕ}
    {E D : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict F)]
    (hdiff : ∀ d₁ ∈ D, ∀ d₂ ∈ D, fourierMeasure (volume.restrict E) (d₁ - d₂) ≠ 0)
    {Λ : Set (EuclideanSpace ℝ (Fin (m + n)))}
    (hΛ : IsSpectralPair (volume.restrict (prodEuclideanSet E F)) Λ)
    (y : EuclideanSpace ℝ (Fin m)) (ζ : EuclideanSpace ℝ (Fin n)) :
    fiberSum m n y ζ D Λ F ≤ 1 := by
  rw [fiberSum_eq_ofReal_spectralSum hdiff hΛ y ζ]
  exact ENNReal.ofReal_le_one.mpr
    (spectralSum_le_one_of_orthonormal (orthonormal_fiberSpectrum hdiff hΛ y) ζ)

private lemma volume_eq_lintegral_fourier_mul_fiberSum {m n : ℕ}
    {E D : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict E)]
    (hD_meas : MeasurableSet D)
    {Λ : Set (EuclideanSpace ℝ (Fin (m + n)))}
    (hΛ : IsSpectralPair (volume.restrict (prodEuclideanSet E F)) Λ)
    (ζ : EuclideanSpace ℝ (Fin n)) :
    volume D =
      ∫⁻ y, ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 * fiberSum m n y ζ D Λ F ∂volume := by
  have : IsProbabilityMeasure (volume.restrict (prodEuclideanSet E F)) := hΛ.isProbabilityMeasure
  have : Countable Λ := hΛ.countable.to_subtype
  let p : Λ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    fun l ↦ (prodEuclideanEquiv m n).symm l.val
  let c : Λ → ℝ≥0∞ := fun l ↦ ‖fourierMeasure (volume.restrict F) (ζ + (p l).2)‖ₑ ^ 2
  let φ : Λ → EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun l z ↦
    ‖fourierMeasure (volume.restrict E) (z + (p l).1)‖ₑ ^ 2 * c l
  have hparseval : ∀ z : EuclideanSpace ℝ (Fin m), ∑' l : Λ, φ l z = 1 := fun z ↦ by
    let w := prodEuclideanEquiv m n (z, ζ)
    have hQ := ((isSpectralPair_iff_spectralSum_eq_one _ Λ).mp hΛ) w
    have hsumm := summable_of_spectralSum_eq_one hQ
    rw [spectralSum_def] at hQ
    have hof : ENNReal.ofReal
        (∑' l : Λ, ‖fourierMeasure (volume.restrict (prodEuclideanSet E F)) (w + l.val)‖ ^ 2) =
        1 := by
      rw [hQ, ENNReal.ofReal_one]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm] at hof
    refine (tsum_congr fun l ↦ ?_).trans hof
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, fourierMeasure_restrict_prodEuclideanSet,
      eNorm_mul, mul_pow]
    have hfst : ((prodEuclideanEquiv m n).symm (w + l.val)).1 = z + (p l).1 := by simp [w, p]
    have hsnd : ((prodEuclideanEquiv m n).symm (w + l.val)).2 = ζ + (p l).2 := by simp [w, p]
    rw [hfst, hsnd]
  have hcont_E : Continuous (fourierMeasure (volume.restrict E)) := continuous_fourierMeasure _
  have hmeas_E : Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦
      ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2) :=
    (hcont_E.eNorm.measurable).pow_const 2
  have hmeas_E_shift : ∀ l : Λ, Measurable (fun z : EuclideanSpace ℝ (Fin m) ↦
      ‖fourierMeasure (volume.restrict E) (z + (p l).1)‖ₑ ^ 2) :=
    fun l ↦ hmeas_E.comp (measurable_id.add measurable_const)
  have hmeas_φ : ∀ l : Λ, Measurable (φ l) := fun l ↦ (hmeas_E_shift l).mul_const (c l)
  let H : Λ → EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun l y ↦
    {y | y - (p l).1 ∈ D}.indicator (fun y ↦ ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2) y
  have hmeas_H : ∀ l : Λ, Measurable (H l) := fun l ↦
    hmeas_E.indicator (hD_meas.preimage (measurable_id.sub measurable_const))
  have hterm : ∀ l : Λ,
      (∫⁻ z in D, φ l z ∂volume) =
        ∫⁻ y, ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 *
          D.indicator (fun _ ↦ c l) (y - (p l).1) ∂volume := fun l ↦ by
    have hshift : (∫⁻ z in D, ‖fourierMeasure (volume.restrict E) (z + (p l).1)‖ₑ ^ 2 ∂volume) =
        ∫⁻ y, H l y ∂volume := by
      rw [← lintegral_indicator hD_meas]
      have hind : D.indicator (fun z ↦ ‖fourierMeasure (volume.restrict E) (z + (p l).1)‖ₑ ^ 2) =
          fun z ↦ H l (z + (p l).1) := funext fun z ↦ by
        dsimp only [H]
        by_cases hz : z ∈ D
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem]
          simpa only [Set.mem_ofPred_eq, add_sub_cancel_right] using hz
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem]
          simpa only [Set.mem_ofPred_eq, add_sub_cancel_right] using hz
      rw [hind]
      exact lintegral_add_right_eq_self (H l) (p l).1
    have hmul_eq : (fun y ↦ H l y * c l) =
        fun y ↦ ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 *
          D.indicator (fun _ ↦ c l) (y - (p l).1) := funext fun y ↦ by
      dsimp only [H]
      by_cases hy : y - (p l).1 ∈ D
      · rw [Set.indicator_of_mem (show y ∈ {y | y - (p l).1 ∈ D} from hy),
          Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (show y ∉ {y | y - (p l).1 ∈ D} from hy),
          Set.indicator_of_notMem hy, zero_mul, mul_zero]
    calc ∫⁻ z in D, φ l z ∂volume
        = (∫⁻ z in D, ‖fourierMeasure (volume.restrict E) (z + (p l).1)‖ₑ ^ 2 ∂volume) * c l :=
          lintegral_mul_const (c l) (hmeas_E_shift l)
      _ = (∫⁻ y, H l y ∂volume) * c l := by rw [hshift]
      _ = ∫⁻ y, H l y * c l ∂volume := (lintegral_mul_const (c l) (hmeas_H l)).symm
      _ = ∫⁻ y, ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 *
            D.indicator (fun _ ↦ c l) (y - (p l).1) ∂volume := by rw [hmul_eq]
  have hmeas_prod : ∀ l : Λ, Measurable (fun y ↦
      ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 * D.indicator (fun _ ↦ c l) (y - (p l).1)) :=
    fun l ↦ hmeas_E.mul
      ((measurable_const.indicator hD_meas).comp (measurable_id.sub measurable_const))
  calc volume D
      = ∫⁻ z in D, (1 : ℝ≥0∞) ∂volume := (setLIntegral_one D).symm
    _ = ∫⁻ z in D, ∑' l : Λ, φ l z ∂volume := by simp_rw [hparseval]
    _ = ∑' l : Λ, ∫⁻ z in D, φ l z ∂volume :=
        lintegral_tsum fun l ↦ (hmeas_φ l).aemeasurable
    _ = ∑' l : Λ, ∫⁻ y, ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 *
          D.indicator (fun _ ↦ c l) (y - (p l).1) ∂volume := tsum_congr hterm
    _ = ∫⁻ y, ∑' l : Λ, ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 *
          D.indicator (fun _ ↦ c l) (y - (p l).1) ∂volume :=
        (lintegral_tsum fun l ↦ (hmeas_prod l).aemeasurable).symm
    _ = ∫⁻ y, ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 * fiberSum m n y ζ D Λ F ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        rw [ENNReal.tsum_mul_left]
        rfl

private lemma volume_le_one_of_prodEuclideanSet_spectral {m n : ℕ}
    {E D : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hE_meas : MeasurableSet E) (hE_vol : volume E = 1) (hF_vol : volume F = 1)
    (hD_meas : MeasurableSet D)
    (hdiff : ∀ d₁ ∈ D, ∀ d₂ ∈ D, fourierMeasure (volume.restrict E) (d₁ - d₂) ≠ 0)
    {Λ : Set (EuclideanSpace ℝ (Fin (m + n)))}
    (hΛ : IsSpectralPair (volume.restrict (prodEuclideanSet E F)) Λ) :
    volume D ≤ 1 := by
  have : IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ, hE_vol]⟩
  have : IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict F) :=
    ⟨by rw [Measure.restrict_apply_univ, hF_vol]⟩
  calc volume D
      = ∫⁻ y, ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 * fiberSum m n y 0 D Λ F ∂volume :=
        volume_eq_lintegral_fourier_mul_fiberSum hD_meas hΛ 0
    _ ≤ ∫⁻ y, ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 * 1 ∂volume :=
        lintegral_mono fun y ↦ mul_le_mul' le_rfl (fiberSum_le_one hdiff hΛ y 0)
    _ = ∫⁻ y, ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 ∂volume := by simp
    _ = volume E := lintegral_enorm_sq_fourierMeasure_restrict hE_meas
          (by rw [hE_vol]; exact ENNReal.one_lt_top)
    _ = 1 := hE_vol

end FiberDecomposition

/-! ### 4. Product Spectrum Projection and Difference-Avoiding Obstructions -/

section MainTheorems

/-- **Product spectrum projection (Kolountzakis / Greenfeld–Lev)**: if $E, D \subseteq
\mathbb{R}^m$ and $F \subseteq \mathbb{R}^n$ are measurable sets of Lebesgue measure $1$ such
that $\widehat{\mathbf{1}_E}(d_1 - d_2) \neq 0$ for all $d_1, d_2 \in D$, and
`prodEuclideanSet E F` is a spectral set in $\mathbb{R}^{m + n}$, then $F$ is a spectral set in
$\mathbb{R}^n$. -/
theorem isSpectralSet_of_prodEuclideanSet_spectral {m n : ℕ}
    {E D : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hE_meas : MeasurableSet E) (hE_vol : volume E = 1)
    (hF_meas : MeasurableSet F) (hF_vol : volume F = 1)
    (hD_meas : MeasurableSet D) (hD_vol : volume D = 1)
    (hdiff : ∀ d₁ ∈ D, ∀ d₂ ∈ D, fourierMeasure (volume.restrict E) (d₁ - d₂) ≠ 0)
    (hprod : IsSpectralSet (prodEuclideanSet E F)) : IsSpectralSet F := by
  obtain ⟨_, _, _, Λ, hΛ⟩ := isSpectralSet_iff.mp hprod
  have hΛ' := isSpectralPair_restrict_prod_of_isSpectralSet hE_vol hF_vol hΛ
  have : IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ, hE_vol]⟩
  have : IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict F) :=
    ⟨by rw [Measure.restrict_apply_univ, hF_vol]⟩
  have hlint_E : ∫⁻ y, ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 ∂volume = 1 :=
    (lintegral_enorm_sq_fourierMeasure_restrict hE_meas
      (by rw [hE_vol]; exact ENNReal.one_lt_top)).trans hE_vol
  have hae_zeta : ∀ ζ : EuclideanSpace ℝ (Fin n), ∀ᵐ y ∂volume,
      ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 * fiberSum m n y ζ D Λ F =
        ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 := fun ζ ↦ by
    refine ae_eq_of_ae_le_of_lintegral_le ?_ ?_ ?_ ?_
    · exact ae_of_all volume fun y ↦
        (mul_le_mul' le_rfl (fiberSum_le_one hdiff hΛ' y ζ)).trans_eq (mul_one _)
    · rw [← volume_eq_lintegral_fourier_mul_fiberSum hD_meas hΛ' ζ, hD_vol]
      exact ENNReal.one_ne_top
    · exact ((continuous_fourierMeasure _).eNorm.measurable.pow_const 2).aemeasurable
    · rw [← volume_eq_lintegral_fourier_mul_fiberSum hD_meas hΛ' ζ, hD_vol, hlint_E]
  have hU_open :
      IsOpen {y : EuclideanSpace ℝ (Fin m) | fourierMeasure (volume.restrict E) y ≠ 0} :=
    isOpen_compl_singleton.preimage (continuous_fourierMeasure _)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈
      {y : EuclideanSpace ℝ (Fin m) | fourierMeasure (volume.restrict E) y ≠ 0} := by
    simp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0_mem
  obtain ⟨S, hS_cnt, hS_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  have hae_all : ∀ᵐ y ∂volume, ∀ s ∈ S,
      ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 * fiberSum m n y s D Λ F =
        ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 :=
    (ae_ball_iff hS_cnt).mpr fun s _ ↦ hae_zeta s
  have hball_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin m)) r) :=
    Metric.isOpen_ball.measure_pos volume (nonempty_ball.mpr hr)
  have hy₀_ex : ∃ y₀ ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r, ∀ s ∈ S,
      ‖fourierMeasure (volume.restrict E) y₀‖ₑ ^ 2 * fiberSum m n y₀ s D Λ F =
        ‖fourierMeasure (volume.restrict E) y₀‖ₑ ^ 2 := by
    by_contra hnone
    push Not at hnone
    have hnull : volume (ball (0 : EuclideanSpace ℝ (Fin m)) r) = 0 :=
      measure_mono_null (t := {y | ¬ ∀ s ∈ S,
        ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2 * fiberSum m n y s D Λ F =
          ‖fourierMeasure (volume.restrict E) y‖ₑ ^ 2})
        (fun y hy h ↦ let ⟨s, hs, hne⟩ := hnone y hy; hne (h s hs)) (ae_iff.mp hae_all)
    exact hball_pos.ne' hnull
  obtain ⟨y₀, hy₀_ball, hy₀_eq⟩ := hy₀_ex
  have hy₀_ne : fourierMeasure (volume.restrict E) y₀ ≠ 0 := hball hy₀_ball
  have ha0 : ‖fourierMeasure (volume.restrict E) y₀‖ₑ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (eNorm_ne_zero.mpr hy₀_ne)
  have hatop : ‖fourierMeasure (volume.restrict E) y₀‖ₑ ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top eNorm_ne_top
  have hS_sum : ∀ s ∈ S, spectralSum (volume.restrict F) (fiberSpectrum m n y₀ D Λ) s = 1 :=
    fun s hs ↦ by
      have hmul : fiberSum m n y₀ s D Λ F * ‖fourierMeasure (volume.restrict E) y₀‖ₑ ^ 2 =
          1 * ‖fourierMeasure (volume.restrict E) y₀‖ₑ ^ 2 := by
        rw [one_mul, mul_comm]
        exact hy₀_eq s hs
      have hf1 : fiberSum m n y₀ s D Λ F = 1 := (ENNReal.mul_left_inj ha0 hatop).mp hmul
      rw [fiberSum_eq_ofReal_spectralSum hdiff hΛ' y₀ s] at hf1
      exact ENNReal.ofReal_eq_one.mp hf1
  have hpair : IsSpectralPair (volume.restrict F) (fiberSpectrum m n y₀ D Λ) :=
    isSpectralPair_of_orthonormal_and_dense_spectralSum_eq_one
      (orthonormal_fiberSpectrum hdiff hΛ' y₀) hS_dense hS_sum
  refine isSpectralSet_iff.mpr
    ⟨hF_meas, by rw [hF_vol]; exact zero_lt_one, by rw [hF_vol]; exact ENNReal.one_lt_top,
      fiberSpectrum m n y₀ D Λ, ?_⟩
  rwa [hF_vol, inv_one, one_smul]

/-- **Product volume obstruction**: if $E, D \subseteq \mathbb{R}^m$ and $F \subseteq
\mathbb{R}^n$ are measurable sets with $\mathrm{vol}(E) = \mathrm{vol}(F) = 1$,
$\mathrm{vol}(D) > 1$, and $\widehat{\mathbf{1}_E}(d_1 - d_2) \neq 0$ for all $d_1, d_2 \in D$,
then `prodEuclideanSet E F` is not a spectral set in $\mathbb{R}^{m + n}$. -/
theorem not_isSpectralSet_of_prodEuclideanSet_of_volume_gt_one {m n : ℕ}
    {E D : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hE_meas : MeasurableSet E) (hE_vol : volume E = 1)
    (_hF_meas : MeasurableSet F) (hF_vol : volume F = 1)
    (hD_meas : MeasurableSet D) (hD_vol : 1 < volume D)
    (hdiff : ∀ d₁ ∈ D, ∀ d₂ ∈ D, fourierMeasure (volume.restrict E) (d₁ - d₂) ≠ 0) :
    ¬ IsSpectralSet (prodEuclideanSet E F) := by
  intro hprod
  obtain ⟨_, _, _, Λ, hΛ⟩ := isSpectralSet_iff.mp hprod
  have hΛ' := isSpectralPair_restrict_prod_of_isSpectralSet hE_vol hF_vol hΛ
  exact hD_vol.not_ge
    (volume_le_one_of_prodEuclideanSet_spectral hE_meas hE_vol hF_vol hD_meas hdiff hΛ')

/-- **Difference-avoiding obstruction**: if $E, D \subseteq \mathbb{R}^m$ are measurable sets with
$\mathrm{vol}(E) = 1$, $\mathrm{vol}(D) > 1$, and $\widehat{\mathbf{1}_E}(d_1 - d_2) \neq 0$ for
all $d_1, d_2 \in D$, then $E$ is not a spectral set. -/
theorem not_isSpectralSet_of_difference_avoiding {m : ℕ}
    {E D : Set (EuclideanSpace ℝ (Fin m))}
    (hE_meas : MeasurableSet E) (hE_vol : volume E = 1)
    (hD_meas : MeasurableSet D) (hD_vol : 1 < volume D)
    (hdiff : ∀ d₁ ∈ D, ∀ d₂ ∈ D, fourierMeasure (volume.restrict E) (d₁ - d₂) ≠ 0) :
    ¬ IsSpectralSet E := by
  intro hE
  let F₀ : Set (EuclideanSpace ℝ (Fin 0)) := {0}
  have hF₀_eq : F₀ = unitCube 0 := by
    ext x
    simp only [F₀, Set.mem_singleton_iff, mem_unitCube_iff, IsEmpty.forall_iff, iff_true]
    exact Subsingleton.elim x 0
  have hF₀_meas : MeasurableSet F₀ := hF₀_eq ▸ measurableSet_unitCube 0
  have hF₀_vol : volume F₀ = 1 := hF₀_eq ▸ volume_unitCube 0
  exact not_isSpectralSet_of_prodEuclideanSet_of_volume_gt_one hE_meas hE_vol hF₀_meas hF₀_vol
    hD_meas hD_vol hdiff ((isSpectralSet_prodEuclideanSet_iff_zero_right E).mpr hE)

end MainTheorems

end MeasureTheory
