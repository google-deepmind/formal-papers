module

public import PaperLib.Analysis.PositiveDefinite.MercerEigenbasis

import PaperLib.Analysis.IntegralEquation.Compact

/-!
# Mercer Spectral Completeness and Multiplicity Uniqueness on Compact Metric Spaces

Builds on `PaperLib.Analysis.PositiveDefinite.MercerEigenbasis` to establish trace-saturated
eigenfamily completeness and spectral multiplicity uniqueness
(`MeasureTheory.mercer_completeness_of_tsum_eq`): any continuous `L²(μ)`-orthonormal family
`(lam', φ')` of positive eigenfunctions of `K : C(X × X, ℝ)` saturating
`∑' j, lam' j = ∫ x, K (x, x) ∂μ` satisfies the Hilbert–Schmidt norm identity, pointwise, absolute,
and uniform convergence on `X × X`, and eigenvalue multiplicity equivalence against every Mercer
expansion of `K`.

## Main declarations

- `MeasureTheory.mercer_completeness_of_tsum_eq`
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace MeasureTheory

section MercerCompletenessCompact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

private lemma continuousMap_integrable_comp (f : C(X, ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuousMap_eq_zero_of_toLp_eq_zero_comp [μ.IsOpenPosMeasure]
    (f : C(X, ℝ)) (hf : f.toLp 2 μ ℝ = 0) : f = 0 := by
  have hae : (f : X → ℝ) =ᵐ[μ] (0 : X → ℝ) := by
    filter_upwards [f.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
      Lp.coeFn_zero ℝ 2 μ] with z hfz hz0
    have h : (f.toLp 2 μ ℝ : X → ℝ) z = (0 : Lp ℝ 2 μ) z := by rw [hf]
    exact hfz.symm.trans (h.trans hz0)
  exact DFunLike.ext' (μ.eq_of_ae_eq hae f.continuous continuous_zero)

private lemma continuous_integral_kernel_mul_comp (K : C(X × X, ℝ)) (u : Lp ℝ 2 μ) :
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

private lemma inner_lp_continuousMap_eq_integral_comp (v : Lp ℝ 2 μ) (g : C(X, ℝ)) :
    ⟪v, g.toLp 2 μ ℝ⟫_ℝ = ∫ y : X, g y * v y ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
  rw [hy, RCLike.inner_apply, RCLike.conj_to_real]

private lemma integral_mul_continuousMap_eq_inner_comp (φ ψ : C(X, ℝ)) :
    ∫ x : X, φ x * ψ x ∂μ = ⟪φ.toLp 2 μ ℝ, ψ.toLp 2 μ ℝ⟫_ℝ := by
  rw [inner_lp_continuousMap_eq_integral_comp]; exact integral_congr_ae <|
    (φ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)).mono fun x hx ↦ by dsimp only; rw [hx, mul_comm]

private lemma kernel_integral_eq_of_toLp_eq_comp (K : C(X × X, ℝ)) {ψ : C(X, ℝ)}
    {v : Lp ℝ 2 μ} (hv : ψ.toLp 2 μ ℝ = v) (x : X) :
    ∫ y : X, K (x, y) * ψ y ∂μ = ∫ y : X, K (x, y) * v y ∂μ := by
  have hae : (ψ : X → ℝ) =ᵐ[μ] v :=
    (ψ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)).symm.trans (hv ▸ EventuallyEq.rfl)
  refine integral_congr_ae ?_
  filter_upwards [hae] with y hy
  rw [hy]

private lemma hilbertSchmidtIntegralCLM_toLp_of_eig (K : C(X × X, ℝ))
    (ψ : C(X, ℝ)) (nu : ℝ) (heig : ∀ x, ∫ y, K (x, y) * ψ y ∂μ = nu * ψ x) :
    hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (ψ.toLp 2 μ ℝ) =
      nu • ψ.toLp 2 μ ℝ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (ψ.toLp 2 μ ℝ),
    Lp.coeFn_smul nu (ψ.toLp 2 μ ℝ), ψ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
    Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))]
    with x hTKx hsmul hψx hKx
  rw [hTKx, hsmul, Pi.smul_apply, smul_eq_mul, hψx, ← heig x]
  refine integral_congr_ae ?_
  filter_upwards [hKx, ψ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hKxy hψy
  rw [hKxy, hψy]

private lemma tendsto_integral_mul_of_unif {ι : Type*} (F : Finset ι → X → ℝ)
    (f : X → ℝ) (hF_cont : ∀ s, Continuous (F s)) (hf_cont : Continuous f)
    (hF_unif : TendstoUniformly F f atTop) (v : Lp ℝ 2 μ) :
    Tendsto (fun s : Finset ι ↦ ∫ y : X, F s y * v y ∂μ) atTop
      (𝓝 (∫ y : X, f y * v y ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hv_int : Integrable (fun y : X ↦ |v y|) μ := by
    simpa using ((Lp.memLp v).integrable one_le_two).norm
  set I : ℝ := ∫ y : X, |v y| ∂μ
  have hI_pos : 0 < I + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one
  have hint_F (s : Finset ι) : Integrable (fun y : X ↦ F s y * v y) μ :=
    memLp_one_iff_integrable.1
      (((⟨F s, hF_cont s⟩ : C(X, ℝ)).memLp (p := 2) (μ := μ) ℝ).mul (Lp.memLp v))
  have hint_f : Integrable (fun y : X ↦ f y * v y) μ :=
    memLp_one_iff_integrable.1
      (((⟨f, hf_cont⟩ : C(X, ℝ)).memLp (p := 2) (μ := μ) ℝ).mul (Lp.memLp v))
  filter_upwards [(Metric.tendstoUniformly_iff.1 hF_unif) (ε / (I + 1)) (div_pos hε hI_pos)]
    with s hs
  rw [Real.dist_eq, ← integral_sub (hint_F s) hint_f]
  calc |∫ y : X, (F s y * v y - f y * v y) ∂μ|
      = ‖∫ y : X, (F s y * v y - f y * v y) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y : X, ‖F s y * v y - f y * v y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : X, (ε / (I + 1)) * |v y| ∂μ := by
        refine integral_mono ((hint_F s).sub hint_f).norm (hv_int.const_mul _) fun y ↦ ?_
        have hbd : |F s y - f y| ≤ ε / (I + 1) := by
          simpa only [Real.dist_eq, abs_sub_comm] using (hs y).le
        rw [Real.norm_eq_abs, show F s y * v y - f y * v y = (F s y - f y) * v y by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    _ = (ε / (I + 1)) * I := integral_const_mul _ _
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hI_pos]; linarith

private lemma hasSum_of_orthonormal_tsum_inner_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} (b : ι → H) (hb : Orthonormal ℝ b) (x : H)
    (htsum : ∑' i : ι, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2) :
    HasSum (fun i : ι ↦ ⟪b i, x⟫_ℝ • b i) x := by
  classical
  have hnorm_diff (f : Finset ι) :
      ‖x - ∑ i ∈ f, ⟪b i, x⟫_ℝ • b i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ f, ⟪b i, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, sum_inner]
    have h1 : ∑ i ∈ f, ⟪⟪b i, x⟫_ℝ • b i, x⟫_ℝ = ∑ i ∈ f, ⟪b i, x⟫_ℝ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_smul_left, RCLike.conj_to_real, sq]
    have h2 : ∑ i ∈ f, ⟪x, ⟪b i, x⟫_ℝ • b i⟫_ℝ = ∑ i ∈ f, ⟪b i, x⟫_ℝ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_smul_right, real_inner_comm x (b i), sq]
    have h3 : ∑ i ∈ f, ⟪⟪b i, x⟫_ℝ • b i, ∑ j ∈ f, ⟪b j, x⟫_ℝ • b j⟫_ℝ =
        ∑ i ∈ f, ⟪b i, x⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
      have hterm (j : ι) : ⟪b i, ⟪b j, x⟫_ℝ • b j⟫_ℝ = if j = i then ⟪b i, x⟫_ℝ else 0 := by
        rw [inner_smul_right]
        by_cases hij : j = i
        · subst hij; simp [hb.1 j]
        · have h0 : ⟪b i, b j⟫_ℝ = 0 := hb.inner_eq_zero (Ne.symm hij)
          simp [hij, h0]
      have hite : (if i ∈ f then ⟪b i, x⟫_ℝ else 0) = ⟪b i, x⟫_ℝ := by split_ifs; rfl
      simp_rw [hterm, Finset.sum_ite_eq' f i, hite, sq]
    rw [inner_sum, sum_inner, h1, h2, h3]; ring
  have hs_sum : Summable (fun i : ι ↦ ⟪b i, x⟫_ℝ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hb.inner_products_summable x
  have hlim_sq : Tendsto (fun f : Finset ι ↦ ‖x - ∑ i ∈ f, ⟪b i, x⟫_ℝ • b i‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_diff]
    have hsub := (tendsto_const_nhds (x := ‖x‖ ^ 2)).sub hs_sum.hasSum
    rwa [htsum, sub_self] at hsub
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.1 hlim_sq) (ε ^ 2) (sq_pos_of_pos hε)] with f hf
  rw [dist_comm, dist_eq_norm]
  have hsq_lt : ‖x - ∑ i ∈ f, ⟪b i, x⟫_ℝ • b i‖ ^ 2 < ε ^ 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hf
    exact hf
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

private lemma mercer_completeness_aux [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι' : Type*} [DecidableEq ι'] (lam' : ι' → ℝ) (φ' : ι' → C(X, ℝ))
    (hlam'_pos : ∀ j, 0 < lam' j)
    (hφ'_orth : ∀ j₁ j₂, ∫ x, φ' j₁ x * φ' j₂ x ∂μ = if j₁ = j₂ then 1 else 0)
    (hφ'_eig : ∀ j x, ∫ y, K (x, y) * φ' j y ∂μ = lam' j * φ' j x)
    (hlam'_tsum : ∑' j, lam' j = ∫ x, K (x, x) ∂μ)
    {ι : Type*} [DecidableEq ι] (lam : ι → ℝ) (φ : ι → C(X, ℝ))
    (hlam_pos : ∀ i, 0 < lam i)
    (hφ_orth : ∀ i₁ i₂, ∫ x, φ i₁ x * φ i₂ x ∂μ = if i₁ = i₂ then 1 else 0)
    (hφ_eig : ∀ i x, ∫ y, K (x, y) * φ i y ∂μ = lam i * φ i x)
    (hhasSum : ∀ x y, HasSum (fun i ↦ lam i * φ i x * φ i y) (K (x, y))) :
    (∀ j : ι', HasSum (fun i : ι ↦ ⟪(φ i).toLp 2 μ ℝ, (φ' j).toLp 2 μ ℝ⟫_ℝ •
        (φ i).toLp 2 μ ℝ) ((φ' j).toLp 2 μ ℝ)) ∧
      (∀ i : ι, HasSum (fun j : ι' ↦ ⟪(φ i).toLp 2 μ ℝ, (φ' j).toLp 2 μ ℝ⟫_ℝ •
        (φ' j).toLp 2 μ ℝ) ((φ i).toLp 2 μ ℝ)) ∧
      (∀ (i : ι) (j : ι'), ⟪(φ i).toLp 2 μ ℝ, (φ' j).toLp 2 μ ℝ⟫_ℝ ≠ 0 → lam i = lam' j) := by
  obtain ⟨_, hlam'_sum, _, _, _⟩ :=
    mercer_diag_sum_le_and_summable (μ := μ) hK_psd lam' φ' hlam'_pos hφ'_orth hφ'_eig
  obtain ⟨hdiag_fin_le, hlam_sum, hdiag_summ, habs_summ, hterm_summ⟩ :=
    mercer_diag_sum_le_and_summable (μ := μ) hK_psd lam φ hlam_pos hφ_orth hφ_eig
  have hunif_x := tendstoUniformly_mercer_of_hasSum K lam φ hlam_pos hdiag_fin_le
    hdiag_summ habs_summ hterm_summ hhasSum
  let u : ι → Lp ℝ 2 μ := fun i ↦ (φ i).toLp 2 μ ℝ
  let v : ι' → Lp ℝ 2 μ := fun j ↦ (φ' j).toLp 2 μ ℝ
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro i₁ i₂
    rw [← integral_mul_continuousMap_eq_inner_comp]; exact hφ_orth i₁ i₂
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    rw [← integral_mul_continuousMap_eq_inner_comp]; exact hφ'_orth j₁ j₂
  have hu_norm (i : ι) : ‖u i‖ ^ 2 = 1 := by rw [hu_orth.1 i, one_pow]
  have hv_norm (j : ι') : ‖v j‖ ^ 2 = 1 := by rw [hv_orth.1 j, one_pow]
  have hlam_tsum : ∑' i : ι, lam i = ∫ x, K (x, x) ∂μ := by
    have hterm_int (i : ι) : Integrable (fun x : X ↦ lam i * φ i x ^ 2) μ :=
      continuousMap_integrable_comp ⟨_, ((φ i).continuous.pow 2).const_mul _⟩
    have hsum_int (f : Finset ι) :
        (∫ x : X, (∑ i ∈ f, lam i * φ i x ^ 2) ∂μ) = ∑ i ∈ f, lam i := by
      rw [integral_finsetSum f fun i _ ↦ hterm_int i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, show (fun x ↦ φ i x ^ 2) = fun x ↦ φ i x * φ i x from
        funext fun x ↦ sq _, hφ_orth i i]
      simp
    have hlim_int : Tendsto (fun f : Finset ι ↦ ∫ x : X, (∑ i ∈ f, lam i * φ i x ^ 2) ∂μ)
        atTop (𝓝 (∫ x : X, K (x, x) ∂μ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hμ_pos : 0 < μ.real Set.univ + 1 :=
        add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
      set δ : ℝ := ε / (μ.real Set.univ + 1)
      have hδ_pos : 0 < δ := div_pos hε hμ_pos
      filter_upwards [(Metric.tendstoUniformly_iff.1 hunif_x) δ hδ_pos] with f hf
      have hintS : Integrable (fun x : X ↦ ∑ i ∈ f, lam i * φ i x ^ 2) μ :=
        integrable_finsetSum f fun i _ ↦ hterm_int i
      have hintK : Integrable (fun x : X ↦ K (x, x)) μ :=
        continuousMap_integrable_comp
          ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩
      rw [Real.dist_eq, ← integral_sub hintS hintK]
      calc |∫ x : X, ((∑ i ∈ f, lam i * φ i x ^ 2) - K (x, x)) ∂μ|
          = ‖∫ x : X, ((∑ i ∈ f, lam i * φ i x ^ 2) - K (x, x)) ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x : X, ‖(∑ i ∈ f, lam i * φ i x ^ 2) - K (x, x)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : X, δ ∂μ := integral_mono (hintS.sub hintK).norm (integrable_const δ) fun x ↦ by
            have hx := hf (x, x)
            rw [Real.dist_eq, abs_sub_comm] at hx
            rw [Real.norm_eq_abs, show (∑ i ∈ f, lam i * φ i x ^ 2) =
              ∑ i ∈ f, lam i * φ i x * φ i x from Finset.sum_congr rfl fun i _ ↦ by ring]
            exact hx.le
        _ = δ * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
        _ < δ * (μ.real Set.univ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos
        _ = ε := div_mul_cancel₀ ε hμ_pos.ne'
    simp_rw [hsum_int] at hlim_int
    exact tendsto_nhds_unique hlam_sum.hasSum hlim_int
  have hcoeff_eq : ∀ (i : ι) (j : ι'), ⟪u i, v j⟫_ℝ ≠ 0 → lam i = lam' j := by
    intro i j hij
    set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
    have hTK_symm :=
      (isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (μ := μ) (K := K) hK_psd).isSymmetric
    have hTu : T_K (u i) = lam i • u i :=
      hilbertSchmidtIntegralCLM_toLp_of_eig K (φ i) (lam i) (hφ_eig i)
    have hTv : T_K (v j) = lam' j • v j :=
      hilbertSchmidtIntegralCLM_toLp_of_eig K (φ' j) (lam' j) (hφ'_eig j)
    have hsym : ⟪T_K (u i), v j⟫_ℝ = ⟪u i, T_K (v j)⟫_ℝ := hTK_symm (u i) (v j)
    rw [hTu, hTv, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
    have hsub : (lam i - lam' j) * ⟪u i, v j⟫_ℝ = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_right hij)
  have hv_expand (j : ι') : HasSum (fun i : ι ↦ ⟪u i, v j⟫_ℝ • u i) (v j) := by
    let h_lim : C(X, ℝ) :=
      ⟨fun x ↦ ∫ y : X, K (x, y) * φ' j y ∂μ, continuous_integral_kernel_mul_comp K (v j) |>.congr
        fun x ↦ (kernel_integral_eq_of_toLp_eq_comp K rfl x).symm⟩
    let h_f : Finset ι → C(X, ℝ) := fun f ↦
      ⟨fun x ↦ ∑ i ∈ f, (lam i * ⟪u i, v j⟫_ℝ) * φ i x, by fun_prop⟩
    have h_lim_toLp : h_lim.toLp 2 μ ℝ = lam' j • v j := by
      refine Lp.ext ?_
      filter_upwards [h_lim.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
        Lp.coeFn_smul (lam' j) (v j), (φ' j).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)]
        with x hx hsmul hφ'
      rw [hx, hsmul, Pi.smul_apply, smul_eq_mul, hφ']; exact hφ'_eig j x
    have h_f_toLp (f : Finset ι) : (h_f f).toLp 2 μ ℝ = ∑ i ∈ f, (lam i * ⟪u i, v j⟫_ℝ) • u i := by
      refine Lp.ext ?_
      have hsum_ae : ((∑ i ∈ f, (lam i * ⟪u i, v j⟫_ℝ) • u i : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
          fun x ↦ ∑ i ∈ f, (lam i * ⟪u i, v j⟫_ℝ) * φ i x := by
        induction f using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; rw [hx]; simp
        | insert a f ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add ((lam a * ⟪u a, v j⟫_ℝ) • u a)
              (∑ i ∈ f, (lam i * ⟪u i, v j⟫_ℝ) • u i),
            Lp.coeFn_smul (lam a * ⟪u a, v j⟫_ℝ) (u a),
            (φ a).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ), ih] with x hadd hsmul hφ ihx
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hφ, ihx,
            Finset.sum_insert ha]
      filter_upwards [(h_f f).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ), hsum_ae] with x hx hsum
      rw [hx, hsum]; rfl
    have h_f_tendsto : Tendsto (fun f : Finset ι ↦ ∑ i ∈ f, (lam i * ⟪u i, v j⟫_ℝ) • u i)
        atTop (𝓝 (lam' j • v j)) := by
      rw [← h_lim_toLp]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hI_pos : 0 < (∫ y : X, |φ' j y| ∂μ) + 1 :=
        add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one
      have hμ_pos : 0 < μ.real Set.univ + 1 :=
        add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
      set δ : ℝ := ε / (Real.sqrt (μ.real Set.univ + 1) * ((∫ y : X, |φ' j y| ∂μ) + 1))
      have hδ_pos : 0 < δ :=
        div_pos hε (mul_pos (Real.sqrt_pos.2 hμ_pos) hI_pos)
      filter_upwards [(Metric.tendstoUniformly_iff.1 hunif_x) δ hδ_pos] with f hf
      rw [dist_eq_norm, ← h_f_toLp f]
      have hdiff_toLp : (h_f f).toLp 2 μ ℝ - h_lim.toLp 2 μ ℝ = (h_f f - h_lim).toLp 2 μ ℝ := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub ((h_f f).toLp 2 μ ℝ) (h_lim.toLp 2 μ ℝ),
          (h_f f).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
          h_lim.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
          (h_f f - h_lim).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hsub hf' hl hfl
        rw [hsub, Pi.sub_apply, hf', hl, hfl, sub_apply]
      rw [hdiff_toLp]
      have hpt (x : X) : |h_f f x - h_lim x| ≤ δ * ((∫ y : X, |φ' j y| ∂μ) + 1) := by
        have hfx_int : h_f f x = ∫ y : X, (∑ i ∈ f, lam i * φ i x * φ i y) * φ' j y ∂μ := by
          have hint_i (i : ι) : Integrable (fun y : X ↦ (lam i * φ i x * φ i y) * φ' j y) μ :=
            continuousMap_integrable_comp
              ⟨_, ((continuous_const.mul (φ i).continuous).mul (φ' j).continuous)⟩
          simp_rw [h_f, ContinuousMap.coe_mk, Finset.sum_mul,
            integral_finsetSum f fun i _ ↦ hint_i i]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [mul_assoc]
          rw [integral_const_mul, integral_const_mul, ← integral_mul_continuousMap_eq_inner_comp]
          ring
        have hintK : Integrable (fun y : X ↦ K (x, y) * φ' j y) μ :=
          continuousMap_integrable_comp
            ⟨_, (K.continuous.comp (Continuous.prodMk_right x)).mul (φ' j).continuous⟩
        have hintS : Integrable (fun y : X ↦ (∑ i ∈ f, lam i * φ i x * φ i y) * φ' j y) μ :=
          continuousMap_integrable_comp
            ⟨_, (continuous_finsetSum f fun i _ ↦ continuous_const.mul (φ i).continuous).mul
              (φ' j).continuous⟩
        dsimp only [h_lim, ContinuousMap.coe_mk]
        rw [hfx_int, ← integral_sub hintS hintK]
        calc |∫ y : X, ((∑ i ∈ f, lam i * φ i x * φ i y) * φ' j y - K (x, y) * φ' j y) ∂μ|
            = ‖∫ y : X, ((∑ i ∈ f, lam i * φ i x * φ i y) * φ' j y - K (x, y) * φ' j y) ∂μ‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ y : X, ‖(∑ i ∈ f, lam i * φ i x * φ i y) * φ' j y - K (x, y) * φ' j y‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ y : X, δ * |φ' j y| ∂μ := by
              refine integral_mono (hintS.sub hintK).norm
                ((continuousMap_integrable_comp (φ' j)).abs.const_mul δ) fun y ↦ ?_
              have hy : |(∑ i ∈ f, lam i * φ i x * φ i y) - K (x, y)| ≤ δ := by
                rw [abs_sub_comm, ← Real.dist_eq]
                exact (hf (x, y)).le
              rw [Real.norm_eq_abs, show (∑ i ∈ f, lam i * φ i x * φ i y) * φ' j y -
                  K (x, y) * φ' j y =
                  ((∑ i ∈ f, lam i * φ i x * φ i y) - K (x, y)) * φ' j y by ring, abs_mul]
              exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
          _ = δ * ∫ y : X, |φ' j y| ∂μ := integral_const_mul _ _
          _ ≤ δ * ((∫ y : X, |φ' j y| ∂μ) + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ_pos.le
      have hnorm_sq : ‖(h_f f - h_lim).toLp 2 μ ℝ‖ ^ 2 < ε ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hint : (∫ x : X, ⟪((h_f f - h_lim).toLp 2 μ ℝ) x,
            ((h_f f - h_lim).toLp 2 μ ℝ) x⟫_ℝ ∂μ) =
            ∫ x : X, (h_f f x - h_lim x) ^ 2 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [(h_f f - h_lim).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hx
          rw [hx, RCLike.inner_apply, RCLike.conj_to_real, sub_apply, sq]
        rw [hint]
        calc ∫ x : X, (h_f f x - h_lim x) ^ 2 ∂μ
            ≤ ∫ _ : X, (δ * ((∫ y : X, |φ' j y| ∂μ) + 1)) ^ 2 ∂μ :=
              integral_mono (continuousMap_integrable_comp ((h_f f - h_lim) ^ 2))
                (integrable_const _) fun x ↦ by
                  rw [← sq_abs (h_f f x - h_lim x)]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
          _ = (δ * ((∫ y : X, |φ' j y| ∂μ) + 1)) ^ 2 * μ.real Set.univ := by
              rw [integral_const, smul_eq_mul, mul_comm]
          _ < (δ * ((∫ y : X, |φ' j y| ∂μ) + 1)) ^ 2 * (μ.real Set.univ + 1) :=
              mul_lt_mul_of_pos_left (lt_add_one _) (sq_pos_of_pos (mul_pos hδ_pos hI_pos))
          _ = ε ^ 2 := by
              dsimp only [δ]
              rw [div_mul_eq_div_div, div_mul_cancel₀ _ hI_pos.ne', div_pow,
                Real.sq_sqrt hμ_pos.le, div_mul_cancel₀ (ε ^ 2) hμ_pos.ne']
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hnorm_sq
    have hscaled := h_f_tendsto.const_smul (lam' j)⁻¹
    rw [smul_smul, inv_mul_cancel₀ (hlam'_pos j).ne', one_smul] at hscaled
    refine hscaled.congr fun f ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    congr 1
    by_cases hij : ⟪u i, v j⟫_ℝ = 0
    · simp [hij]
    · rw [hcoeff_eq i j hij, inv_mul_cancel_left₀ (hlam'_pos j).ne']
  have hu_expand (i : ι) : HasSum (fun j : ι' ↦ ⟪u i, v j⟫_ℝ • v j) (u i) := by
    have hv_sq (j : ι') : ∑' i' : ι, ⟪u i', v j⟫_ℝ ^ 2 = 1 := by
      have hnorm_sum (f : Finset ι) :
          ‖∑ i' ∈ f, ⟪u i', v j⟫_ℝ • u i'‖ ^ 2 = ∑ i' ∈ f, ⟪u i', v j⟫_ℝ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i₁ hi₁ ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
        have hterm (i₂ : ι) :
            ⟪u i₁, ⟪u i₂, v j⟫_ℝ • u i₂⟫_ℝ = if i₂ = i₁ then ⟪u i₁, v j⟫_ℝ else 0 := by
          rw [inner_smul_right]
          by_cases h12 : i₂ = i₁
          · subst h12; simp [hu_orth.1 i₂]
          · have h0 : ⟪u i₁, u i₂⟫_ℝ = 0 := hu_orth.inner_eq_zero (Ne.symm h12)
            simp [h12, h0]
        have hite : (if i₁ ∈ f then ⟪u i₁, v j⟫_ℝ else 0) = ⟪u i₁, v j⟫_ℝ := by split_ifs; rfl
        simp_rw [hterm, Finset.sum_ite_eq' f i₁, hite, sq]
      have hhasSum_sq : HasSum (fun i' : ι ↦ ⟪u i', v j⟫_ℝ ^ 2) (‖v j‖ ^ 2) := by
        change Tendsto (fun f : Finset ι ↦ ∑ i' ∈ f, ⟪u i', v j⟫_ℝ ^ 2) atTop (𝓝 (‖v j‖ ^ 2))
        simp_rw [← hnorm_sum]
        exact (continuous_norm.pow 2).continuousAt.tendsto.comp (hv_expand j)
      exact hhasSum_sq.tsum_eq.trans (hv_norm j)
    have hs_u (j : ι') : Summable (fun i' : ι ↦ ⟪u i', v j⟫_ℝ ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs] using hu_orth.inner_products_summable (v j)
    have hs_v (i' : ι) : Summable (fun j : ι' ↦ ⟪u i', v j⟫_ℝ ^ 2) := by
      have hs : Summable (fun j : ι' ↦ ⟪v j, u i'⟫_ℝ ^ 2) := by
        simpa only [Real.norm_eq_abs, sq_abs] using hv_orth.inner_products_summable (u i')
      exact hs.congr fun j ↦ by rw [real_inner_comm]
    have hcomm : ∑' j : ι', lam' j = ∑' i' : ι, lam i' * (∑' j : ι', ⟪u i', v j⟫_ℝ ^ 2) := by
      have h1 : ∑' j : ι', lam' j = ∑' j : ι', ∑' i' : ι, lam i' * ⟪u i', v j⟫_ℝ ^ 2 := by
        refine tsum_congr fun j ↦ ?_
        have hmul : lam' j = ∑' i' : ι, lam' j * ⟪u i', v j⟫_ℝ ^ 2 := by
          rw [tsum_mul_left, hv_sq j, mul_one]
        rw [hmul]
        refine tsum_congr fun i' ↦ ?_
        by_cases hij : ⟪u i', v j⟫_ℝ = 0
        · simp [hij]
        · rw [hcoeff_eq i' j hij]
      have hcomm_enn :
          (∑' j : ι', ∑' i' : ι, ENNReal.ofReal (lam i' * ⟪u i', v j⟫_ℝ ^ 2)) =
            ∑' i' : ι, ∑' j : ι', ENNReal.ofReal (lam i' * ⟪u i', v j⟫_ℝ ^ 2) :=
        tsum_comm
      have h_enn_eq : ENNReal.ofReal (∑' j : ι', lam' j) =
          ENNReal.ofReal (∑' i' : ι, lam i' * (∑' j : ι', ⟪u i', v j⟫_ℝ ^ 2)) := by
        have hs_row (j : ι') : Summable (fun i' : ι ↦ lam i' * ⟪u i', v j⟫_ℝ ^ 2) := by
          refine ((hs_u j).mul_left (lam' j)).congr fun i' ↦ ?_
          by_cases hij : ⟪u i', v j⟫_ℝ = 0
          · simp [hij]
          · rw [hcoeff_eq i' j hij]
        have hs_outer : Summable (fun j : ι' ↦ ∑' i' : ι, lam i' * ⟪u i', v j⟫_ℝ ^ 2) := by
          refine hlam'_sum.congr fun j ↦ ?_
          have hmul : lam' j = ∑' i' : ι, lam' j * ⟪u i', v j⟫_ℝ ^ 2 := by
            rw [tsum_mul_left, hv_sq j, mul_one]
          rw [hmul]
          refine tsum_congr fun i' ↦ ?_
          by_cases hij : ⟪u i', v j⟫_ℝ = 0
          · simp [hij]
          · rw [hcoeff_eq i' j hij]
        have hs_col (i' : ι) : Summable (fun j : ι' ↦ lam i' * ⟪u i', v j⟫_ℝ ^ 2) :=
          (hs_v i').mul_left (lam i')
        have hs_outer' : Summable (fun i' : ι ↦ ∑' j : ι', lam i' * ⟪u i', v j⟫_ℝ ^ 2) := by
          refine Summable.of_nonneg_of_le
            (fun i' ↦ tsum_nonneg fun j ↦ mul_nonneg (hlam_pos i').le (sq_nonneg _))
            (fun i' ↦ ?_) hlam_sum
          rw [tsum_mul_left]
          have hle1 : (∑' j : ι', ⟪u i', v j⟫_ℝ ^ 2) ≤ 1 := by
            have hb := hv_orth.tsum_inner_products_le (u i')
            simpa only [Real.norm_eq_abs, sq_abs, hu_norm i', real_inner_comm (v _) (u i')]
              using hb
          exact mul_le_of_le_one_right (hlam_pos i').le hle1
        rw [h1, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ tsum_nonneg fun i' ↦
            mul_nonneg (hlam_pos i').le (sq_nonneg _)) hs_outer]
        have hL : (∑' j : ι', ENNReal.ofReal (∑' i' : ι, lam i' * ⟪u i', v j⟫_ℝ ^ 2)) =
            ∑' j : ι', ∑' i' : ι, ENNReal.ofReal (lam i' * ⟪u i', v j⟫_ℝ ^ 2) :=
          tsum_congr fun j ↦ ENNReal.ofReal_tsum_of_nonneg
            (fun i' ↦ mul_nonneg (hlam_pos i').le (sq_nonneg _)) (hs_row j)
        have hR : (∑' i' : ι, ENNReal.ofReal (∑' j : ι', lam i' * ⟪u i', v j⟫_ℝ ^ 2)) =
            ∑' i' : ι, ∑' j : ι', ENNReal.ofReal (lam i' * ⟪u i', v j⟫_ℝ ^ 2) :=
          tsum_congr fun i' ↦ ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ mul_nonneg (hlam_pos i').le (sq_nonneg _)) (hs_col i')
        rw [hL, hcomm_enn, ← hR, ← ENNReal.ofReal_tsum_of_nonneg
          (fun i' ↦ tsum_nonneg fun j ↦ mul_nonneg (hlam_pos i').le (sq_nonneg _)) hs_outer']
        congr 1; exact tsum_congr fun i' ↦ tsum_mul_left
      exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun j ↦ (hlam'_pos j).le)
        (tsum_nonneg fun i' ↦ mul_nonneg (hlam_pos i').le
          (tsum_nonneg fun j ↦ sq_nonneg _))).1 h_enn_eq
    have hterm_nn (i' : ι) : 0 ≤ lam i' * (1 - ∑' j : ι', ⟪u i', v j⟫_ℝ ^ 2) := by
      have hb := hv_orth.tsum_inner_products_le (u i')
      have hle1 : (∑' j : ι', ⟪u i', v j⟫_ℝ ^ 2) ≤ 1 := by
        simpa only [Real.norm_eq_abs, sq_abs, hu_norm i', real_inner_comm (v _) (u i')] using hb
      exact mul_nonneg (hlam_pos i').le (sub_nonneg.2 hle1)
    have hs_diff : Summable (fun i' : ι ↦ lam i' * (1 - ∑' j : ι', ⟪u i', v j⟫_ℝ ^ 2)) := by
      refine Summable.of_nonneg_of_le hterm_nn (fun i' ↦ ?_) hlam_sum
      exact mul_le_of_le_one_right (hlam_pos i').le
        (sub_le_self 1 (tsum_nonneg fun j ↦ sq_nonneg _))
    have htsum_zero : (∑' i' : ι, lam i' * (1 - ∑' j : ι', ⟪u i', v j⟫_ℝ ^ 2)) = 0 := by
      have hs2 : Summable (fun i' : ι ↦ lam i' * ∑' j : ι', ⟪u i', v j⟫_ℝ ^ 2) := by
        refine Summable.of_nonneg_of_le
          (fun i' ↦ mul_nonneg (hlam_pos i').le (tsum_nonneg fun j ↦ sq_nonneg _))
          (fun i' ↦ ?_) hlam_sum
        have hb := hv_orth.tsum_inner_products_le (u i')
        have hle1 : (∑' j : ι', ⟪u i', v j⟫_ℝ ^ 2) ≤ 1 := by
          simpa only [Real.norm_eq_abs, sq_abs, hu_norm i', real_inner_comm (v _) (u i')] using hb
        exact mul_le_of_le_one_right (hlam_pos i').le hle1
      have hsub_eq : (fun i' : ι ↦ lam i' * (1 - ∑' j : ι', ⟪u i', v j⟫_ℝ ^ 2)) =
          fun i' ↦ lam i' - lam i' * ∑' j : ι', ⟪u i', v j⟫_ℝ ^ 2 := by
        ext i'; ring
      rw [hsub_eq, hlam_sum.tsum_sub hs2, ← hcomm, hlam'_tsum, hlam_tsum, sub_self]
    have hi_le : lam i * (1 - ∑' j : ι', ⟪u i, v j⟫_ℝ ^ 2) ≤ 0 :=
      htsum_zero ▸ hs_diff.le_tsum i (fun k _ ↦ hterm_nn k)
    have hi_zero : lam i * (1 - ∑' j : ι', ⟪u i, v j⟫_ℝ ^ 2) = 0 :=
      le_antisymm hi_le (hterm_nn i)
    have h1_sub : 1 - ∑' j : ι', ⟪u i, v j⟫_ℝ ^ 2 = 0 :=
      (mul_eq_zero.1 hi_zero).resolve_left (hlam_pos i).ne'
    have htsum_i : ∑' j : ι', ⟪v j, u i⟫_ℝ ^ 2 = ‖u i‖ ^ 2 := by
      have hcomm_i : (∑' j : ι', ⟪v j, u i⟫_ℝ ^ 2) = ∑' j : ι', ⟪u i, v j⟫_ℝ ^ 2 :=
        tsum_congr fun j ↦ by rw [real_inner_comm]
      rw [hcomm_i, hu_norm i]; linarith
    refine (hasSum_of_orthonormal_tsum_inner_sq v hv_orth (u i) htsum_i).congr_fun fun j ↦ ?_
    rw [real_inner_comm]
  exact ⟨hv_expand, hu_expand, hcoeff_eq⟩

/-- **Trace-saturated eigenfamily completeness and spectral uniqueness**: if `(lam', φ')` is any
continuous `L²(μ)`-orthonormal family of positive eigenfunctions of `K : C(X × X, ℝ)` satisfying
`∑' j, lam' j = ∫ x, K (x, x) ∂μ`, then `(lam', φ')` automatically satisfies:
1. Summability of `lam'` and the Hilbert–Schmidt norm identity
   `∑' j, lam' j ^ 2 = ∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ`;
2. Pointwise, absolute, and uniform convergence of `∑ j ∈ f, lam' j * φ' j x * φ' j y` to `K`;
3. Eigenvalue multiplicity equivalence `Nonempty ({j : ι' // lam' j = ν} ≃ {i : ι // lam i = ν})`
   for every `ν > 0` against any Mercer expansion `(ι, lam, φ)` of `K`. -/
theorem mercer_completeness_of_tsum_eq [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι' : Type*} [DecidableEq ι'] (lam' : ι' → ℝ) (φ' : ι' → C(X, ℝ))
    (hlam'_pos : ∀ j, 0 < lam' j)
    (hφ'_orth : ∀ j₁ j₂, ∫ x, φ' j₁ x * φ' j₂ x ∂μ = if j₁ = j₂ then 1 else 0)
    (hφ'_eig : ∀ j x, ∫ y, K (x, y) * φ' j y ∂μ = lam' j * φ' j x)
    (hlam'_tsum : ∑' j, lam' j = ∫ x, K (x, x) ∂μ) :
    Summable lam' ∧
      (∑' j, lam' j ^ 2 = ∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ) ∧
      (∀ x y, HasSum (fun j ↦ lam' j * φ' j x * φ' j y) (K (x, y))) ∧
      (∀ x y, Summable (fun j ↦ |lam' j * φ' j x * φ' j y|)) ∧
      TendstoUniformly
        (fun f : Finset ι' ↦ fun p : X × X ↦ ∑ j ∈ f, lam' j * φ' j p.1 * φ' j p.2) K atTop ∧
      (∀ {ι : Type*} [DecidableEq ι] (lam : ι → ℝ) (φ : ι → C(X, ℝ)),
        (∀ i, 0 < lam i) →
        (∀ i₁ i₂, ∫ x, φ i₁ x * φ i₂ x ∂μ = if i₁ = i₂ then 1 else 0) →
        (∀ i x, ∫ y, K (x, y) * φ i y ∂μ = lam i * φ i x) →
        (∀ x y, HasSum (fun i ↦ lam i * φ i x * φ i y) (K (x, y))) →
        ∀ ν : ℝ, 0 < ν → Nonempty ({j : ι' // lam' j = ν} ≃ {i : ι // lam i = ν})) := by
  classical
  obtain ⟨hdiag'_fin_le, hlam'_sum, hdiag'_summ, habs'_summ, hterm'_summ⟩ :=
    mercer_diag_sum_le_and_summable (μ := μ) hK_psd lam' φ' hlam'_pos hφ'_orth hφ'_eig
  obtain ⟨ι₀, _, _, lam₀, φ₀, hlam₀_pos, _, _, _, hφ₀_orth, hφ₀_eig, hhasSum₀, _, _⟩ :=
    exists_mercerExpansion (μ := μ) hK_psd
  let v : ι' → Lp ℝ 2 μ := fun j ↦ (φ' j).toLp 2 μ ℝ
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    rw [← integral_mul_continuousMap_eq_inner_comp]; exact hφ'_orth j₁ j₂
  obtain ⟨hv_expand₀, hu_expand₀, _⟩ := mercer_completeness_aux hK_psd lam' φ' hlam'_pos hφ'_orth
    hφ'_eig hlam'_tsum lam₀ φ₀ hlam₀_pos hφ₀_orth hφ₀_eig hhasSum₀
  have hhasSum' (x y : X) : HasSum (fun j : ι' ↦ lam' j * φ' j x * φ' j y) (K (x, y)) := by
    let F : Finset ι' → X → ℝ := fun f z ↦ ∑ j ∈ f, lam' j * φ' j x * φ' j z
    have hF_cont (f : Finset ι') : Continuous (F f) :=
      continuous_finsetSum f fun j _ ↦ continuous_const.mul (φ' j).continuous
    have hF_unif := tendstoUniformly_mercer_row K lam' φ' hlam'_pos hdiag'_fin_le hdiag'_summ
      habs'_summ hterm'_summ x
    let hx_fun : X → ℝ := fun z ↦ ∑' j : ι', lam' j * φ' j x * φ' j z
    have hx_cont : Continuous hx_fun := hF_unif.continuous (Eventually.of_forall hF_cont).frequently
    let diff : C(X, ℝ) := ⟨fun z ↦ K (x, z) - hx_fun z,
      (K.continuous.comp (Continuous.prodMk_right x)).sub hx_cont⟩
    have hdiff_orth_v (j : ι') : ⟪diff.toLp 2 μ ℝ, v j⟫_ℝ = 0 := by
      have hinner : ⟪diff.toLp 2 μ ℝ, v j⟫_ℝ = ∫ z : X, (K (x, z) - hx_fun z) * φ' j z ∂μ := by
        rw [real_inner_comm, inner_lp_continuousMap_eq_integral_comp]
        refine integral_congr_ae ?_
        filter_upwards [(φ' j).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with z hz
        dsimp only [diff, ContinuousMap.coe_mk, v]
        rw [hz]
      have hint1 : Integrable (fun z : X ↦ K (x, z) * φ' j z) μ :=
        continuousMap_integrable_comp
          ⟨_, (K.continuous.comp (Continuous.prodMk_right x)).mul (φ' j).continuous⟩
      have hint2 : Integrable (fun z : X ↦ hx_fun z * φ' j z) μ :=
        continuousMap_integrable_comp ⟨_, hx_cont.mul (φ' j).continuous⟩
      rw [hinner]
      have hsub_int : (∫ z : X, (K (x, z) - hx_fun z) * φ' j z ∂μ) =
          (∫ z : X, K (x, z) * φ' j z ∂μ) - (∫ z : X, hx_fun z * φ' j z ∂μ) := by
        simp_rw [sub_mul]; exact integral_sub hint1 hint2
      rw [hsub_int, hφ'_eig j x]
      have hlim_F : Tendsto (fun f : Finset ι' ↦ ∫ z : X, F f z * (v j) z ∂μ) atTop
          (𝓝 (∫ z : X, hx_fun z * (v j) z ∂μ)) :=
        tendsto_integral_mul_of_unif F hx_fun hF_cont hx_cont hF_unif (v j)
      have hlim_F' : Tendsto (fun f : Finset ι' ↦ ∫ z : X, F f z * φ' j z ∂μ) atTop
          (𝓝 (∫ z : X, hx_fun z * φ' j z ∂μ)) := by
        have hae : (φ' j : X → ℝ) =ᵐ[μ] v j := ((φ' j).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)).symm
        have heq_target : ∫ z : X, hx_fun z * (v j) z ∂μ = ∫ z : X, hx_fun z * φ' j z ∂μ :=
          integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
        rw [← heq_target]
        exact hlim_F.congr' (Eventually.of_forall fun f ↦
          integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz]))
      have hev_eq : ∀ᶠ f : Finset ι' in atTop, ∫ z : X, F f z * φ' j z ∂μ = lam' j * φ' j x := by
        filter_upwards [eventually_ge_atTop ({j} : Finset ι')] with f hf
        have hint_r (r : ι') : Integrable (fun z : X ↦ (lam' r * φ' r x * φ' r z) * φ' j z) μ :=
          continuousMap_integrable_comp
            ⟨_, (continuous_const.mul (φ' r).continuous).mul (φ' j).continuous⟩
        simp_rw [F, Finset.sum_mul, integral_finsetSum f fun r _ ↦ hint_r r]
        have hterm (r : ι') : ∫ z : X, (lam' r * φ' r x * φ' r z) * φ' j z ∂μ =
            if r = j then lam' j * φ' j x else 0 := by
          simp_rw [mul_assoc]
          rw [integral_const_mul, integral_const_mul, hφ'_orth r j]
          split_ifs with hrj
          · subst hrj; ring
          · simp
        have hjf : j ∈ f := hf (Finset.mem_singleton_self j)
        have hite : (if j ∈ f then lam' j * φ' j x else 0) = lam' j * φ' j x := by split_ifs; rfl
        simp_rw [hterm, Finset.sum_ite_eq' f j, hite]
      rw [tendsto_nhds_unique hlim_F'
        (tendsto_const_nhds.congr' (hev_eq.mono fun _ hf ↦ hf.symm)), sub_self]
    have hdiff_orth_u₀ (i : ι₀) : ⟪diff.toLp 2 μ ℝ, (φ₀ i).toLp 2 μ ℝ⟫_ℝ = 0 := by
      have hhas := (innerSL ℝ (diff.toLp 2 μ ℝ)).hasSum (hu_expand₀ i)
      have hhas0 : HasSum (fun _ : ι' ↦ (0 : ℝ)) ⟪diff.toLp 2 μ ℝ, (φ₀ i).toLp 2 μ ℝ⟫_ℝ :=
        hhas.congr_fun fun j ↦ by
          change 0 = ⟪diff.toLp 2 μ ℝ, ⟪(φ₀ i).toLp 2 μ ℝ, v j⟫_ℝ • v j⟫_ℝ
          rw [inner_smul_right, hdiff_orth_v j, mul_zero]
      exact hhas0.unique hasSum_zero
    have hnorm_diff : ‖diff.toLp 2 μ ℝ‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hint : (∫ z : X, ⟪(diff.toLp 2 μ ℝ) z, (diff.toLp 2 μ ℝ) z⟫_ℝ ∂μ) =
          ∫ z : X, K (x, z) * diff z ∂μ - ∫ z : X, hx_fun z * diff z ∂μ := by
        have hint1 : Integrable (fun z : X ↦ K (x, z) * diff z) μ :=
          continuousMap_integrable_comp
            ⟨_, (K.continuous.comp (Continuous.prodMk_right x)).mul diff.continuous⟩
        have hint2 : Integrable (fun z : X ↦ hx_fun z * diff z) μ :=
          continuousMap_integrable_comp ⟨_, hx_cont.mul diff.continuous⟩
        have hae : (fun z : X ↦ ⟪(diff.toLp 2 μ ℝ) z, (diff.toLp 2 μ ℝ) z⟫_ℝ) =ᵐ[μ]
            fun z ↦ K (x, z) * diff z - hx_fun z * diff z := by
          filter_upwards [diff.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with z hz
          rw [hz, RCLike.inner_apply, RCLike.conj_to_real]
          dsimp only [diff, ContinuousMap.coe_mk]
          ring
        rw [integral_congr_ae hae, integral_sub hint1 hint2]
      have hK_diff : ∫ z : X, K (x, z) * diff z ∂μ = 0 := by
        obtain ⟨hdiag₀_fin, _, hdiag₀_summ, habs₀_summ, hterm₀_summ⟩ :=
          mercer_diag_sum_le_and_summable (μ := μ) hK_psd lam₀ φ₀ hlam₀_pos hφ₀_orth hφ₀_eig
        let F₀ : Finset ι₀ → X → ℝ := fun f z ↦ ∑ i ∈ f, lam₀ i * φ₀ i x * φ₀ i z
        have hF₀_cont (f : Finset ι₀) : Continuous (F₀ f) :=
          continuous_finsetSum f fun i _ ↦ continuous_const.mul (φ₀ i).continuous
        have hF₀_unif := tendstoUniformly_mercer_row K lam₀ φ₀ hlam₀_pos hdiag₀_fin hdiag₀_summ
          habs₀_summ hterm₀_summ x
        have hF₀_eq : (fun z ↦ ∑' i : ι₀, lam₀ i * φ₀ i x * φ₀ i z) = fun z ↦ K (x, z) :=
          funext fun z ↦ (hhasSum₀ x z).tsum_eq
        rw [hF₀_eq] at hF₀_unif
        have hlim := tendsto_integral_mul_of_unif F₀ (fun z ↦ K (x, z)) hF₀_cont
          (K.continuous.comp (Continuous.prodMk_right x)) hF₀_unif (diff.toLp 2 μ ℝ)
        have hlim' : Tendsto (fun f : Finset ι₀ ↦ ∫ z : X, F₀ f z * diff z ∂μ) atTop
            (𝓝 (∫ z : X, K (x, z) * diff z ∂μ)) := by
          have hae := (diff.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)).symm
          have ht : ∫ z : X, K (x, z) * (diff.toLp 2 μ ℝ) z ∂μ = ∫ z : X, K (x, z) * diff z ∂μ :=
            integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
          rw [← ht]
          exact hlim.congr' (Eventually.of_forall fun f ↦
            integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz]))
        have hzero : ∀ f : Finset ι₀, ∫ z : X, F₀ f z * diff z ∂μ = 0 := fun f ↦ by
          have hint_i (i : ι₀) : Integrable (fun z : X ↦ (lam₀ i * φ₀ i x * φ₀ i z) * diff z) μ :=
            continuousMap_integrable_comp
              ⟨_, (continuous_const.mul (φ₀ i).continuous).mul diff.continuous⟩
          simp_rw [F₀, Finset.sum_mul, integral_finsetSum f fun i _ ↦ hint_i i]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp_rw [mul_assoc]
          rw [integral_const_mul, integral_const_mul,
            integral_mul_continuousMap_eq_inner_comp (φ₀ i) diff, real_inner_comm, hdiff_orth_u₀ i,
            mul_zero, mul_zero]
        exact tendsto_nhds_unique hlim' (tendsto_const_nhds.congr fun f ↦ (hzero f).symm)
      have hhx_diff : ∫ z : X, hx_fun z * diff z ∂μ = 0 := by
        have hlim := tendsto_integral_mul_of_unif F hx_fun hF_cont hx_cont hF_unif
          (diff.toLp 2 μ ℝ)
        have hae := (diff.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)).symm
        have ht : ∫ z : X, hx_fun z * (diff.toLp 2 μ ℝ) z ∂μ = ∫ z : X, hx_fun z * diff z ∂μ :=
          integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
        have hlim' : Tendsto (fun f : Finset ι' ↦ ∫ z : X, F f z * diff z ∂μ) atTop
            (𝓝 (∫ z : X, hx_fun z * diff z ∂μ)) := by
          rw [← ht]
          exact hlim.congr' (Eventually.of_forall fun f ↦
            integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz]))
        have hzero : ∀ f : Finset ι', ∫ z : X, F f z * diff z ∂μ = 0 := fun f ↦ by
          have hint_j (j : ι') : Integrable (fun z : X ↦ (lam' j * φ' j x * φ' j z) * diff z) μ :=
            continuousMap_integrable_comp
              ⟨_, (continuous_const.mul (φ' j).continuous).mul diff.continuous⟩
          simp_rw [F, Finset.sum_mul, integral_finsetSum f fun j _ ↦ hint_j j]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp_rw [mul_assoc]
          rw [integral_const_mul, integral_const_mul,
            integral_mul_continuousMap_eq_inner_comp (φ' j) diff, real_inner_comm, hdiff_orth_v j,
            mul_zero, mul_zero]
        exact tendsto_nhds_unique hlim' (tendsto_const_nhds.congr fun f ↦ (hzero f).symm)
      rw [hint, hK_diff, hhx_diff, sub_zero]
    have hdiff_toLp : diff.toLp 2 μ ℝ = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_diff)
    have hdiff_zero : diff = 0 := continuousMap_eq_zero_of_toLp_eq_zero_comp diff hdiff_toLp
    have hy0 := congrArg (fun f : C(X, ℝ) ↦ f y) hdiff_zero
    simp only [diff, ContinuousMap.coe_mk, zero_apply, sub_eq_zero] at hy0
    rw [hy0]
    exact (hterm'_summ x y).hasSum
  have hunif' : TendstoUniformly
      (fun f : Finset ι' ↦ fun p : X × X ↦ ∑ j ∈ f, lam' j * φ' j p.1 * φ' j p.2) K atTop :=
    tendstoUniformly_mercer_of_hasSum K lam' φ' hlam'_pos hdiag'_fin_le hdiag'_summ habs'_summ
      hterm'_summ hhasSum'
  have hhs' : ∑' j : ι', lam' j ^ 2 = ∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ :=
    hilbertSchmidt_tsum_sq_of_mercer_tendstoUniformly K lam' φ' hφ'_orth hunif'
  refine ⟨hlam'_sum, hhs', hhasSum', habs'_summ, hunif', ?_⟩
  intro ι _ lam φ hlam_pos hφ_orth hφ_eig hhasSum ν hν
  classical
  obtain ⟨_, hlam_sum, _, _, _⟩ :=
    mercer_diag_sum_le_and_summable (μ := μ) hK_psd lam φ hlam_pos hφ_orth hφ_eig
  obtain ⟨hv_expand, hu_expand, hcoeff_eq⟩ := mercer_completeness_aux hK_psd lam' φ' hlam'_pos
    hφ'_orth hφ'_eig hlam'_tsum lam φ hlam_pos hφ_orth hφ_eig hhasSum
  let u : ι → Lp ℝ 2 μ := fun i ↦ (φ i).toLp 2 μ ℝ
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro i₁ i₂
    rw [← integral_mul_continuousMap_eq_inner_comp]; exact hφ_orth i₁ i₂
  have hfinJ : ({j : ι' | lam' j = ν}).Finite := by
    have hge := Filter.Tendsto.eventually_lt_const hν hlam'_sum.tendsto_cofinite_zero
    refine hge.subset fun j hj ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact hj.symm.le
  have hfinI : ({i : ι | lam i = ν}).Finite := by
    have hge := Filter.Tendsto.eventually_lt_const hν hlam_sum.tendsto_cofinite_zero
    refine hge.subset fun i hi ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact hi.symm.le
  let fJ : Finset {j : ι' // lam' j = ν} := hfinJ.toFinset.subtype fun j ↦ lam' j = ν
  let fI : Finset {i : ι // lam i = ν} := hfinI.toFinset.subtype fun i ↦ lam i = ν
  have hfJ_mem (j : {j : ι' // lam' j = ν}) : j ∈ fJ := by
    rw [Finset.mem_subtype, hfinJ.mem_toFinset]; exact j.property
  have hfI_mem (i : {i : ι // lam i = ν}) : i ∈ fI := by
    rw [Finset.mem_subtype, hfinI.mem_toFinset]; exact i.property
  let E_ν : Submodule ℝ (Lp ℝ 2 μ) :=
    Submodule.span ℝ (Set.range fun i : {i : ι // lam i = ν} ↦ u i.val)
  let F_ν : Submodule ℝ (Lp ℝ 2 μ) :=
    Submodule.span ℝ (Set.range fun j : {j : ι' // lam' j = ν} ↦ v j.val)
  have hEF : E_ν = F_ν := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      have hsum_fin : (∑ j ∈ fJ, ⟪u i.val, v j.val⟫_ℝ • v j.val) = u i.val := by
        have hhas : HasSum (fun j : ι' ↦ ⟪u i.val, v j⟫_ℝ • v j)
            (∑ j ∈ fJ, ⟪u i.val, v j.val⟫_ℝ • v j.val) := by
          have hinj : Function.Injective (Subtype.val : {j : ι' // lam' j = ν} → ι') :=
            Subtype.coe_injective
          rw [← (Function.Injective.hasSum_iff hinj (f := fun j : ι' ↦ ⟪u i.val, v j⟫_ℝ • v j)
            (fun j hj ↦ by
              have hne : lam' j ≠ ν := fun h ↦ hj ⟨⟨j, h⟩, rfl⟩
              have h0 : ⟪u i.val, v j⟫_ℝ = 0 := by
                by_contra hc
                exact hne ((hcoeff_eq i.val j hc).symm.trans i.property)
              rw [h0, zero_smul]))]
          exact hasSum_sum_of_ne_finset_zero fun j hj ↦ False.elim (hj (hfJ_mem j))
        exact hhas.unique (hu_expand i.val)
      dsimp only
      rw [← hsum_fin]
      exact Submodule.sum_mem F_ν fun j _ ↦
        Submodule.smul_mem F_ν _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      have hsum_fin : (∑ i ∈ fI, ⟪u i.val, v j.val⟫_ℝ • u i.val) = v j.val := by
        have hhas : HasSum (fun i : ι ↦ ⟪u i, v j.val⟫_ℝ • u i)
            (∑ i ∈ fI, ⟪u i.val, v j.val⟫_ℝ • u i.val) := by
          have hinj : Function.Injective (Subtype.val : {i : ι // lam i = ν} → ι) :=
            Subtype.coe_injective
          rw [← (Function.Injective.hasSum_iff hinj (f := fun i : ι ↦ ⟪u i, v j.val⟫_ℝ • u i)
            (fun i hi ↦ by
              have hne : lam i ≠ ν := fun h ↦ hi ⟨⟨i, h⟩, rfl⟩
              have h0 : ⟪u i, v j.val⟫_ℝ = 0 := by
                by_contra hc
                exact hne ((hcoeff_eq i j.val hc).trans j.property)
              rw [h0, zero_smul]))]
          exact hasSum_sum_of_ne_finset_zero fun i hi ↦ False.elim (hi (hfI_mem i))
        exact hhas.unique (hv_expand j.val)
      dsimp only
      rw [← hsum_fin]
      exact Submodule.sum_mem E_ν fun i _ ↦
        Submodule.smul_mem E_ν _ (Submodule.subset_span ⟨i, rfl⟩)
  let _ : Fintype {j : ι' // lam' j = ν} := ⟨fJ, hfJ_mem⟩
  let _ : Fintype {i : ι // lam i = ν} := ⟨fI, hfI_mem⟩
  have hu_li : LinearIndependent ℝ (fun i : {i : ι // lam i = ν} ↦ u i.val) :=
    (hu_orth.comp _ Subtype.coe_injective).linearIndependent
  have hv_li : LinearIndependent ℝ (fun j : {j : ι' // lam' j = ν} ↦ v j.val) :=
    (hv_orth.comp _ Subtype.coe_injective).linearIndependent
  have hcard : Fintype.card {j : ι' // lam' j = ν} = Fintype.card {i : ι // lam i = ν} := by
    rw [← finrank_span_eq_card hv_li, ← finrank_span_eq_card hu_li]
    change Module.finrank ℝ F_ν = Module.finrank ℝ E_ν
    rw [hEF]
  exact ⟨Fintype.equivOfCardEq hcard⟩

end MercerCompletenessCompact

end MeasureTheory

end
