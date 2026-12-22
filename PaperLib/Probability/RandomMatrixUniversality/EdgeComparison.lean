module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeTelescope

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Full Edge Green-Function Comparison and Gaussian Event Transfer

Completes the 4-moment edge Green-function comparison pipeline and universal Gaussian event
transfer under standard Lean axioms:

1. **Block-coordinate bounds** (`opNorm_le_three_mul_of_blockCoords_entry`,
   `truncBlockGaussCoord_block_props`, `ae_hermOfCoord_blockSubset_props`): deterministic operator
   norm and truncated-Gaussian moment/support bounds on `blockCoords E.T`.
2. **Block reinsertion** (`abs_integral_blockReinsert_le`): telescopes `truncGaussCoord` to
   `truncBlockGaussCoord` along `upperBlock E.T` by splitting along already-reinserted coordinates
   via `map_add_prod_pi_split`, conditioning on the block shift via `edgeEnsembleHypBlockShift`,
   and applying order-2 swaps (`β = 1`, `r₀ = 0`).
3. **Full edge Green-function comparison** (`abs_integral_edgeComparison_le`): combines the
   non-block swap (`abs_integral_nonBlock_swap_le`), block reinsertion, untruncation
   (`abs_integral_fullGaussCoord_sub_truncBlockGaussCoord_le`), and pushforward equivalence
   (`map_hermOfCoord_fullGaussCoord_eq`) to compare `E.mat g` against
   `gaussianProfileMatrix s' g + (E.B + E.M₂)`.
4. **Trace bound and universal Gaussian event transfer** (`im_trace_inv_le_of_entry_loc`,
   `measurable_trace_inv_im`, `measureReal_fullGauss_bad_le`): converts entrywise local laws into
   deterministic Poisson-tail trace bounds and transfers measurable matrix events from
   block-shifted truncated Gaussians to the full perturbed generalized Gaussian ensemble.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability
open scoped BigOperators NNReal ENNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

noncomputable section

/-! ### Section 1: Block-Subset Support Properties and Operator Norm Bounds -/

/-- Any Hermitian matrix `B_add` supported inside `blockCoords T` on a `GoodGraph` with entrywise
bound `‖B_add i j‖ ≤ M` (`0 ≤ M`) has operator norm `‖B_add‖ ≤ 3 * M`. -/
theorem opNorm_le_three_mul_of_blockCoords_entry {N : ℕ} {ε : ℝ} {T : Finset (Fin N × Fin N)}
    (hG : GoodGraph N ε T) {B_add : Matrix (Fin N) (Fin N) ℂ} (hBa_herm : B_add.IsHermitian)
    (hBa_supp : ∀ i j, (i, j) ∉ blockCoords T → B_add i j = 0)
    {M : ℝ} (hM : 0 ≤ M) (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ M) :
    ‖B_add‖ ≤ 3 * M := by
  refine l2_opNorm_le_of_isHermitian_rowSum hBa_herm (by positivity) fun i ↦ ?_
  have hsub : ∑ j : Fin N, ‖B_add i j‖ = ∑ j ∈ comp T i, ‖B_add i j‖ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hnot2 : ¬ twoStepAdj T i j := fun h ↦
      hj (by rw [comp_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    have hnotB : (i, j) ∉ blockCoords T := fun h ↦ hnot2 (twoStepAdj_of_mem_blockCoords h)
    rw [hBa_supp i j hnotB, norm_zero]
  rw [hsub]
  have hcard : ((comp T i).card : ℝ) ≤ 3 := by
    exact_mod_cast card_comp_le_three_of_goodGraph hG i
  calc ∑ j ∈ comp T i, ‖B_add i j‖
      ≤ ∑ _j ∈ comp T i, M := Finset.sum_le_sum fun j _ ↦ hBa_entry i j
    _ = ((comp T i).card : ℝ) * M := by simp
    _ ≤ 3 * M := mul_le_mul_of_nonneg_right hcard hM

/-- On every coordinate `p ∈ blockCoords T`, `truncBlockGaussCoord s' ε T p` has mean zero,
almost-sure cutoff `|x| ≤ N^{-1/3}`, and second moment `≤ 2 * c' / N`. -/
theorem truncBlockGaussCoord_block_props {N : ℕ} (hN : 0 < N) {s' : Fin N → Fin N → ℝ}
    {c' ε : ℝ} (hc' : 0 < c') (hε : 0 < ε) (hnn : ∀ i j, 0 ≤ s' i j)
    (hle : ∀ i j, s' i j ≤ c' / (N : ℝ))
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (T : Finset (Fin N × Fin N)) {p : Fin N × Fin N} (hp : p ∈ blockCoords T) :
    (∫ x, x ∂(truncBlockGaussCoord s' ε T p) = 0) ∧
    (∀ᵐ x ∂(truncBlockGaussCoord s' ε T p), |x| ≤ (N : ℝ) ^ (-(1 : ℝ) / 3)) ∧
    (∫ x, x ^ 2 ∂(truncBlockGaussCoord s' ε T p) ≤ 2 * c' / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ_nn : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hNpos.le _
  have htp : tailProb (fullGaussCoord s' p) ((N : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 1 / 2 :=
    (tailProb_fullGaussCoord_le_half hN hc' hε hnn hle hNlarge p).1
  have heq : truncBlockGaussCoord s' ε T p =
      smallCond (fullGaussCoord s' p) ((N : ℝ) ^ (-(1 : ℝ) / 3)) := by
    rw [truncBlockGaussCoord_def, blockGaussCutoff_def, ite_eq_left hp]
  rw [heq]
  refine ⟨?_, ae_abs_le_smallCond hτ_nn, ?_⟩
  · rw [fullGaussCoord_def]
    exact integral_smallCond_gaussianReal_eq_zero (profileCoordVar s' p) hτ_nn
      (by rw [← fullGaussCoord_def]; linarith)
  · have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (fullGaussCoord s' p) := by
      rw [fullGaussCoord_def]
      have hmem := memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := profileCoordVar s' p) 2 (by simp)
      simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow (by norm_num)
    have hmom2 : ∫ x : ℝ, x ^ 2 ∂(fullGaussCoord s' p) = (profileCoordVar s' p : ℝ) := by
      rw [fullGaussCoord_def, integral_sq_gaussianReal]; ring
    have hv_le : (profileCoordVar s' p : ℝ) ≤ c' / (N : ℝ) := coe_profileCoordVar_le hnn hle p
    have h := (integral_nonneg_smallCond_le htp (fun x ↦ sq_nonneg x) hint2).2
    rw [hmom2] at h
    have hmul := mul_le_mul_of_nonneg_left hv_le (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * (c' / (N : ℝ)) = 2 * c' / (N : ℝ) by ring]

/-- Almost every sample `g` from `Measure.pi` restricted to `R ⊆ blockCoords T` with
`truncBlockGaussCoord` coordinates produces a Hermitian matrix `hermOfCoord g` supported in
`blockCoords T` with entrywise bound `2 * N^{-1/3}`. -/
theorem ae_hermOfCoord_blockSubset_props {N : ℕ} (hN : 0 < N) {s' : Fin N → Fin N → ℝ} {ε : ℝ}
    {T : Finset (Fin N × Fin N)} (hG : GoodGraph N ε T) {R : Finset (Fin N × Fin N)}
    (hR : R ⊆ blockCoords T) :
    ∀ᵐ g ∂(Measure.pi fun c ↦ if c ∈ R then truncBlockGaussCoord s' ε T c else Measure.dirac 0),
      (∀ i j, (i, j) ∉ blockCoords T → hermOfCoord g i j = 0) ∧
      (∀ i j, ‖hermOfCoord g i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ_nn : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hNpos.le _
  let μR : Fin N × Fin N → Measure ℝ :=
    fun c ↦ if c ∈ R then truncBlockGaussCoord s' ε T c else Measure.dirac 0
  have hprob : ∀ c, IsProbabilityMeasure (μR c) := fun c ↦ by
    dsimp only [μR]; split_ifs
    · exact isProbabilityMeasure_truncBlockGaussCoord s' ε T c
    · exact Measure.dirac.isProbabilityMeasure
  have hae_coord : ∀ c : Fin N × Fin N,
      ∀ᵐ g ∂(Measure.pi μR), (c ∉ R → g c = 0) ∧ |g c| ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := by
    intro c
    have hmp := @MeasureTheory.measurePreserving_eval (Fin N × Fin N) (fun _ ↦ ℝ) _ _ _ hprob c
    have h1 : ∀ᵐ x ∂(μR c), (c ∉ R → x = 0) ∧ |x| ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      dsimp only [μR]
      by_cases hc : c ∈ R
      · rw [ite_eq_left hc, truncBlockGaussCoord_def, blockGaussCutoff_def, ite_eq_left (hR hc)]
        filter_upwards [ae_abs_le_smallCond (μ := fullGaussCoord s' c) hτ_nn] with x hx
        exact ⟨fun h ↦ (h hc).elim, hx⟩
      · rw [ite_eq_right hc, ae_dirac_eq]
        exact ⟨fun _ ↦ rfl, by simpa using hτ_nn⟩
    exact hmp.quasiMeasurePreserving.ae h1
  filter_upwards [ae_all_iff.mpr hae_coord] with g hg
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · have hji : (j, i) ∉ blockCoords T := fun h ↦ hij (blockCoords_symm hG h)
    have h1 : g (i, j) = 0 := (hg (i, j)).1 (fun h ↦ hij (hR h))
    have h2 : g (j, i) = 0 := (hg (j, i)).1 (fun h ↦ hji (hR h))
    have hle := norm_hermOfCoord_apply_le g i j
    rw [h1, h2, abs_zero, add_zero] at hle
    exact norm_le_zero_iff.mp hle
  · have hle := norm_hermOfCoord_apply_le g i j
    linarith [(hg (i, j)).2, (hg (j, i)).2]

private lemma integral_prod_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α × β → ℝ} (hf : Integrable f (μ.prod ν)) :
    ∫ p, f p ∂(μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
  integral_prod f hf

private lemma integral_pi_split_eq {N : ℕ} (ν : Fin N × Fin N → Measure ℝ)
    (hν : ∀ c, IsProbabilityMeasure (ν c)) (R : Finset (Fin N × Fin N))
    {f : (Fin N × Fin N → ℝ) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ g, |f g| ≤ 1) :
    ∫ g, f g ∂(Measure.pi ν) =
      ∫ g₁, (∫ g₂, f (g₁ + g₂)
          ∂(Measure.pi fun c ↦ if c ∈ R then Measure.dirac 0 else ν c))
        ∂(Measure.pi fun c ↦ if c ∈ R then ν c else Measure.dirac 0) := by
  let μ₁ : Fin N × Fin N → Measure ℝ := fun c ↦ if c ∈ R then ν c else Measure.dirac 0
  let μ₂ : Fin N × Fin N → Measure ℝ := fun c ↦ if c ∈ R then Measure.dirac 0 else ν c
  have hprob₁ : ∀ c, IsProbabilityMeasure (μ₁ c) := fun c ↦ by
    dsimp only [μ₁]; split_ifs
    · exact hν c
    · exact Measure.dirac.isProbabilityMeasure
  have hprob₂ : ∀ c, IsProbabilityMeasure (μ₂ c) := fun c ↦ by
    dsimp only [μ₂]; split_ifs
    · exact Measure.dirac.isProbabilityMeasure
    · exact hν c
  have hpi₁ : IsProbabilityMeasure (Measure.pi μ₁) :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ μ₁ hprob₁
  have hpi₂ : IsProbabilityMeasure (Measure.pi μ₂) :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ μ₂ hprob₂
  have hfin₁ : IsFiniteMeasure (Measure.pi μ₁) :=
    ⟨by rw [hpi₁.measure_univ]; exact ENNReal.one_lt_top⟩
  have hfin₂ : IsFiniteMeasure (Measure.pi μ₂) :=
    ⟨by rw [hpi₂.measure_univ]; exact ENNReal.one_lt_top⟩
  have hfinP : IsFiniteMeasure ((Measure.pi μ₁).prod (Measure.pi μ₂)) :=
    @Measure.prod.instIsFiniteMeasure _ _ _ _ (Measure.pi μ₁) (Measure.pi μ₂) hfin₁ hfin₂
  rw [← map_add_prod_pi_split ν hν R,
    integral_map continuous_add.measurable.aemeasurable hf_meas.aestronglyMeasurable]
  have hint : Integrable (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ f (p.1 + p.2))
      ((Measure.pi μ₁).prod (Measure.pi μ₂)) :=
    @Integrable.of_bound _ _ _ _ _ hfinP _
      (hf_meas.comp continuous_add.measurable).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hf_bdd (p.1 + p.2))
  exact @integral_prod_prob _ _ _ _ (Measure.pi μ₁) (Measure.pi μ₂) hpi₁ hpi₂ _ hint

/-! ### Section 2: Block Coordinate Reinsertion (`truncGaussCoord` to `truncBlockGaussCoord`) -/

private lemma blockReinsert_step_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 c' : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {s' : Fin N → Fin N → ℝ} (hc' : 0 < c')
    (hs'_nn : ∀ i j, 0 ≤ s' i j) (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ))
    (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (hB_shift : ‖E.B‖ + 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16)
    {E₁ E₂ η β₀ p_bad : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ 1 / 4)
    (hτ_blk_le : Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16)
    (hLocal_shift : ∀ (B_add : Matrix (Fin N) (Fin N) ℂ) (hBa_herm : B_add.IsHermitian)
      (hBa_supp : ∀ i j, (i, j) ∉ blockCoords E.T → B_add i j = 0)
      (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)),
      let E_s := edgeEnsembleHypBlockShift
        (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge Finset.univ)
        hBa_herm (fun i j hij ↦ hBa_supp i j (by rwa [edgeEnsembleHypHybrid_T] at hij)) hBa_entry
      ∃ Ω : Set (Fin N × Fin N → ℝ), MeasurableSet Ω ∧
        (Measure.pi E_s.ν).real Ωᶜ ≤ p_bad ∧
        ∀ g ∈ Ω, ∀ Ev ∈ ({E₁, E₂} : Finset ℝ), ∀ i j : Fin N, twoStepAdj E_s.T i j →
          ‖E_s.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
            blockResolvent E_s.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀)
    {S : Finset (Fin N × Fin N)} (hS : S ⊆ upperBlock E.T)
    {u : Fin N × Fin N} (hu : u ∈ upperBlock E.T) (huS : u ∉ S) :
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    |∫ g, F g ∂(Measure.pi
          (hybridCoord (truncGaussCoord s' ε E.T) (truncBlockGaussCoord s' ε E.T) (symClose S))) -
        ∫ g, F g ∂(Measure.pi
          (hybridCoord (truncGaussCoord s' ε E.T) (truncBlockGaussCoord s' ε E.T)
            (symClose (insert u S))))| ≤
      2 * p_bad + 8192 * edgeCutoffDerivMax * (c' / (N : ℝ)) := by
  intro F
  rcases u with ⟨a, b⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hM := edgeCutoffDerivMax_pos.le
  have hτ_nn : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hNpos.le _
  have h1_le_s2 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hτ_diag_le : (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16 := by nlinarith [hτ_nn, hτ_blk_le]
  rw [upperBlock_def] at hu
  have hu_tri := (Finset.mem_filter.mp hu).1
  have hu_blk : (a, b) ∈ blockCoords E.T := (Finset.mem_filter.mp hu).2
  have hab_le : a ≤ b := upperTri_le hu_tri
  let R := symClose S
  have hS_up : ∀ v ∈ S, v.1 ≤ v.2 := fun v hv ↦ by
    have h := hS hv
    rw [upperBlock_def] at h
    exact upperTri_le (Finset.mem_filter.mp h).1
  have hU_up : ∀ v ∈ upperBlock E.T, v.1 ≤ v.2 := fun v hv ↦ by
    rw [upperBlock_def] at hv
    exact upperTri_le (Finset.mem_filter.mp hv).1
  have hR_sub : R ⊆ blockCoords E.T := by
    rw [← symClose_upperBlock_eq E.hT]
    intro p hp
    rw [mem_symClose_iff_of_upper hS_up] at hp
    rw [mem_symClose_iff_of_upper hU_up]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, hS h2⟩
    · exact Or.inr ⟨h1, hS h2⟩
  have ha_notR : (a, b) ∉ R := by
    rw [mem_symClose_iff_of_upper hS_up]
    rintro (⟨_, hmem⟩ | ⟨hlt, _⟩)
    · exact huS hmem
    · exact not_lt.mpr hab_le hlt
  let ν₀ := hybridCoord (truncGaussCoord s' ε E.T) (truncBlockGaussCoord s' ε E.T) R
  let ν₁ := hybridCoord (truncGaussCoord s' ε E.T) (truncBlockGaussCoord s' ε E.T)
    (symClose (insert (a, b) S))
  have hprob₀ : ∀ c, IsProbabilityMeasure (ν₀ c) :=
    isProbabilityMeasure_hybridCoord (isProbabilityMeasure_truncGaussCoord s' ε E.T)
      (isProbabilityMeasure_truncBlockGaussCoord s' ε E.T) R
  have hprob₁ : ∀ c, IsProbabilityMeasure (ν₁ c) :=
    isProbabilityMeasure_hybridCoord (isProbabilityMeasure_truncGaussCoord s' ε E.T)
      (isProbabilityMeasure_truncBlockGaussCoord s' ε E.T) _
  let μR_coord : Fin N × Fin N → Measure ℝ :=
    fun c ↦ if c ∈ R then truncBlockGaussCoord s' ε E.T c else Measure.dirac 0
  have hprobR : ∀ c, IsProbabilityMeasure (μR_coord c) := fun c ↦ by
    dsimp only [μR_coord]; split_ifs
    · exact isProbabilityMeasure_truncBlockGaussCoord s' ε E.T c
    · exact Measure.dirac.isProbabilityMeasure
  have hpiR : IsProbabilityMeasure (Measure.pi μR_coord) :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ μR_coord hprobR
  have hfinR : IsFiniteMeasure (Measure.pi μR_coord) :=
    ⟨by rw [hpiR.measure_univ]; exact ENNReal.one_lt_top⟩
  have hF_cont : Continuous F := by
    have hc := (continuous_and_integrable_edgeCutoff_smoothedCount (E.B + E.M₂)
      (E.hB_herm.add E.hM₂_herm) E₁ E₂ hη.ne').1
    simpa only [F, EdgeEnsembleHyp.mat_def] using hc
  have hF_meas : Measurable F := hF_cont.measurable
  have hF_bdd : ∀ g, |F g| ≤ 1 := fun g ↦ by
    have hIcc := edgeCutoff_mem_Icc (smoothedCount (E.mat g) E₁ E₂ η)
    exact abs_le.mpr ⟨by linarith [hIcc.1], hIcc.2⟩
  have hR_eq₀ : (fun c ↦ if c ∈ R then ν₀ c else Measure.dirac 0) = μR_coord := by
    funext c; dsimp only [ν₀, μR_coord]
    by_cases hc : c ∈ R
    · rw [ite_eq_left hc, ite_eq_left hc, hybridCoord_def, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
  have hR_eq₁ : (fun c ↦ if c ∈ R then ν₁ c else Measure.dirac 0) = μR_coord := by
    funext c; dsimp only [ν₁, μR_coord]
    by_cases hc : c ∈ R
    · have hc' : c ∈ symClose (insert (a, b) S) := by
        rw [symClose_insert]; exact Finset.mem_union_right _ hc
      rw [ite_eq_left hc, ite_eq_left hc, hybridCoord_def, ite_eq_left hc']
    · rw [ite_eq_right hc, ite_eq_right hc]
  have h2_eq₀ : (fun c ↦ if c ∈ R then Measure.dirac 0 else ν₀ c) =
      truncGaussCoord s' ε E.T := by
    funext c; dsimp only [ν₀]
    by_cases hc : c ∈ R
    · rw [ite_eq_left hc, truncGaussCoord_def, ite_eq_left (hR_sub hc)]
    · rw [ite_eq_right hc, hybridCoord_def, ite_eq_right hc]
  have h2_eq₁ : (fun c ↦ if c ∈ R then Measure.dirac 0 else ν₁ c) =
      hybridCoord (truncGaussCoord s' ε E.T) (truncBlockGaussCoord s' ε E.T) (pairSet (a, b)) := by
    funext c; dsimp only [ν₁]
    by_cases hc : c ∈ R
    · have hnotP : c ∉ pairSet (a, b) := by
        intro hp
        by_cases hdiag : a = b
        · subst hdiag; rw [pairSet_diag, Finset.mem_singleton] at hp; exact ha_notR (hp ▸ hc)
        · rw [pairSet_of_ne hdiag, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact ha_notR hc
          · rw [mem_symClose_iff_of_upper hS_up] at hc
            have hab : a < b := lt_of_le_of_ne hab_le hdiag
            rcases hc with ⟨hle, _⟩ | ⟨_, hmem⟩
            · exact not_le.mpr hab hle
            · exact huS hmem
      rw [ite_eq_left hc, hybridCoord_def, ite_eq_right hnotP, truncGaussCoord_def,
        ite_eq_left (hR_sub hc)]
    · rw [ite_eq_right hc, hybridCoord_def, symClose_insert, hybridCoord_def]
      by_cases hp : c ∈ pairSet (a, b)
      · rw [ite_eq_left (Finset.mem_union_left R hp), ite_eq_left hp]
      · have hnot : c ∉ pairSet (a, b) ∪ R := by simp [hp, hc]
        rw [ite_eq_right hnot, ite_eq_right hp]
  have hsplit₀ := integral_pi_split_eq ν₀ hprob₀ R hF_meas hF_bdd
  have hsplit₁ := integral_pi_split_eq ν₁ hprob₁ R hF_meas hF_bdd
  rw [hR_eq₀, h2_eq₀] at hsplit₀
  rw [hR_eq₁, h2_eq₁] at hsplit₁
  let μ₂_0 := truncGaussCoord s' ε E.T
  let μ₂_1 := hybridCoord (truncGaussCoord s' ε E.T) (truncBlockGaussCoord s' ε E.T)
    (pairSet (a, b))
  have hprob2_0 : ∀ c, IsProbabilityMeasure (μ₂_0 c) :=
    isProbabilityMeasure_truncGaussCoord s' ε E.T
  have hprob2_1 : ∀ c, IsProbabilityMeasure (μ₂_1 c) :=
    isProbabilityMeasure_hybridCoord (isProbabilityMeasure_truncGaussCoord s' ε E.T)
      (isProbabilityMeasure_truncBlockGaussCoord s' ε E.T) _
  have hpi2_0 : IsProbabilityMeasure (Measure.pi μ₂_0) :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ μ₂_0 hprob2_0
  have hpi2_1 : IsProbabilityMeasure (Measure.pi μ₂_1) :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ μ₂_1 hprob2_1
  have hfin2_0 : IsFiniteMeasure (Measure.pi μ₂_0) :=
    ⟨by rw [hpi2_0.measure_univ]; exact ENNReal.one_lt_top⟩
  have hfin2_1 : IsFiniteMeasure (Measure.pi μ₂_1) :=
    ⟨by rw [hpi2_1.measure_univ]; exact ENNReal.one_lt_top⟩
  have hint_I₀ : Integrable (fun g₁ ↦ ∫ g₂, F (g₁ + g₂) ∂(Measure.pi μ₂_0))
      (Measure.pi μR_coord) := by
    have hfinP := @Measure.prod.instIsFiniteMeasure _ _ _ _ (Measure.pi μR_coord)
      (Measure.pi μ₂_0) hfinR hfin2_0
    have hc : Integrable (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ F (p.1 + p.2))
        ((Measure.pi μR_coord).prod (Measure.pi μ₂_0)) :=
      @Integrable.of_bound _ _ _ _ _ hfinP _
        (hF_meas.comp continuous_add.measurable).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hF_bdd _)
    exact hc.integral_prod_left
  have hint_I₁ : Integrable (fun g₁ ↦ ∫ g₂, F (g₁ + g₂) ∂(Measure.pi μ₂_1))
      (Measure.pi μR_coord) := by
    have hfinP := @Measure.prod.instIsFiniteMeasure _ _ _ _ (Measure.pi μR_coord)
      (Measure.pi μ₂_1) hfinR hfin2_1
    have hc : Integrable (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ F (p.1 + p.2))
        ((Measure.pi μR_coord).prod (Measure.pi μ₂_1)) :=
      @Integrable.of_bound _ _ _ _ _ hfinP _
        (hF_meas.comp continuous_add.measurable).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hF_bdd _)
    exact hc.integral_prod_left
  have hβ1_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * (Real.sqrt 2 * 0) ≤ 1 := by
    intro Ev hEv
    have hEv_le : |Ev - 2| ≤ 1 / 200 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hEv
      rcases hEv with rfl | rfl <;> assumption
    have hnorm : ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖ ≤ 1 / 100 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (((Ev : ℂ) + (η : ℂ) * I) - 2)
      have hre : (((Ev : ℂ) + (η : ℂ) * I) - 2).re = Ev - 2 := by simp
      have him : (((Ev : ℂ) + (η : ℂ) * I) - 2).im = η := by simp
      rw [hre, him, abs_of_pos hη] at h1
      linarith
    have hsq : Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖ ≤ 1 / 10 := by
      calc Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖
          ≤ Real.sqrt (1 / 100 : ℝ) := Real.sqrt_le_sqrt hnorm
        _ = 1 / 10 := by
            rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hae_step : ∀ᵐ g₁ ∂(Measure.pi μR_coord),
      |(∫ g₂, F (g₁ + g₂) ∂(Measure.pi μ₂_0)) - (∫ g₂, F (g₁ + g₂) ∂(Measure.pi μ₂_1))| ≤
        2 * p_bad + 8192 * edgeCutoffDerivMax * (c' / (N : ℝ)) := by
    filter_upwards [ae_hermOfCoord_blockSubset_props E.hN E.hT hR_sub] with g₁ ⟨hBa_supp, hBa_entry⟩
    let E_g := edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge Finset.univ
    let E_s := edgeEnsembleHypBlockShift E_g (isHermitian_hermOfCoord g₁)
      (fun i j hij ↦ hBa_supp i j (by rwa [edgeEnsembleHypHybrid_T] at hij)) hBa_entry
    have hEs_ν : E_s.ν = μ₂_0 := by
      funext c
      simp only [E_s, E_g, edgeEnsembleHypBlockShift_ν, edgeEnsembleHypHybrid_ν, hybridCoord_def,
        Finset.mem_univ, ite_true, μ₂_0]
    have hEs_T : E_s.T = E.T := by
      simp only [E_s, E_g, edgeEnsembleHypBlockShift_T, edgeEnsembleHypHybrid_T]
    have hEs_B : E_s.B = E.B + hermOfCoord g₁ := by
      simp only [E_s, E_g, edgeEnsembleHypBlockShift_B, edgeEnsembleHypHybrid_B]
    have hEs_mat (g₂ : Fin N × Fin N → ℝ) : E_s.mat g₂ = E.mat (g₁ + g₂) := by
      simp only [E_s, E_g, EdgeEnsembleHyp.mat_def, edgeEnsembleHypBlockShift_B,
        edgeEnsembleHypBlockShift_M₂, edgeEnsembleHypHybrid_B, edgeEnsembleHypHybrid_M₂,
        hermOfCoord_add]
      abel
    have hBa_op : ‖hermOfCoord g₁‖ ≤ 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      have h := opNorm_le_three_mul_of_blockCoords_entry E.hT (isHermitian_hermOfCoord g₁)
        hBa_supp (by positivity) hBa_entry
      linarith
    have hEs_B_norm : ‖E_s.B‖ ≤ 1 / 16 := by
      rw [hEs_B]; exact (norm_add_le _ _).trans (by linarith)
    obtain ⟨Ω, hΩ_meas, hΩ_prob, hΩ_loc⟩ :=
      hLocal_shift (hermOfCoord g₁) (isHermitian_hermOfCoord g₁) hBa_supp hBa_entry
    have hdirac_bdd : ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), |x| ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [ae_dirac_eq]
      simpa using hτ_nn
    have hdirac_prob : 1 / 2 ≤ (Measure.dirac (0 : ℝ)).real {x : ℝ | |x| ≤ 0} := by
      have hmem : (0 : ℝ) ∈ {x : ℝ | |x| ≤ 0} := by simp
      rw [measureReal_def, Measure.dirac_apply' _
        (isClosed_le continuous_abs continuous_const).measurableSet,
        Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one]
      norm_num
    by_cases hdiag : a = b
    · subst hdiag
      have hμ_upd : μ₂_1 = Function.update E_s.ν (a, a) (truncBlockGaussCoord s' ε E.T (a, a)) := by
        funext c; rw [hEs_ν]; dsimp only [μ₂_1, μ₂_0]
        rw [hybridCoord_def, pairSet_diag]
        by_cases hc : c = (a, a)
        · subst hc; simp
        · simp [hc]
      have hν_aa : E_s.ν (a, a) = Measure.dirac 0 := by
        rw [hEs_ν]; dsimp only [μ₂_0]; rw [truncGaussCoord_def, ite_eq_left hu_blk]
      obtain ⟨hμ_zero, hμ_bdd, hμ_var⟩ :=
        truncBlockGaussCoord_block_props E.hN hc' E.hε hs'_nn hs'_le hNlarge E.T hu_blk
      have hswap := @abs_integral_singleDiagSwap_le N c₁ c₂ c₃ ε _ C_M _ _ E_s hEs_B_norm
        E₁ E₂ η β₀ 0 1 ((N : ℝ) ^ (-(1 : ℝ) / 3)) hE₁ hE₂ hη hη_le zero_le_one le_rfl hβ₀_le
        (by norm_num) hτ_diag_le
        (fun Ev hEv ↦ by simpa using hβ1_im Ev hEv)
        a (truncBlockGaussCoord s' ε E.T (a, a))
        (isProbabilityMeasure_truncBlockGaussCoord s' ε E.T (a, a))
        hμ_zero (by rw [hν_aa]; exact hdirac_bdd) hμ_bdd (by rw [hν_aa]; exact hdirac_prob)
        Ω hΩ_meas (fun g hg Ev hEv ↦
          hΩ_loc g hg Ev hEv a a ((twoStepAdj_def _ _ _).mpr (Or.inl rfl)))
      dsimp only at hswap
      have hν_var : ∫ x, x ^ 2 ∂(E_s.ν (a, a)) = 0 := by rw [hν_aa]; simp
      rw [hν_var, zero_add] at hswap
      simp only [F, ← hEs_mat, ← hEs_ν, hμ_upd]
      have h2_le : 2048 * edgeCutoffDerivMax * 1 *
            (∫ x, x ^ 2 ∂(truncBlockGaussCoord s' ε E.T (a, a))) ≤
          8192 * edgeCutoffDerivMax * (c' / (N : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hμ_var (by positivity : 0 ≤ 2048 * edgeCutoffDerivMax)
        have hcn : 0 ≤ edgeCutoffDerivMax * (c' / (N : ℝ)) := by positivity
        linarith [show 2048 * edgeCutoffDerivMax * (2 * c' / (N : ℝ)) =
          4096 * edgeCutoffDerivMax * (c' / (N : ℝ)) by ring]
      linarith [hswap, hΩ_prob, h2_le]
    · have hab : a < b := lt_of_le_of_ne hab_le hdiag
      have hba_blk : (b, a) ∈ blockCoords E.T := blockCoords_symm E.hT hu_blk
      have hμ_upd : μ₂_1 = Function.update
          (Function.update E_s.ν (a, b) (truncBlockGaussCoord s' ε E.T (a, b)))
          (b, a) (truncBlockGaussCoord s' ε E.T (b, a)) := by
        funext c; rw [hEs_ν]; dsimp only [μ₂_1, μ₂_0]
        rw [hybridCoord_def, pairSet_of_ne hdiag]
        by_cases h1 : c = (b, a)
        · subst h1; simp
        · by_cases h2 : c = (a, b)
          · subst h2; simp [h1]
          · simp [h1, h2]
      have hν_ab : E_s.ν (a, b) = Measure.dirac 0 := by
        rw [hEs_ν]; dsimp only [μ₂_0]; rw [truncGaussCoord_def, ite_eq_left hu_blk]
      have hν_ba : E_s.ν (b, a) = Measure.dirac 0 := by
        rw [hEs_ν]; dsimp only [μ₂_0]; rw [truncGaussCoord_def, ite_eq_left hba_blk]
      have hprod_prob : 1 / 2 ≤ ((E_s.ν (a, b)).prod (E_s.ν (b, a))).real
          {w : ℝ × ℝ | |w.1| ≤ 0 ∧ |w.2| ≤ 0} := by
        rw [hν_ab, hν_ba, measureReal_def]
        have hset : {w : ℝ × ℝ | |w.1| ≤ 0 ∧ |w.2| ≤ 0} =
            {x : ℝ | |x| ≤ 0} ×ˢ {y : ℝ | |y| ≤ 0} := rfl
        have hmem : (0 : ℝ) ∈ {x : ℝ | |x| ≤ 0} := by simp
        rw [hset, Measure.prod_prod,
          Measure.dirac_apply' _ (isClosed_le continuous_abs continuous_const).measurableSet,
          Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ENNReal.toReal_one]
        norm_num
      obtain ⟨hμ₁_zero, hμ₁_bdd, hμ₁_var⟩ :=
        truncBlockGaussCoord_block_props E.hN hc' E.hε hs'_nn hs'_le hNlarge E.T hu_blk
      obtain ⟨hμ₂_zero, hμ₂_bdd, hμ₂_var⟩ :=
        truncBlockGaussCoord_block_props E.hN hc' E.hε hs'_nn hs'_le hNlarge E.T hba_blk
      have hβ1_off : β₀ + 32 * (Real.sqrt 2 * 0) + (4 / 3) * ‖E_s.B‖ ≤ 1 := by linarith
      have hloc_ab : ∀ g ∈ Ω, ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
          ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
            ‖E_s.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
              blockResolvent E_s.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀ := by
        intro g hg Ev hEv i hi j hj
        refine hΩ_loc g hg Ev hEv i j ?_
        rw [hEs_T]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact (twoStepAdj_def _ _ _).mpr (Or.inl rfl)
        · exact twoStepAdj_of_mem_blockCoords hu_blk
        · exact twoStepAdj_of_mem_blockCoords hba_blk
        · exact (twoStepAdj_def _ _ _).mpr (Or.inl rfl)
      have hswap := @abs_integral_singleOffDiagSwap_order2_le N c₁ c₂ c₃ ε _ C_M _ _ E_s
        hEs_B_norm E₁ E₂ η β₀ 0 1 ((N : ℝ) ^ (-(1 : ℝ) / 3)) hE₁ hE₂ hη hη_le zero_le_one le_rfl
        hβ₀_nn hβ₀_le le_rfl (by norm_num) hτ_nn hτ_blk_le hβ1_im hβ1_off a b hab
        (truncBlockGaussCoord s' ε E.T (a, b)) (truncBlockGaussCoord s' ε E.T (b, a))
        (isProbabilityMeasure_truncBlockGaussCoord s' ε E.T (a, b))
        (isProbabilityMeasure_truncBlockGaussCoord s' ε E.T (b, a))
        hμ₁_zero hμ₂_zero (by rw [hν_ab]; exact hdirac_bdd) (by rw [hν_ba]; exact hdirac_bdd)
        hμ₁_bdd hμ₂_bdd hprod_prob Ω hΩ_meas hloc_ab
      dsimp only at hswap
      have hv1 : ∫ s, s ^ 2 ∂(E_s.ν (a, b)) = 0 := by rw [hν_ab]; simp
      have hv2 : ∫ t, t ^ 2 ∂(E_s.ν (b, a)) = 0 := by rw [hν_ba]; simp
      rw [hv1, hv2, zero_add, zero_add] at hswap
      simp only [F, ← hEs_mat, ← hEs_ν, hμ_upd]
      have hsum_var : (∫ s, s ^ 2 ∂(truncBlockGaussCoord s' ε E.T (a, b))) +
          (∫ t, t ^ 2 ∂(truncBlockGaussCoord s' ε E.T (b, a))) ≤ 4 * (c' / (N : ℝ)) := by
        linarith [show 2 * c' / (N : ℝ) + 2 * c' / (N : ℝ) = 4 * (c' / (N : ℝ)) by ring]
      have h2_le := mul_le_mul_of_nonneg_left hsum_var
        (by positivity : 0 ≤ 2048 * edgeCutoffDerivMax)
      linarith [hswap, hΩ_prob, h2_le]
  rw [hsplit₀, hsplit₁, ← integral_sub hint_I₀ hint_I₁]
  calc |∫ g₁, ((∫ g₂, F (g₁ + g₂) ∂(Measure.pi μ₂_0)) -
          (∫ g₂, F (g₁ + g₂) ∂(Measure.pi μ₂_1))) ∂(Measure.pi μR_coord)|
      ≤ ∫ g₁, |(∫ g₂, F (g₁ + g₂) ∂(Measure.pi μ₂_0)) -
          (∫ g₂, F (g₁ + g₂) ∂(Measure.pi μ₂_1))| ∂(Measure.pi μR_coord) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _g₁, (2 * p_bad + 8192 * edgeCutoffDerivMax * (c' / (N : ℝ))) ∂(Measure.pi μR_coord) :=
        integral_mono_ae (hint_I₀.sub hint_I₁).abs (@integrable_const _ _ _ _ _ hfinR _) hae_step
    _ = 2 * p_bad + 8192 * edgeCutoffDerivMax * (c' / (N : ℝ)) := by
        rw [integral_const, measureReal_def, hpiR.measure_univ]; simp

/-- Full block-coordinate reinsertion from `Measure.pi (truncGaussCoord s' ε E.T)` to
`Measure.pi (truncBlockGaussCoord s' ε E.T)`. -/
theorem abs_integral_blockReinsert_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 c' : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {s' : Fin N → Fin N → ℝ} (hc' : 0 < c')
    (hs'_nn : ∀ i j, 0 ≤ s' i j) (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ))
    (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (hB_shift : ‖E.B‖ + 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16)
    {E₁ E₂ η β₀ p_bad : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ 1 / 4) (hp_bad_nn : 0 ≤ p_bad)
    (hτ_blk_le : Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16)
    (hLocal_shift : ∀ (B_add : Matrix (Fin N) (Fin N) ℂ) (hBa_herm : B_add.IsHermitian)
      (hBa_supp : ∀ i j, (i, j) ∉ blockCoords E.T → B_add i j = 0)
      (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)),
      let E_s := edgeEnsembleHypBlockShift
        (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge Finset.univ)
        hBa_herm (fun i j hij ↦ hBa_supp i j (by rwa [edgeEnsembleHypHybrid_T] at hij)) hBa_entry
      ∃ Ω : Set (Fin N × Fin N → ℝ), MeasurableSet Ω ∧
        (Measure.pi E_s.ν).real Ωᶜ ≤ p_bad ∧
        ∀ g ∈ Ω, ∀ Ev ∈ ({E₁, E₂} : Finset ℝ), ∀ i j : Fin N, twoStepAdj E_s.T i j →
          ‖E_s.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
            blockResolvent E_s.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀) :
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    |∫ g, F g ∂(Measure.pi (truncGaussCoord s' ε E.T)) -
        ∫ g, F g ∂(Measure.pi (truncBlockGaussCoord s' ε E.T))| ≤
      14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) * p_bad +
      57344 * edgeCutoffDerivMax * c' * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) := by
  intro F
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hM := edgeCutoffDerivMax_pos.le
  have htel := abs_integral_symClose_swap_le (truncGaussCoord s' ε E.T)
    (truncBlockGaussCoord s' ε E.T) (upperBlock E.T) F
    (fun _ ↦ 2 * p_bad + 8192 * edgeCutoffDerivMax * (c' / (N : ℝ)))
    (fun S hS u hu huS ↦ blockReinsert_step_le E hc' hs'_nn hs'_le hs'_off hNlarge hB_shift
      hE₁ hE₂ hη hη_le hβ₀_nn hβ₀_le hτ_blk_le hLocal_shift hS hu huS)
  rw [hybridCoord_symClose_upperBlock_eq E.hT s', Finset.sum_const, nsmul_eq_mul] at htel
  have hcard := card_upperBlock_le E.hN E.hT
  have hmul := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ 2 * p_bad + 8192 * edgeCutoffDerivMax * (c' / (N : ℝ)) by positivity)
  have hrhs : (7 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) *
      (2 * p_bad + 8192 * edgeCutoffDerivMax * (c' / (N : ℝ))) =
      14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) * p_bad +
      57344 * edgeCutoffDerivMax * c' * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) := by
    have hpow : (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) / (N : ℝ) =
        (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]
      congr 1; ring
    calc (7 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) *
          (2 * p_bad + 8192 * edgeCutoffDerivMax * (c' / (N : ℝ)))
        = 14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) * p_bad +
          57344 * edgeCutoffDerivMax * c' * ((N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) / (N : ℝ)) := by
          ring
      _ = _ := by rw [hpow]
  linarith

/-! ### Section 3: Non-Block Swap and Full Edge Green-Function Comparison -/

/-- Full non-block Lindeberg swap from `Measure.pi E.ν` to `Measure.pi (truncGaussCoord s' ε E.T)`
assuming a uniform high-probability two-branch local law (failure probability `≤ p_bad`) for every
hybrid ensemble `edgeEnsembleHypHybrid E ... (symClose S)`. -/
theorem abs_integral_nonBlock_swap_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 c' : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {s' : Fin N → Fin N → ℝ} (hc' : 0 < c')
    (hs'_nn : ∀ i j, 0 ≤ s' i j) (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ))
    (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ β p_bad : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ_nn : 0 ≤ β) (hβ₂16 : β + 576 * (N : ℝ) ^ (-stage2OffExp ε) ≤ 1 / 16)
    (hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ 1 / 4)
    (hτ_off_le : Real.sqrt 2 * (2 * (N : ℝ) ^ (-stage2OffExp ε)) ≤ 1 / 16)
    (hτ_diag_le : 2 * (N : ℝ) ^ (-stage2DiagExp ε) ≤ 1 / 16)
    (hr₀_le : 32 * (Real.sqrt 2 * Real.sqrt (8 * max C_v (2 * c' + 1) / (N : ℝ))) ≤ 1 / 4)
    (hβ_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ +
        64 * (Real.sqrt 2 * Real.sqrt (8 * max C_v (2 * c' + 1) / (N : ℝ))) ≤ β)
    (hp_bad_nn : 0 ≤ p_bad)
    (hLocal : ∀ S : Finset (Fin N × Fin N),
      let E' := edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge S
      ∃ Ω : Set (Fin N × Fin N → ℝ), MeasurableSet Ω ∧
        (Measure.pi E'.ν).real Ωᶜ ≤ p_bad ∧
        ∀ g ∈ Ω,
          (∀ p ∉ blockCoords E'.T, |g p| ≤ 2 * stage2Cutoff N ε p) ∧
          ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
            (∀ i j : Fin N, twoStepAdj E'.T i j →
              ‖E'.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
                blockResolvent E'.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀) ∧
            (∀ i j : Fin N, ¬ twoStepAdj E'.T i j →
              ‖E'.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
                blockResolvent E'.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤
                  β₀ + 16 * ∑ c ∈ comp E'.T i, ∑ d ∈ comp E'.T j, ‖hermOfCoord g c d‖)) :
    let C_v' : ℝ := max C_v (2 * c' + 1)
    let C_4' : ℝ := max C_4 (6 * c' ^ 2 + 1)
    let K_M : ℝ := 2 * (C_4' + C_v') / ((N : ℝ) * Real.sqrt N)
    let L_bnd : ℝ := K_M * (12 * edgeCutoffDerivMax * ((N : ℝ) * (5 + C_M) ^ 2 / η))
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    |∫ g, F g ∂(Measure.pi E.ν) - ∫ g, F g ∂(Measure.pi (truncGaussCoord s' ε E.T))| ≤
      2 * (N : ℝ) ^ 2 * (1 + L_bnd) * p_bad +
      4096 * edgeCutoffDerivMax * C_v' * (β + 2 * (N : ℝ) ^ (-3 * min ε 1 / 8)) +
      4096 * edgeCutoffDerivMax * C_v' * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 4) *
        (196 + (N : ℝ) ^ ((2 : ℝ) / 3) * β) +
      80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
        (19000 * (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * min ε 1 / 32) +
          (N : ℝ) ^ ((1 : ℝ) / 2) * β ^ 2 +
          Real.sqrt C_M / (N : ℝ)) +
      4000000000 * edgeCutoffDerivMax * C_4' * (β + 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8)) +
      K_M * (12 * edgeCutoffDerivMax / η) *
        (16 * Real.sqrt (C_B * C_M) * (N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12) + 2 * C_M) := by
  intro C_v' C_4' K_M L_bnd F
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hCv'_pos : 0 < C_v' := lt_of_lt_of_le E.hC_v (le_max_left _ _)
  have hC4'_pos : 0 < C_4' := lt_of_lt_of_le E.hC_4 (le_max_left _ _)
  set r₀ : ℝ := Real.sqrt (8 * C_v' / (N : ℝ))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hr₀_sq : r₀ ^ 2 = 8 * C_v' / (N : ℝ) := Real.sq_sqrt (by positivity)
  set δ_β : ℝ := 576 * (N : ℝ) ^ (-stage2OffExp ε)
  have hδ_nn : 0 ≤ δ_β := by positivity
  have hδ_β : δ_β ≤ 1 / 16 := by linarith
  have hβ16 : β ≤ 1 / 16 := by linarith
  have hβ_le : β ≤ 1 := hβ16.trans (by norm_num)
  have h1_le_s2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hβ_im0 : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * (Real.sqrt 2 * r₀) ≤ β :=
    fun Ev hEv ↦ by
      have hnn : 0 ≤ Real.sqrt 2 * r₀ := by positivity
      linarith [hβ_im Ev hEv, hnn]
  have hβ_im1 : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + (β₀ + 32 * r₀) +
        32 * (Real.sqrt 2 * r₀) ≤ β := fun Ev hEv ↦ by
    have h32 : 32 * r₀ ≤ 32 * (Real.sqrt 2 * r₀) := by nlinarith [hr₀_pos, h1_le_s2]
    linarith [hβ_im Ev hEv]
  have hβ_im2 : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + (β₀ + δ_β) +
        32 * (Real.sqrt 2 * r₀) ≤ β + δ_β := fun Ev hEv ↦ by linarith [hβ_im0 Ev hEv]
  have hβ₀_1_le : β₀ + 32 * r₀ ≤ 1 / 4 := by
    have h1 := hβ_im1 E₁ (by simp)
    have hnn1 : 0 ≤ 2 * (η + Real.sqrt ‖((E₁ : ℂ) + (η : ℂ) * I) - 2‖) := by positivity
    have hnn2 : 0 ≤ 32 * (Real.sqrt 2 * r₀) := by positivity
    linarith
  have hβ₀_2_le : β₀ + δ_β ≤ 1 / 4 := by
    have h1 := hβ_im2 E₁ (by simp)
    have hnn1 : 0 ≤ 2 * (η + Real.sqrt ‖((E₁ : ℂ) + (η : ℂ) * I) - 2‖) := by positivity
    have hnn2 : 0 ≤ 32 * (Real.sqrt 2 * r₀) := by positivity
    linarith
  have hmu_zero (p : Fin N × Fin N) : ∫ x, x ∂(truncGaussCoord s' ε E.T p) = 0 := by
    simpa [hybridCoord_def] using
      (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge Finset.univ).hν_zero p
  have hmu_bdd (p : Fin N × Fin N) (hpB : p ∉ blockCoords E.T) :
      ∀ᵐ x ∂(truncGaussCoord s' ε E.T p), |x| ≤ 2 * stage2Cutoff N ε p := by
    simpa [hybridCoord_def] using
      (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge Finset.univ).hν_bdd p
        (by simpa using hpB)
  have hmu_var (p : Fin N × Fin N) : ∫ x, x ^ 2 ∂(truncGaussCoord s' ε E.T p) ≤ C_v' / (N : ℝ) := by
    simpa [hybridCoord_def] using
      (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge Finset.univ).hν_var p
  have hmu_fourth (p : Fin N × Fin N) :
      ∫ x, x ^ 4 ∂(truncGaussCoord s' ε E.T p) ≤ C_4' / (N : ℝ) ^ 2 := by
    simpa [hybridCoord_def] using
      (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge Finset.univ).hν_fourth p
  have hmu_match (p : Fin N × Fin N) (hpB : p ∉ blockCoords E.T) (hpne : p.1 ≠ p.2) :
      |∫ x, x ^ 2 ∂(truncGaussCoord s' ε E.T p) - E.s p.1 p.2 / 2| ≤
        C_v' * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) := by
    simpa [hybridCoord_def] using
      (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge Finset.univ).hν_match p
        (by simpa using hpB) hpne
  have hM := edgeCutoffDerivMax_pos.le
  have hL_bnd_nn : 0 ≤ L_bnd := by positivity
  let β_of : Fin N × Fin N → ℝ :=
    fun u ↦ if u.1 ∈ blockVerts E.T ∨ u.2 ∈ blockVerts E.T then β + δ_β else β
  let err : Fin N × Fin N → ℝ := fun u ↦
    if u.1 = u.2 then
      2 * (1 + L_bnd) * p_bad + 4096 * edgeCutoffDerivMax * β * (C_v' / (N : ℝ))
    else if u.1 ∈ blockVerts E.T ∧ u.2 ∈ blockVerts E.T then
      2 * (1 + L_bnd) * p_bad +
      4096 * edgeCutoffDerivMax * (C_v' * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) +
      80000000 * edgeCutoffDerivMax * ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N))
    else
      2 * (1 + L_bnd) * p_bad +
      K_M * (12 * edgeCutoffDerivMax *
        (Real.sqrt (∑ k : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) k.val u.1‖ ^ 2) *
         Real.sqrt (∑ l : {x : Fin N // x ≠ u.1 ∧ x ≠ u.2}, ‖(E.B + E.M₂) l.val u.2‖ ^ 2) / η)) +
      4096 * edgeCutoffDerivMax * β_of u * (C_v' * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) +
      (80000 * edgeCutoffDerivMax * (β_of u) ^ 2 + 24 * edgeCutoffDerivMax * ‖E.M₂ u.1 u.2‖) *
        ((2 * C_4' + C_v') / ((N : ℝ) * Real.sqrt N)) +
      4000000000 * edgeCutoffDerivMax * β_of u * (C_4' / (N : ℝ) ^ 2)
  have hstep : ∀ S : Finset (Fin N × Fin N), S ⊆ upperNonBlock E.T →
      ∀ u ∈ upperNonBlock E.T, u ∉ S →
      |∫ g, F g ∂(Measure.pi (hybridCoord E.ν (truncGaussCoord s' ε E.T) (symClose S))) -
        ∫ g, F g ∂(Measure.pi
          (hybridCoord E.ν (truncGaussCoord s' ε E.T) (symClose (insert u S))))| ≤ err u := by
    intro S _ u hu _
    rcases u with ⟨a, b⟩
    rw [upperNonBlock_def] at hu
    have hu_tri := (Finset.mem_filter.mp hu).1
    have hu_notB : (a, b) ∉ blockCoords E.T := (Finset.mem_filter.mp hu).2
    have hab_le : a ≤ b := upperTri_le hu_tri
    set E' := edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge (symClose S)
    obtain ⟨Ω, hΩ_meas, hΩ_prob, hΩ_loc⟩ := hLocal (symClose S)
    have hE'_B : E'.B = E.B := edgeEnsembleHypHybrid_B E hc' hs'_nn hs'_le hs'_off hNlarge _
    have hE'_M2 : E'.M₂ = E.M₂ := edgeEnsembleHypHybrid_M₂ E hc' hs'_nn hs'_le hs'_off hNlarge _
    have hE'_T : E'.T = E.T := edgeEnsembleHypHybrid_T E hc' hs'_nn hs'_le hs'_off hNlarge _
    have hE'_s : E'.s = E.s := edgeEnsembleHypHybrid_s E hc' hs'_nn hs'_le hs'_off hNlarge _
    have hE'_mat (g : Fin N × Fin N → ℝ) : E'.mat g = E.mat g :=
      edgeEnsembleHypHybrid_mat E hc' hs'_nn hs'_le hs'_off hNlarge _ g
    have hE'_ν : E'.ν = hybridCoord E.ν (truncGaussCoord s' ε E.T) (symClose S) :=
      edgeEnsembleHypHybrid_ν E hc' hs'_nn hs'_le hs'_off hNlarge _
    have hE'_B_norm : ‖E'.B‖ ≤ 1 / 16 := by rw [hE'_B]; exact hB_norm
    by_cases hdiag : a = b
    · subst hdiag
      rw [hybridCoord_symClose_insert_diag]; dsimp only [err]; rw [ite_eq_left rfl]
      have hcut_aa : stage2Cutoff N ε (a, a) = (N : ℝ) ^ (-stage2DiagExp ε) := by
        rw [stage2Cutoff_def, ite_eq_left rfl]
      have hres := @nonBlock_step_diag_le N c₁ c₂ c₃ ε C_B C_M C_v' C_4' E' hE'_B_norm
        E₁ E₂ η β₀ r₀ β p_bad L_bnd hE₁ hE₂ hη hη_le hβ_nn hβ_le hβ₀_le hr₀_pos hr₀_sq
        hr₀_le hτ_diag_le hβ_im0 hp_bad_nn hL_bnd_nn a (by rw [hE'_T]; exact hu_notB)
        (truncGaussCoord s' ε E.T (a, a)) (isProbabilityMeasure_truncGaussCoord s' ε E.T (a, a))
        (hmu_zero (a, a)) (by simpa [hcut_aa] using hmu_bdd (a, a) hu_notB)
        (hmu_var (a, a)) Ω hΩ_meas hΩ_prob
        (fun g hg Ev hEv ↦ ((hΩ_loc g hg).2 Ev hEv).1 a a ((twoStepAdj_def _ _ _).mpr (Or.inl rfl)))
      simpa only [F, hE'_mat, hE'_ν] using hres
    · have hab : a < b := lt_of_le_of_ne hab_le hdiag
      have hba_notB : (b, a) ∉ blockCoords E.T := fun h ↦ hu_notB (blockCoords_symm E.hT h)
      rw [hybridCoord_symClose_insert_off _ _ _ hab]
      have hcut_ab : stage2Cutoff N ε (a, b) = (N : ℝ) ^ (-stage2OffExp ε) := by
        rw [stage2Cutoff_def, ite_eq_right hab.ne]
      have hcut_ba : stage2Cutoff N ε (b, a) = (N : ℝ) ^ (-stage2OffExp ε) := by
        rw [stage2Cutoff_def, ite_eq_right hab.ne']
      have hμ₁_bdd : ∀ᵐ s ∂(truncGaussCoord s' ε E.T (a, b)),
          |s| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε) := by simpa [hcut_ab] using hmu_bdd (a, b) hu_notB
      have hμ₂_bdd : ∀ᵐ t ∂(truncGaussCoord s' ε E.T (b, a)),
          |t| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε) := by simpa [hcut_ba] using hmu_bdd (b, a) hba_notB
      have hloc_δ : ∀ g ∈ Ω, |g (a, b)| ≤ r₀ → |g (b, a)| ≤ r₀ →
          ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
          ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
            ‖E'.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
              blockResolvent E'.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀ + δ_β := by
        intro g hg _ _ Ev hEv i _ j _
        by_cases h2 : twoStepAdj E'.T i j
        · linarith [((hΩ_loc g hg).2 Ev hEv).1 i j h2]
        · linarith [((hΩ_loc g hg).2 Ev hEv).2 i j h2,
            offBlock_comp_sum_le E' (hΩ_loc g hg).1 h2]
      by_cases hcase3 : a ∈ blockVerts E.T ∧ b ∈ blockVerts E.T
      · dsimp only [err]; rw [ite_eq_right hdiag, ite_eq_left hcase3]
        have hres := @nonBlock_step_case3_le N c₁ c₂ c₃ ε C_B C_M C_v' C_4' E' hE'_B_norm
          E₁ E₂ η (β₀ + δ_β) r₀ (β + δ_β) p_bad L_bnd hE₁ hE₂ hη hη_le
          (hβ₂16.trans (by norm_num)) (by linarith) hβ₀_2_le hr₀_pos hr₀_sq
          hr₀_le hτ_off_le hβ_im2 hp_bad_nn hL_bnd_nn a b hab
          (by rw [hE'_T]; exact hu_notB) (by rw [hE'_T]; exact hba_notB)
          (truncGaussCoord s' ε E.T (a, b)) (truncGaussCoord s' ε E.T (b, a))
          (isProbabilityMeasure_truncGaussCoord s' ε E.T (a, b))
          (isProbabilityMeasure_truncGaussCoord s' ε E.T (b, a))
          (hmu_zero (a, b)) (hmu_zero (b, a)) hμ₁_bdd hμ₂_bdd
          (hmu_var (a, b)) (hmu_var (b, a)) (hmu_fourth (a, b)) (hmu_fourth (b, a))
          (by rw [hE'_s]; exact hmu_match (a, b) hu_notB hab.ne)
          (by rw [hE'_s]; exact hmu_match (b, a) hba_notB hab.ne')
          Ω hΩ_meas hΩ_prob hloc_δ
        simpa only [F, hE'_mat, hE'_ν] using hres
      · dsimp only [err]; rw [ite_eq_right hdiag, ite_eq_right hcase3]
        have hnot2 : ¬ twoStepAdj E'.T a b := by
          rw [hE'_T]; exact not_twoStepAdj_of_not_both_blockVerts E.hT hab.ne hcase3
        let β₀_u : ℝ := if a ∈ blockVerts E.T ∨ b ∈ blockVerts E.T then β₀ + δ_β else β₀ + 32 * r₀
        have hβu_nn : 0 ≤ β_of (a, b) := by dsimp only [β_of]; split_ifs <;> linarith
        have hβu_16 : β_of (a, b) ≤ 1 / 16 := by dsimp only [β_of]; split_ifs <;> linarith
        have hβ₀u_nn : 0 ≤ β₀_u := by dsimp only [β₀_u]; split_ifs <;> linarith
        have hβ₀u_le : β₀_u ≤ 1 / 4 := by dsimp only [β₀_u]; split_ifs <;> assumption
        have hβu_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
            2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀_u +
              32 * (Real.sqrt 2 * r₀) ≤ β_of (a, b) := fun Ev hEv ↦ by
          dsimp only [β₀_u, β_of]; split_ifs
          · exact hβ_im2 Ev hEv
          · exact hβ_im1 Ev hEv
        have hloc_u : ∀ g ∈ Ω, |g (a, b)| ≤ r₀ → |g (b, a)| ≤ r₀ →
            ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
            ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
              ‖E'.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
                blockResolvent E'.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀_u := by
          intro g hg hgab hgba Ev hEv i hi j hj
          dsimp only [β₀_u]; split_ifs with h2v
          · exact hloc_δ g hg hgab hgba Ev hEv i hi j hj
          · push Not at h2v
            by_cases h2 : twoStepAdj E'.T i j
            · linarith [((hΩ_loc g hg).2 Ev hEv).1 i j h2]
            · have hi_out : i ∉ blockVerts E'.T := by
                rw [hE'_T]; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with rfl | rfl <;> [exact h2v.1; exact h2v.2]
              have hj_out : j ∉ blockVerts E'.T := by
                rw [hE'_T]; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with rfl | rfl <;> [exact h2v.1; exact h2v.2]
              have hcomp_sum : ∑ c ∈ comp E'.T i, ∑ d ∈ comp E'.T j, ‖hermOfCoord g c d‖ =
                  ‖hermOfCoord g i j‖ := by
                rw [comp_eq_singleton_of_notMem_blockVerts hi_out,
                  comp_eq_singleton_of_notMem_blockVerts hj_out]; simp
              have hij_le : ‖hermOfCoord g i j‖ ≤ 2 * r₀ := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
                rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
                · exact absurd ((twoStepAdj_def _ _ _).mpr (Or.inl rfl)) h2
                · linarith [norm_hermOfCoord_apply_le g i j]
                · linarith [norm_hermOfCoord_apply_le g i j]
                · exact absurd ((twoStepAdj_def _ _ _).mpr (Or.inl rfl)) h2
              linarith [((hΩ_loc g hg).2 Ev hEv).2 i j h2, hcomp_sum, hij_le]
        have hres := @nonBlock_step_decoupled_le N c₁ c₂ c₃ ε C_B C_M C_v' C_4' E' hE'_B_norm
          E₁ E₂ η β₀_u r₀ (β_of (a, b)) p_bad hE₁ hE₂ hη hη_le hβu_nn hβu_16 hβ₀u_nn hβ₀u_le
          hr₀_pos hr₀_sq hr₀_le hτ_off_le hβu_im a b hab hnot2
          (by rw [hE'_T]; exact hu_notB) (by rw [hE'_T]; exact hba_notB)
          (truncGaussCoord s' ε E.T (a, b)) (truncGaussCoord s' ε E.T (b, a))
          (isProbabilityMeasure_truncGaussCoord s' ε E.T (a, b))
          (isProbabilityMeasure_truncGaussCoord s' ε E.T (b, a))
          (hmu_zero (a, b)) (hmu_zero (b, a)) hμ₁_bdd hμ₂_bdd
          (hmu_var (a, b)) (hmu_var (b, a)) (hmu_fourth (a, b)) (hmu_fourth (b, a))
          (by rw [hE'_s]; exact hmu_match (a, b) hu_notB hab.ne)
          (by rw [hE'_s]; exact hmu_match (b, a) hba_notB hab.ne')
          Ω hΩ_meas hΩ_prob hloc_u
        simpa only [F, K_M, L_bnd, hE'_mat, hE'_ν, hE'_B, hE'_M2] using hres
  have htel := abs_integral_symClose_swap_le E.ν (truncGaussCoord s' ε E.T)
    (upperNonBlock E.T) F err hstep
  rw [hybridCoord_symClose_upperNonBlock_eq E s'] at htel
  exact htel.trans (sum_nonBlock_err_le E hCv'_pos hC4'_pos hη hβ_nn hδ_β hp_bad_nn
    (by positivity) hL_bnd_nn)

/-- Exact pushforward identity equating the expectation of `gueEdgeCut (smoothedCount ...)` under
`Measure.pi (fullGaussCoord s')` and under `gaussianMatrixMeasure N` with `gaussianProfileMatrix`.
-/
theorem integral_fullGaussCoord_eq_gaussianMatrixMeasure {N : ℕ}
    {s' : Fin N → Fin N → ℝ} (hs'_symm : ∀ i j, s' i j = s' j i)
    (hs'_nn : ∀ i j, 0 ≤ s' i j) {D : Matrix (Fin N) (Fin N) ℂ} (hD : D.IsHermitian)
    {E₁ E₂ η : ℝ} (hη : η ≠ 0) :
    ∫ g, gueEdgeCut (smoothedCount (hermOfCoord g + D) E₁ E₂ η)
        ∂(Measure.pi (fullGaussCoord s')) =
      ∫ g, gueEdgeCut (smoothedCount (gaussianProfileMatrix s' g + D) E₁ E₂ η)
        ∂(gaussianMatrixMeasure N) := by
  let ψ : Matrix (Fin N) (Fin N) ℂ → ℝ :=
    fun M ↦ gueEdgeCut (smoothedCount (hermOfCoord (gueHCoord M) + D) E₁ E₂ η)
  have hcont_hc : Continuous (gueHCoord (N := N)) := by
    refine continuous_pi fun p ↦ ?_
    simp_rw [gueHCoord_def]
    split_ifs
    · exact Complex.continuous_re.comp ((continuous_apply p.2).comp (continuous_apply p.1))
    · exact Complex.continuous_im.comp ((continuous_apply p.1).comp (continuous_apply p.2))
  have hcont_ψ : Continuous ψ :=
    (continuous_and_integrable_edgeCutoff_smoothedCount D hD E₁ E₂ hη).1.comp hcont_hc
  have h1 := integral_map (μ := Measure.pi (fullGaussCoord s'))
    (measurable_hermOfCoord N).aemeasurable hcont_ψ.aestronglyMeasurable
  have h2 := integral_map (μ := gaussianMatrixMeasure N)
    (measurable_gaussianProfileMatrix s').aemeasurable hcont_ψ.aestronglyMeasurable
  rw [map_hermOfCoord_fullGaussCoord_eq hs'_symm hs'_nn] at h1
  have hEq : ∫ g, ψ (hermOfCoord g) ∂(Measure.pi (fullGaussCoord s')) =
      ∫ g, ψ (gaussianProfileMatrix s' g) ∂(gaussianMatrixMeasure N) := h1.symm.trans h2
  have hL (g : Fin N × Fin N → ℝ) :
      ψ (hermOfCoord g) = gueEdgeCut (smoothedCount (hermOfCoord g + D) E₁ E₂ η) := by
    simp only [ψ, hermCoord_hermOfCoord]
  have hR (g : Fin N × Fin N → ℝ) :
      ψ (gaussianProfileMatrix s' g) =
        gueEdgeCut (smoothedCount (gaussianProfileMatrix s' g + D) E₁ E₂ η) := by
    simp only [ψ, hermOfCoord_hermCoord (isHermitian_gaussianProfileMatrix s' g)]
  simpa only [hL, hR] using hEq

/-- Full 4-moment edge Green-function comparison: compares the expectation of
`gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)` under `Measure.pi E.ν` with the expectation of
`gueEdgeCut (smoothedCount (gaussianProfileMatrix s' g + (E.B + E.M₂)) E₁ E₂ η)` under
`gaussianMatrixMeasure N`. -/
theorem abs_integral_edgeComparison_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 c' : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {s' : Fin N → Fin N → ℝ} (hc' : 0 < c')
    (hs'_symm : ∀ i j, s' i j = s' j i) (hs'_nn : ∀ i j, 0 ≤ s' i j)
    (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ)) (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (hB_shift : ‖E.B‖ + 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16)
    {E₁ E₂ η β₀ β p_bad : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ_nn : 0 ≤ β) (hβ₂16 : β + 576 * (N : ℝ) ^ (-stage2OffExp ε) ≤ 1 / 16)
    (hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ 1 / 4)
    (hτ_off_le : Real.sqrt 2 * (2 * (N : ℝ) ^ (-stage2OffExp ε)) ≤ 1 / 16)
    (hτ_diag_le : 2 * (N : ℝ) ^ (-stage2DiagExp ε) ≤ 1 / 16)
    (hτ_blk_le : Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 16)
    (hr₀_le : 32 * (Real.sqrt 2 * Real.sqrt (8 * max C_v (2 * c' + 1) / (N : ℝ))) ≤ 1 / 4)
    (hβ_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ +
        64 * (Real.sqrt 2 * Real.sqrt (8 * max C_v (2 * c' + 1) / (N : ℝ))) ≤ β)
    (hp_bad_nn : 0 ≤ p_bad)
    (hLocal : ∀ S : Finset (Fin N × Fin N),
      let E' := edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge S
      ∃ Ω : Set (Fin N × Fin N → ℝ), MeasurableSet Ω ∧
        (Measure.pi E'.ν).real Ωᶜ ≤ p_bad ∧
        ∀ g ∈ Ω,
          (∀ p ∉ blockCoords E'.T, |g p| ≤ 2 * stage2Cutoff N ε p) ∧
          ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
            (∀ i j : Fin N, twoStepAdj E'.T i j →
              ‖E'.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
                blockResolvent E'.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀) ∧
            (∀ i j : Fin N, ¬ twoStepAdj E'.T i j →
              ‖E'.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
                blockResolvent E'.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤
                  β₀ + 16 * ∑ c ∈ comp E'.T i, ∑ d ∈ comp E'.T j, ‖hermOfCoord g c d‖))
    (hLocal_shift : ∀ (B_add : Matrix (Fin N) (Fin N) ℂ) (hBa_herm : B_add.IsHermitian)
      (hBa_supp : ∀ i j, (i, j) ∉ blockCoords E.T → B_add i j = 0)
      (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)),
      let E_s := edgeEnsembleHypBlockShift
        (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge Finset.univ)
        hBa_herm (fun i j hij ↦ hBa_supp i j (by rwa [edgeEnsembleHypHybrid_T] at hij)) hBa_entry
      ∃ Ω : Set (Fin N × Fin N → ℝ), MeasurableSet Ω ∧
        (Measure.pi E_s.ν).real Ωᶜ ≤ p_bad ∧
        ∀ g ∈ Ω, ∀ Ev ∈ ({E₁, E₂} : Finset ℝ), ∀ i j : Fin N, twoStepAdj E_s.T i j →
          ‖E_s.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
            blockResolvent E_s.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀) :
    let C_v' : ℝ := max C_v (2 * c' + 1)
    let C_4' : ℝ := max C_4 (6 * c' ^ 2 + 1)
    let K_M : ℝ := 2 * (C_4' + C_v') / ((N : ℝ) * Real.sqrt N)
    let L_bnd : ℝ := K_M * (12 * edgeCutoffDerivMax * ((N : ℝ) * (5 + C_M) ^ 2 / η))
    |∫ g, gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η) ∂(Measure.pi E.ν) -
        ∫ g, gueEdgeCut (smoothedCount (gaussianProfileMatrix s' g + (E.B + E.M₂)) E₁ E₂ η)
          ∂(gaussianMatrixMeasure N)| ≤
      (2 * (N : ℝ) ^ 2 * (1 + L_bnd) + 14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) * p_bad +
      4096 * edgeCutoffDerivMax * C_v' * (β + 2 * (N : ℝ) ^ (-3 * min ε 1 / 8)) +
      4096 * edgeCutoffDerivMax * C_v' * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 4) *
        (196 + (N : ℝ) ^ ((2 : ℝ) / 3) * β) +
      80000000 * edgeCutoffDerivMax * (2 * C_4' + C_v') *
        (19000 * (N : ℝ) ^ (-(1 : ℝ) / 6 - 5 * min ε 1 / 32) +
          (N : ℝ) ^ ((1 : ℝ) / 2) * β ^ 2 +
          Real.sqrt C_M / (N : ℝ)) +
      4000000000 * edgeCutoffDerivMax * C_4' * (β + 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8)) +
      K_M * (12 * edgeCutoffDerivMax / η) *
        (16 * Real.sqrt (C_B * C_M) * (N : ℝ) ^ ((1 : ℝ) / 2 - min ε 1 / 12) + 2 * C_M) +
      57344 * edgeCutoffDerivMax * c' * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) +
      6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) := by
  intro C_v' C_4' K_M L_bnd
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hB_norm : ‖E.B‖ ≤ 1 / 16 := by
    have hnn : 0 ≤ 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
    linarith
  let F : (Fin N × Fin N → ℝ) → ℝ :=
    fun g ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
  have hF_meas : Measurable F := by
    have hc := (continuous_and_integrable_edgeCutoff_smoothedCount (E.B + E.M₂)
      (E.hB_herm.add E.hM₂_herm) E₁ E₂ hη.ne').1
    exact (show Continuous F by simpa only [F, EdgeEnsembleHyp.mat_def] using hc).measurable
  have hF_bdd : ∀ g, |F g| ≤ 1 := fun g ↦ by
    have hIcc := edgeCutoff_mem_Icc (smoothedCount (E.mat g) E₁ E₂ η)
    exact abs_le.mpr ⟨by linarith [hIcc.1], hIcc.2⟩
  have h1 := abs_integral_nonBlock_swap_le E hc' hs'_nn hs'_le hs'_off hNlarge hB_norm
    hE₁ hE₂ hη hη_le hβ_nn hβ₂16 hβ₀_nn hβ₀_le hτ_off_le hτ_diag_le hr₀_le hβ_im hp_bad_nn hLocal
  have h2 := abs_integral_blockReinsert_le E hc' hs'_nn hs'_le hs'_off hNlarge hB_shift
    hE₁ hE₂ hη hη_le hβ₀_nn hβ₀_le hp_bad_nn hτ_blk_le hLocal_shift
  have h3 := abs_integral_fullGaussCoord_sub_truncBlockGaussCoord_le E.hN hc' E.hε hs'_nn hs'_le
    E.T hF_meas hF_bdd
  have h4 := integral_fullGaussCoord_eq_gaussianMatrixMeasure hs'_symm hs'_nn
    (E.hB_herm.add E.hM₂_herm) hη.ne' (E₁ := E₁) (E₂ := E₂)
  simp only [EdgeEnsembleHyp.mat_def] at h1 h2 h3 ⊢
  rw [← h4]
  have htri1 := abs_sub_le
    (∫ g, F g ∂(Measure.pi E.ν))
    (∫ g, F g ∂(Measure.pi (truncGaussCoord s' ε E.T)))
    (∫ g, F g ∂(Measure.pi (fullGaussCoord s')))
  have htri2 := abs_sub_le
    (∫ g, F g ∂(Measure.pi (truncGaussCoord s' ε E.T)))
    (∫ g, F g ∂(Measure.pi (truncBlockGaussCoord s' ε E.T)))
    (∫ g, F g ∂(Measure.pi (fullGaussCoord s')))
  have h3' : |∫ g, F g ∂(Measure.pi (truncBlockGaussCoord s' ε E.T)) -
      ∫ g, F g ∂(Measure.pi (fullGaussCoord s'))| ≤
      6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) := by
    rw [abs_sub_comm]; exact h3
  simp only [F, EdgeEnsembleHyp.mat_def] at h1 h2 h3 htri1 htri2 h3' ⊢
  dsimp only [C_v', C_4', K_M, L_bnd] at h1 h2 h3 h3' ⊢
  linarith

/-! ### Section 4: Trace Bound and Universal Gaussian Event Transfer -/

/-- Deterministic Poisson-tail trace bound from an entrywise local law: if every diagonal entry of
`(A - z • 1)⁻¹` lies within `β₀` of `blockResolvent B z` (`‖B‖ ≤ 1 / 4`, `0 < z.im`), then
`Im Tr (A - z • 1)⁻¹ ≤ |n| * (4 Im m_sc(z) + 4 Im z + β₀)`. -/
theorem im_trace_inv_le_of_entry_loc {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hB : B.IsHermitian) (hB_norm : ‖B‖ ≤ 1 / 4)
    {z : ℂ} (hz : 0 < z.im) {β₀ : ℝ}
    (hloc : ∀ i : n, ‖(A - z • 1)⁻¹ i i - blockResolvent B z i i‖ ≤ β₀) :
    ((A - z • 1)⁻¹.trace).im ≤
      (Fintype.card n : ℝ) *
        (4 * (resolventTransform (semicircleReal 0 1) z).im + 4 * z.im + β₀) := by
  simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
  calc ∑ i : n, ((A - z • 1)⁻¹ i i).im
      ≤ ∑ _i : n, (4 * (resolventTransform (semicircleReal 0 1) z).im + 4 * z.im + β₀) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hM := (im_blockResolvent_diag_pos_and_le hB hB_norm hz i).2
        have hdiff : ((A - z • 1)⁻¹ i i).im - (blockResolvent B z i i).im ≤ β₀ := by
          have h1 := Complex.abs_im_le_norm ((A - z • 1)⁻¹ i i - blockResolvent B z i i)
          rw [Complex.sub_im] at h1
          exact (le_abs_self _).trans (h1.trans (hloc i))
        linarith
    _ = (Fintype.card n : ℝ) *
          (4 * (resolventTransform (semicircleReal 0 1) z).im + 4 * z.im + β₀) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma continuous_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Measurability of `A ↦ Im Tr (A - z • 1)⁻¹` on `Matrix (Fin N) (Fin N) ℂ`. -/
theorem measurable_trace_inv_im {N : ℕ} (z : ℂ) :
    Measurable (fun A : Matrix (Fin N) (Fin N) ℂ ↦ ((A - z • 1)⁻¹.trace).im) := by
  have hcont_det : Continuous (Matrix.det : Matrix (Fin N) (Fin N) ℂ → ℂ) := by
    have heq : (Matrix.det : Matrix (Fin N) (Fin N) ℂ → ℂ) =
        fun M ↦ ∑ σ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin N, M (σ i) i := by
      funext M; exact Matrix.det_apply M
    rw [heq]
    refine continuous_sum_aux _ _ fun σ _ ↦ (continuous_const_smul _).comp ?_
    exact continuous_prod_aux _ _ fun i _ ↦ (continuous_apply i).comp (continuous_apply (σ i))
  have hcont_adj :
      Continuous (Matrix.adjugate : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have heq : (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.adjugate i j) =
        fun M ↦ (M.updateRow j (Pi.single i 1)).det := by
      funext M; exact Matrix.adjugate_apply M i j
    rw [heq]
    refine hcont_det.comp (continuous_pi fun a ↦ continuous_pi fun b ↦ ?_)
    have hrow : (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.updateRow j (Pi.single i 1) a b) =
        fun M ↦ if a = j then (Pi.single i (1 : ℂ) : Fin N → ℂ) b else M a b := by
      funext M; by_cases haj : a = j
      · subst haj; simp [Matrix.updateRow_self]
      · simp [haj]
    rw [hrow]
    split_ifs
    · exact continuous_const
    · exact (continuous_apply b).comp (continuous_apply a)
  have hcont_adj_tr : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.adjugate.trace) :=
    continuous_sum_aux _ _ fun i _ ↦
      (continuous_apply i).comp ((continuous_apply i).comp hcont_adj)
  have hmeas_tr_inv : Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (M⁻¹.trace).im) := by
    have heq : (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (M⁻¹.trace).im) =
        fun M ↦ ((M.det)⁻¹ * M.adjugate.trace).im := by
      funext M
      rw [Matrix.inv_def, Matrix.trace_smul, Ring.inverse_eq_inv', smul_eq_mul]
    rw [heq]
    exact Complex.continuous_im.measurable.comp
      ((measurable_inv.comp hcont_det.measurable).mul hcont_adj_tr.measurable)
  exact hmeas_tr_inv.comp (continuous_id.sub continuous_const).measurable

/-- Universal Gaussian event transfer: if every block-shifted truncated Gaussian ensemble
`edgeEnsembleHypBlockShift (edgeEnsembleHypHybrid E ... Finset.univ)` avoids a measurable matrix
event `Bad` with failure probability `≤ p_bad`, then the full perturbed generalized Gaussian
ensemble `gaussianProfileMatrix s' g + (E.B + E.M₂)` also avoids `Bad` up to the untruncation tail
`6 * gaussTailConst * c' ^ 12 * N^{-2}`. -/
theorem measureReal_fullGauss_bad_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 c' : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {s' : Fin N → Fin N → ℝ} (hc' : 0 < c')
    (hs'_symm : ∀ i j, s' i j = s' j i) (hs'_nn : ∀ i j, 0 ≤ s' i j)
    (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ)) (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    {Bad : Set (Matrix (Fin N) (Fin N) ℂ)} (hBad_meas : MeasurableSet Bad) {p_bad : ℝ}
    (hAvoid : ∀ (B_add : Matrix (Fin N) (Fin N) ℂ) (hBa_herm : B_add.IsHermitian)
      (hBa_supp : ∀ i j, (i, j) ∉ blockCoords E.T → B_add i j = 0)
      (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)),
      let E_s := edgeEnsembleHypBlockShift
        (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge Finset.univ)
        hBa_herm (fun i j hij ↦ hBa_supp i j (by rwa [edgeEnsembleHypHybrid_T] at hij)) hBa_entry
      (Measure.pi E_s.ν).real {g | E_s.mat g ∈ Bad} ≤ p_bad) :
    (gaussianMatrixMeasure N).real {g | gaussianProfileMatrix s' g + (E.B + E.M₂) ∈ Bad} ≤
      p_bad + 6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) := by
  let R := blockCoords E.T
  let Bad_M : Set (Matrix (Fin N) (Fin N) ℂ) := (fun M ↦ M + (E.B + E.M₂)) ⁻¹' Bad
  have hBad_M_meas : MeasurableSet Bad_M :=
    hBad_meas.preimage (continuous_id.add continuous_const).measurable
  have hBad_g_eq : {g : Fin N × Fin N → ℝ | E.mat g ∈ Bad} = hermOfCoord ⁻¹' Bad_M := by
    ext g; simp [Bad_M, EdgeEnsembleHyp.mat_def]
  have hBad_g_meas : MeasurableSet {g : Fin N × Fin N → ℝ | E.mat g ∈ Bad} := by
    rw [hBad_g_eq]; exact hBad_M_meas.preimage (measurable_hermOfCoord N)
  let f : (Fin N × Fin N → ℝ) → ℝ :=
    Set.indicator {g | E.mat g ∈ Bad} (1 : (Fin N × Fin N → ℝ) → ℝ)
  have hf_meas : Measurable f := measurable_const.indicator hBad_g_meas
  have hf_bdd : ∀ g, |f g| ≤ 1 := fun g ↦ by
    dsimp only [f]
    by_cases hg : g ∈ {g : Fin N × Fin N → ℝ | E.mat g ∈ Bad}
    · simp only [Set.indicator_of_mem hg, Pi.one_apply, abs_one, le_rfl]
    · simp only [Set.indicator_of_notMem hg, abs_zero, zero_le_one]
  have hpush : (gaussianMatrixMeasure N).real
      {g | gaussianProfileMatrix s' g + (E.B + E.M₂) ∈ Bad} =
      ∫ g, f g ∂(Measure.pi (fullGaussCoord s')) := by
    have h1 : (gaussianMatrixMeasure N).real
        {g | gaussianProfileMatrix s' g + (E.B + E.M₂) ∈ Bad} =
        ((gaussianMatrixMeasure N).map (gaussianProfileMatrix s')).real Bad_M := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (measurable_gaussianProfileMatrix s') hBad_M_meas]
      rfl
    have h2 : ((Measure.pi (fullGaussCoord s')).map hermOfCoord).real Bad_M =
        (Measure.pi (fullGaussCoord s')).real {g | E.mat g ∈ Bad} := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (measurable_hermOfCoord N) hBad_M_meas, ← hBad_g_eq]
    have hpi_full : IsProbabilityMeasure (Measure.pi (fullGaussCoord s')) :=
      @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ (isProbabilityMeasure_fullGaussCoord s')
    rw [h1, ← map_hermOfCoord_fullGaussCoord_eq hs'_symm hs'_nn, h2]
    dsimp only [f]
    rw [integral_indicator_one hBad_g_meas]
  have huntrunc := abs_integral_fullGaussCoord_sub_truncBlockGaussCoord_le E.hN hc' E.hε
    hs'_nn hs'_le E.T hf_meas hf_bdd
  have hsplit := integral_pi_split_eq (truncBlockGaussCoord s' ε E.T)
    (isProbabilityMeasure_truncBlockGaussCoord s' ε E.T) R hf_meas hf_bdd
  let μR_coord : Fin N × Fin N → Measure ℝ :=
    fun c ↦ if c ∈ R then truncBlockGaussCoord s' ε E.T c else Measure.dirac 0
  have hprobR : ∀ c, IsProbabilityMeasure (μR_coord c) := fun c ↦ by
    dsimp only [μR_coord]; split_ifs
    · exact isProbabilityMeasure_truncBlockGaussCoord s' ε E.T c
    · exact Measure.dirac.isProbabilityMeasure
  have hpiR : IsProbabilityMeasure (Measure.pi μR_coord) :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ μR_coord hprobR
  have hfinR : IsFiniteMeasure (Measure.pi μR_coord) :=
    ⟨by rw [hpiR.measure_univ]; exact ENNReal.one_lt_top⟩
  have h2_eq : (fun c ↦ if c ∈ R then Measure.dirac 0 else truncBlockGaussCoord s' ε E.T c) =
      truncGaussCoord s' ε E.T := by
    funext c; rw [truncGaussCoord_def, truncBlockGaussCoord_def, blockGaussCutoff_def]
    by_cases hc : c ∈ R
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]
  rw [h2_eq] at hsplit
  have hpi2 : IsProbabilityMeasure (Measure.pi (truncGaussCoord s' ε E.T)) :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ (isProbabilityMeasure_truncGaussCoord s' ε E.T)
  have hfin2 : IsFiniteMeasure (Measure.pi (truncGaussCoord s' ε E.T)) :=
    ⟨by rw [hpi2.measure_univ]; exact ENNReal.one_lt_top⟩
  have hint_inner : Integrable
      (fun g₁ ↦ ∫ g₂, f (g₁ + g₂) ∂(Measure.pi (truncGaussCoord s' ε E.T)))
      (Measure.pi μR_coord) := by
    have hfinP := @Measure.prod.instIsFiniteMeasure _ _ _ _ (Measure.pi μR_coord)
      (Measure.pi (truncGaussCoord s' ε E.T)) hfinR hfin2
    have hc : Integrable (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦ f (p.1 + p.2))
        ((Measure.pi μR_coord).prod (Measure.pi (truncGaussCoord s' ε E.T))) :=
      @Integrable.of_bound _ _ _ _ _ hfinP _
        (hf_meas.comp continuous_add.measurable).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hf_bdd _)
    exact hc.integral_prod_left
  have hae_le : ∀ᵐ g₁ ∂(Measure.pi μR_coord),
      (∫ g₂, f (g₁ + g₂) ∂(Measure.pi (truncGaussCoord s' ε E.T))) ≤ p_bad := by
    filter_upwards [ae_hermOfCoord_blockSubset_props E.hN E.hT (Finset.Subset.refl _)]
      with g₁ ⟨hBa_supp, hBa_entry⟩
    let E_g := edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge Finset.univ
    let E_s := edgeEnsembleHypBlockShift E_g (isHermitian_hermOfCoord g₁)
      (fun i j hij ↦ hBa_supp i j (by rwa [edgeEnsembleHypHybrid_T] at hij)) hBa_entry
    have hEs_ν : E_s.ν = truncGaussCoord s' ε E.T := by
      funext c
      simp only [E_s, E_g, edgeEnsembleHypBlockShift_ν, edgeEnsembleHypHybrid_ν, hybridCoord_def,
        Finset.mem_univ, ite_true]
    have hEs_mat (g₂ : Fin N × Fin N → ℝ) : E_s.mat g₂ = E.mat (g₁ + g₂) := by
      simp only [E_s, E_g, EdgeEnsembleHyp.mat_def, edgeEnsembleHypBlockShift_B,
        edgeEnsembleHypBlockShift_M₂, edgeEnsembleHypHybrid_B, edgeEnsembleHypHybrid_M₂,
        hermOfCoord_add]
      abel
    have hset_eq : {g₂ : Fin N × Fin N → ℝ | E_s.mat g₂ ∈ Bad} =
        (fun g₂ ↦ E.mat (g₁ + g₂)) ⁻¹' Bad := by
      ext g₂; exact iff_of_eq (congrArg (· ∈ Bad) (hEs_mat g₂))
    have hset_meas : MeasurableSet {g₂ : Fin N × Fin N → ℝ | E_s.mat g₂ ∈ Bad} := by
      have hm : Measurable fun g₂ : Fin N × Fin N → ℝ ↦ E.mat (g₁ + g₂) := by
        have hc : Continuous fun g₂ : Fin N × Fin N → ℝ ↦
            hermOfCoord (g₁ + g₂) + (E.B + E.M₂) :=
          ((continuous_hermOfCoord N).comp
            (continuous_const.add continuous_id)).add continuous_const
        simpa only [EdgeEnsembleHyp.mat_def] using hc.measurable
      rw [hset_eq]; exact hBad_meas.preimage hm
    have hfun_eq : (fun g₂ ↦ f (g₁ + g₂)) =
        Set.indicator {g₂ | E_s.mat g₂ ∈ Bad} (1 : (Fin N × Fin N → ℝ) → ℝ) := by
      funext g₂
      by_cases hg : E_s.mat g₂ ∈ Bad
      · have hg1 : g₁ + g₂ ∈ {g | E.mat g ∈ Bad} := by
          simpa only [Set.mem_ofPred_eq, ← hEs_mat] using hg
        have hg2 : g₂ ∈ {g₂ | E_s.mat g₂ ∈ Bad} := hg
        simp only [f, Set.indicator_of_mem hg1, Set.indicator_of_mem hg2, Pi.one_apply]
      · have hg1 : g₁ + g₂ ∉ {g | E.mat g ∈ Bad} := by
          simpa only [Set.mem_ofPred_eq, ← hEs_mat] using hg
        have hg2 : g₂ ∉ {g₂ | E_s.mat g₂ ∈ Bad} := hg
        simp only [f, Set.indicator_of_notMem hg1, Set.indicator_of_notMem hg2]
    rw [hfun_eq, ← hEs_ν, integral_indicator_one hset_meas]
    exact hAvoid (hermOfCoord g₁) (isHermitian_hermOfCoord g₁) hBa_supp hBa_entry
  have htrunc_le : ∫ g, f g ∂(Measure.pi (truncBlockGaussCoord s' ε E.T)) ≤ p_bad := by
    rw [hsplit]
    calc ∫ g₁, (∫ g₂, f (g₁ + g₂) ∂(Measure.pi (truncGaussCoord s' ε E.T))) ∂(Measure.pi μR_coord)
        ≤ ∫ _g₁, p_bad ∂(Measure.pi μR_coord) :=
          integral_mono_ae hint_inner (@integrable_const _ _ _ _ _ hfinR _) hae_le
      _ = p_bad := by rw [integral_const, measureReal_def, hpiR.measure_univ]; simp
  rw [hpush]
  linarith [(abs_le.mp huntrunc).2]

end

end

end ProbabilityTheory
