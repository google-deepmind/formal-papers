module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.WeightedJoin
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.WeightedMarkov

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Single-Block Asymptotic Information Bounds

Internal helper module proving the upper and lower single-block conditional information bounds
used in the backward inductive proof of the weighted Shannon–McMillan–Breiman theorem in
`PaperLib.Dynamics.Ergodic.KolmogorovSinai.WeightedEquipartition`.

## Main declarations

- `MeasureTheory.tendsto_natCeil_mul_div`
- `MeasureTheory.ae_eventually_condInfoFun_singleBlock_le`
- `MeasureTheory.ae_eventually_condInfoFun_singleBlock_ge`

## References

* Fangzhou Cai, *Local weighted topological pressure*, arXiv:2307.08021 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

section WeightedSMBProof

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Scaled ceiling convergence $\lceil c N \rceil_+ / N \to c$ as $N \to \infty$. -/
lemma tendsto_natCeil_mul_div {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun N : ℕ ↦ (⌈c * (N : ℝ)⌉₊ : ℝ) / (N : ℝ)) atTop (𝓝 c) := by
  have hlo : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 c) := tendsto_const_nhds
  have hhi : Tendsto (fun N : ℕ ↦ c + (1 : ℝ) / (N : ℝ)) atTop (𝓝 c) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    ((eventually_ge_atTop 1).mono fun N hN ↦
      (le_div_iff₀ (Nat.cast_pos.mpr hN)).mpr (Nat.le_ceil _))
    ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hN_pos, add_mul, one_div_mul_cancel hN_pos.ne']
  exact (Nat.ceil_lt_add_one (mul_nonneg hc hN_pos.le)).le

private lemma natCeil_mul_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ ⌈c * (N : ℝ)⌉₊) atTop atTop := by
  rw [Filter.tendsto_atTop]; intro b
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b : ℝ) / c)
  refine (eventually_ge_atTop N₀).mono fun N hN ↦ ?_
  have hlt : (b : ℝ) < (N : ℝ) * c := (div_lt_iff₀ hc).mp (hN₀.trans_le (Nat.cast_le.mpr hN))
  exact le_of_lt (Nat.lt_ceil.mpr (by linarith))

private lemma ae_tendsto_sum_ceil_div_condExp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {g : Ω → ℝ} (hg : Integrable g μ)
    {c : ℝ} (hc : 0 ≤ c) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦
      (∑ r ∈ Finset.range ⌈c * (N : ℝ)⌉₊, g (T^[r] ω)) / (N : ℝ)) atTop
      (𝓝 (c * μ[g | MeasurableSpace.invariants T] ω)) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · filter_upwards with ω; simp [zero_mul]
  · filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hg] with ω hω
    refine ((tendsto_natCeil_mul_div hc).mul
      (hω.comp (natCeil_mul_tendsto_atTop hc_pos))).congr'
      ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    dsimp only [Function.comp_apply, birkhoffAverage, birkhoffSum, smul_eq_mul]
    have hceil_ne : (⌈c * (N : ℝ)⌉₊ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hc_pos (Nat.cast_pos.mpr hN))).ne'
    field_simp

private lemma condInfoFun_top_generateFrom_ae_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R : Finpartition (Set.univ : Set Ω)} (hR : ∀ C ∈ R.parts, MeasurableSet C) :
    condInfoFun (MeasurableSpace.generateFrom (R.parts : Set (Set Ω))) μ ⊤ =ᵐ[μ] fun _ ↦ 0 := by
  have huniv : (Set.univ : Set Ω) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hce : μ[(Set.univ : Set Ω).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.generateFrom (R.parts : Set (Set Ω))] = fun _ ↦ (1 : ℝ) := by
    rw [show (Set.univ : Set Ω).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) by ext; simp,
      condExp_const (MeasurableSpace.generateFrom_le hR) (1 : ℝ)]
  filter_upwards with ω
  rw [condInfoFun_apply_of_mem _ μ
    (by rw [Finpartition.parts_top huniv]; exact Finset.mem_singleton_self _)
    (Set.mem_univ ω), hce, min_self, max_eq_right zero_le_one, Real.log_one, neg_zero]

/-- Single-block $M$-step Markov conditional upper bound for `condInfoFun`. -/
lemma ae_eventually_condInfoFun_singleBlock_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂)
    {Q : Finpartition (Set.univ : Set Ω)} (hQ : ∀ A ∈ Q.parts, MeasurableSet A)
    (R : ℕ → Finpartition (Set.univ : Set Ω)) (hR : ∀ N, ∀ C ∈ (R N).parts, MeasurableSet C) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      condInfoFun (MeasurableSpace.generateFrom ((R N).parts : Set (Set Ω))) μ
        ((Q.dynamicalRefinement T (⌈c₂ * (N : ℝ)⌉₊ - ⌈c₁ * (N : ℝ)⌉₊)).preimage
          (T^[⌈c₁ * (N : ℝ)⌉₊])) ω ≤
        (N : ℝ) * ((c₂ - c₁) * μ[condInfoFun (⨆ n : ℕ, futureSigma T Q n) μ Q |
          MeasurableSpace.invariants T] ω + ε) := by
  classical
  suffices hrat : ∀ q : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop,
      condInfoFun (MeasurableSpace.generateFrom ((R N).parts : Set (Set Ω))) μ
        ((Q.dynamicalRefinement T (⌈c₂ * (N : ℝ)⌉₊ - ⌈c₁ * (N : ℝ)⌉₊)).preimage
          (T^[⌈c₁ * (N : ℝ)⌉₊])) ω ≤
        (N : ℝ) * ((c₂ - c₁) *
          μ[condInfoFun (⨆ n : ℕ, futureSigma T Q n) μ Q | MeasurableSpace.invariants T] ω +
          1 / ((q : ℝ) + 1)) by
    filter_upwards [ae_all_iff.mpr hrat] with ω hω ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    exact (hω q).mono fun N hN ↦ hN.trans
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N))
  intro q
  rcases eq_or_lt_of_le (sub_nonneg.mpr hc) with hc_eq | hc_pos
  · have hc12 : c₁ = c₂ := by linarith
    subst hc12
    filter_upwards [ae_all_iff.mpr fun N ↦ condInfoFun_top_generateFrom_ae_eq (hR N)] with ω hω
    refine Eventually.of_forall fun N ↦ ?_
    rw [Nat.sub_self, Finpartition.dynamicalRefinement_zero, Finpartition.preimage_top, hω N,
      sub_self, zero_mul, zero_add]; positivity
  · let ε : ℝ := 1 / ((q : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let f (M : ℕ) : Ω → ℝ := condInfoFun (futureSigma T Q M) μ Q
    let fInf : Ω → ℝ := condInfoFun (⨆ n : ℕ, futureSigma T Q n) μ Q
    let fStarEnn (ω : Ω) : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal (f n ω)
    let fStar (ω : Ω) : ℝ := (fStarEnn ω).toReal
    have hfStar_int : Integrable fStar μ := integrable_sup_condInfoFun hT.measurable hQ
    have hfInf_int : Integrable fInf μ := integrable_condInfoFun_iSup hT.measurable hQ
    have hf_meas (M : ℕ) : Measurable (f M) :=
      measurable_condInfoFun μ hQ (futureSigma_le hQ hT.measurable M)
    have hfInf_meas : Measurable fInf :=
      measurable_condInfoFun μ hQ (iSup_le (futureSigma_le hQ hT.measurable))
    have hfStar_lt_top : ∀ᵐ ω ∂μ, fStarEnn ω < ⊤ := by
      let s (m : ℕ) : Set Ω := {ω : Ω | ∃ n : ℕ, (m : ℝ) < f n ω}
      have hs_sum : (∑' m : ℕ, μ (s m)) ≠ ⊤ := ne_of_lt
        ((tsum_le_tsum fun m ↦ chung_maximal_tail_le hT.measurable hQ (Nat.cast_nonneg m)).trans_lt
          (by rw [show (fun m : ℕ ↦ ENNReal.ofReal ((Q.parts.card : ℝ) * Real.exp (-(m : ℝ)))) =
                fun m : ℕ ↦ ENNReal.ofReal ((Q.parts.card : ℝ) * (Real.exp (-1)) ^ m) by
                ext m; congr 2; rw [← Real.exp_natCast_mul]; congr 1; ring,
                ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
                  ((summable_geometric_of_lt_one (Real.exp_pos _).le
                    (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _)]
              exact ENNReal.ofReal_lt_top))
      filter_upwards [ae_eventually_notMem hs_sum] with ω hω
      obtain ⟨m, hm⟩ := eventually_atTop.mp hω
      exact (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
        (not_lt.mp fun hlt ↦ hm m le_rfl ⟨n, hlt⟩)).trans_lt ENNReal.ofReal_lt_top
    have hf_le_star (M : ℕ) : ∀ᵐ ω ∂μ, f M ω ≤ fStar ω := by
      filter_upwards [hfStar_lt_top] with ω hω
      dsimp only [f, fStar]
      rw [← ENNReal.toReal_ofReal (condInfoFun_nonneg _ μ Q ω)]
      exact ENNReal.toReal_mono hω.ne (le_iSup (fun n ↦ ENNReal.ofReal (f n ω)) M)
    have hdiff_ce := ae_forall_pos_exists_condExp_lt T
      (h := fun M ω ↦ |f M ω - fInf ω|) (G := fun ω ↦ fStar ω + fInf ω)
      (fun M ↦ (continuous_abs.measurable.comp ((hf_meas M).sub hfInf_meas)).aestronglyMeasurable)
      (hfStar_int.add hfInf_int) (fun _ _ ↦ abs_nonneg _)
      (fun M ↦ by
        filter_upwards [hf_le_star M] with ω hω
        rw [Real.norm_eq_abs, abs_abs]
        have h1 := condInfoFun_nonneg (futureSigma T Q M) μ Q ω
        have h2 := condInfoFun_nonneg (⨆ n : ℕ, futureSigma T Q n) μ Q ω
        rw [abs_le]; constructor <;> linarith)
      (by
        filter_upwards [ae_tendsto_condInfoFun_futureSigma hT.measurable hQ] with ω hω
        exact (tendsto_iff_dist_tendsto_zero.mp hω).congr fun _ ↦ Real.dist_eq _ _)
    let t₁ (N : ℕ) : ℕ := ⌈c₁ * (N : ℝ)⌉₊
    let t₂ (N : ℕ) : ℕ := ⌈c₂ * (N : ℝ)⌉₊
    let L (N : ℕ) : ℕ := t₂ N - t₁ N
    have hmarkov_M (M : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop,
        condInfoFun (MeasurableSpace.generateFrom ((R N).parts : Set (Set Ω))) μ
          ((Q.dynamicalRefinement T (L N)).preimage (T^[t₁ N])) ω ≤
          (∑ r ∈ Finset.Ico (t₁ N) (t₂ N), f M (T^[r] ω)) +
          (∑ j ∈ Finset.range M, fStar (T^[t₂ N - 1 - j] ω)) + (ε / 4) * (N : ℝ) := by
      let Qstep (N r : ℕ) : Finpartition (Set.univ : Set Ω) := Q.preimage (T^[t₁ N + r])
      let 𝒢step (N r : ℕ) : MeasurableSpace Ω :=
        (futureSigma T Q (min M (L N - 1 - r))).comap (T^[t₁ N + r])
      have hjoin_eq (N : ℕ) : (Finset.range (L N)).inf (Qstep N) =
          (Q.dynamicalRefinement T (L N)).preimage (T^[t₁ N]) :=
        Finpartition.inf_range_preimage_add_eq_preimage_dynamicalRefinement T Q
          (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)))
      have h𝒢_sub (N : ℕ) : ∀ r < L N, 𝒢step N r ≤ MeasurableSpace.generateFrom
          ((((Finset.Ico (r + 1) (L N)).inf (Qstep N)) ⊓ R N).parts : Set (Set Ω)) := fun r hr ↦ by
        refine le_trans ?_ (generateFrom_parts_le_of_le inf_le_left)
        dsimp only [𝒢step]; rw [futureSigma_def, MeasurableSpace.comap_iSup]
        refine iSup_le fun k ↦ ?_; rw [MeasurableSpace.comap_iSup]; refine iSup_le fun hk ↦ ?_
        have hk_lt : k < min M (L N - 1 - r) := Finset.mem_range.mp hk
        rw [MeasurableSpace.comap_comp, ← Function.iterate_add,
          show k + 1 + (t₁ N + r) = t₁ N + (r + 1 + k) by omega,
          ← generateFrom_parts_preimage_eq_comap]
        exact generateFrom_parts_le_of_le (Finset.inf_le (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      have hexp (N : ℕ) := exp_condInfoFun_finsetInf_sub_sum_integral_le_one (μ := μ) (L N)
        (Qstep N) (fun r _ _ hA ↦ Finpartition.measurableSet_of_mem_preimage hQ
          (hT.measurable.iterate _) hA) (R N) (hR N) (𝒢step N) (h𝒢_sub N)
      filter_upwards [ae_eventually_le_of_integral_exp_le_one
          (fun N ↦ (hexp N).1) (fun N ↦ (hexp N).2) (by positivity : 0 < ε / 8),
        ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun r ↦ condInfoFun_comap_iterate_ae_eq hT hQ _
          (futureSigma_le hQ hT.measurable _) (t₁ N + r),
        ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦
          (hT.iterate k).quasiMeasurePreserving.ae (hf_le_star m)] with ω hbcω hstepω horbω
      refine hbcω.mono fun N hN ↦ ?_
      rw [hjoin_eq N] at hN
      have hsum_step : ∑ r ∈ Finset.range (L N), condInfoFun (𝒢step N r) μ (Qstep N r) ω ≤
          (∑ r ∈ Finset.Ico (t₁ N) (t₂ N), f M (T^[r] ω)) +
          ∑ j ∈ Finset.range M, fStar (T^[t₂ N - 1 - j] ω) := by
        rw [Finset.sum_congr rfl fun r _ ↦ hstepω N r]
        have ht12 : t₁ N ≤ t₂ N :=
          Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N))
        rw [show ∑ x ∈ Finset.Ico (t₁ N) (t₂ N), f M (T^[x] ω) =
          ∑ r ∈ Finset.range (L N), f M (T^[t₁ N + r] ω) by
          rw [show Finset.Ico (t₁ N) (t₂ N) = (Finset.range (L N)).image (t₁ N + ·) by
            ext x; simp only [L, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
            exact ⟨fun hx ↦ ⟨x - t₁ N, by omega, by omega⟩, by rintro ⟨r, hr, rfl⟩; omega⟩,
            Finset.sum_image fun _ _ _ _ h ↦ Nat.add_left_cancel h]]
        have hsplit1 := (Finset.sum_range_add_sum_Ico
          (fun r ↦ f (min M (L N - 1 - r)) (T^[t₁ N + r] ω)) (Nat.sub_le (L N) M)).symm
        have hhead_eq : ∑ r ∈ Finset.range (L N - M), f (min M (L N - 1 - r)) (T^[t₁ N + r] ω) ≤
            ∑ r ∈ Finset.range (L N), f M (T^[t₁ N + r] ω) := by
          rw [Finset.sum_congr rfl fun r hr ↦ by
            have := Finset.mem_range.mp hr; rw [min_eq_left (by omega)]]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le (L N) M))
            fun _ _ _ ↦ condInfoFun_nonneg _ μ Q _
        have htail_le : ∑ r ∈ Finset.Ico (L N - M) (L N),
            f (min M (L N - 1 - r)) (T^[t₁ N + r] ω) ≤
            ∑ j ∈ Finset.range M, fStar (T^[t₂ N - 1 - j] ω) := by
          refine (Finset.sum_le_sum fun r _ ↦ horbω (t₁ N + r) _).trans ?_
          have hinj : Set.InjOn (fun r ↦ L N - 1 - r) (Finset.Ico (L N - M) (L N)) :=
            fun r₁ h₁ r₂ h₂ heq ↦ by
              have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂
              dsimp only at heq; omega
          rw [show ∑ r ∈ Finset.Ico (L N - M) (L N), fStar (T^[t₁ N + r] ω) =
            ∑ j ∈ (Finset.Ico (L N - M) (L N)).image (fun r ↦ L N - 1 - r),
              fStar (T^[t₂ N - 1 - j] ω) by
            rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr' := Finset.mem_Ico.mp hr
            rw [show t₁ N + r = t₂ N - 1 - (L N - 1 - r) by dsimp only [L] at hr' ⊢; omega]]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
            have := Finset.mem_Ico.mp hr; exact Finset.mem_range.mpr (by omega))
            fun _ _ _ ↦ ENNReal.toReal_nonneg
        linarith
      linarith [show (ε / 8) * (N : ℝ) ≤ (ε / 4) * (N : ℝ) by nlinarith]
    have htail_shift : ∀ᵐ ω ∂μ, ∀ (M j : ℕ), ∀ᶠ N : ℕ in atTop,
        |fStar (T^[t₂ N - 1 - j] ω)| ≤ (ε / (8 * ((M : ℝ) + 1))) * (N : ℝ) :=
      ae_all_iff.mpr fun M ↦ ae_all_iff.mpr fun j ↦
        ae_eventually_abs_comp_iterate_le_mul hT hfStar_int (fun N ↦ t₂ N - 1 - j) (by positivity)
    have hbirk_fM : ∀ᵐ ω ∂μ, ∀ M : ℕ,
        Tendsto (fun N : ℕ ↦ (∑ r ∈ Finset.Ico (t₁ N) (t₂ N), f M (T^[r] ω)) / (N : ℝ)) atTop
          (𝓝 ((c₂ - c₁) * μ[f M | MeasurableSpace.invariants T] ω)) := by
      rw [ae_all_iff]; intro M
      have hfM_int : Integrable (f M) μ :=
        hfStar_int.mono' (hf_meas M).aestronglyMeasurable (by
          filter_upwards [hf_le_star M] with ω hω
          rwa [Real.norm_eq_abs, abs_of_nonneg (condInfoFun_nonneg _ μ Q ω)])
      filter_upwards [ae_tendsto_sum_ceil_div_condExp hT hfM_int hc₁,
        ae_tendsto_sum_ceil_div_condExp hT hfM_int (hc₁.trans hc)] with ω h1 h2
      have hsub := h2.sub h1; rw [← sub_mul] at hsub
      refine hsub.congr fun N ↦ ?_
      have ht12 : t₁ N ≤ t₂ N :=
        Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N))
      dsimp only [t₁, t₂] at ht12 ⊢
      rw [← sub_div, ← Finset.sum_range_add_sum_Ico _ ht12, add_sub_cancel_left]
    have hce_le : ∀ᵐ ω ∂μ, ∀ M : ℕ,
        μ[f M | MeasurableSpace.invariants T] ω ≤
          μ[fInf | MeasurableSpace.invariants T] ω +
          μ[fun x ↦ |f M x - fInf x| | MeasurableSpace.invariants T] ω := by
      rw [ae_all_iff]; intro M
      have hfM_int : Integrable (f M) μ :=
        hfStar_int.mono' (hf_meas M).aestronglyMeasurable (by
          filter_upwards [hf_le_star M] with ω hω
          rwa [Real.norm_eq_abs, abs_of_nonneg (condInfoFun_nonneg _ μ Q ω)])
      have hdiff_int : Integrable (fun x ↦ |f M x - fInf x|) μ := (hfM_int.sub hfInf_int).abs
      filter_upwards [condExp_mono (m := MeasurableSpace.invariants T) hfM_int
          (hfInf_int.add hdiff_int) (Eventually.of_forall fun x ↦
            show f M x ≤ fInf x + |f M x - fInf x| by linarith [le_abs_self (f M x - fInf x)]),
        condExp_add hfInf_int hdiff_int (MeasurableSpace.invariants T)] with ω h1 h2
      exact h1.trans_eq h2
    filter_upwards [hdiff_ce, ae_all_iff.mpr hmarkov_M, htail_shift, hbirk_fM, hce_le]
      with ω hdiffω hmarkω hshiftω hbirkω hceleω
    obtain ⟨M, hM⟩ := hdiffω (ε / (4 * (c₂ - c₁))) (div_pos (by positivity) (by linarith))
    have hce_bound : (c₂ - c₁) * μ[f M | MeasurableSpace.invariants T] ω <
        (c₂ - c₁) * μ[fInf | MeasurableSpace.invariants T] ω + ε / 4 := by
      have h1 := mul_le_mul_of_nonneg_left (hceleω M) hc_pos.le
      have h2 := mul_lt_mul_of_pos_left hM hc_pos
      have h3 : (c₂ - c₁) * (ε / (4 * (c₂ - c₁))) = ε / 4 := by field_simp
      linarith
    have hev_birk := (hbirkω M).eventually (Iio_mem_nhds
      (show (c₂ - c₁) * μ[f M | MeasurableSpace.invariants T] ω <
        (c₂ - c₁) * μ[fInf | MeasurableSpace.invariants T] ω + ε / 2 by linarith))
    have hev_tail : ∀ᶠ N : ℕ in atTop,
        ∑ j ∈ Finset.range M, fStar (T^[t₂ N - 1 - j] ω) ≤ (ε / 8) * (N : ℝ) := by
      have hall : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.range M,
          |fStar (T^[t₂ N - 1 - j] ω)| ≤ (ε / (8 * ((M : ℝ) + 1))) * (N : ℝ) :=
        eventually_all_finset (Finset.range M) |>.mpr fun j _ ↦ hshiftω M j
      refine hall.mono fun N hN ↦ ?_
      calc ∑ j ∈ Finset.range M, fStar (T^[t₂ N - 1 - j] ω)
          ≤ ∑ _j ∈ Finset.range M, (ε / (8 * ((M : ℝ) + 1))) * (N : ℝ) :=
            Finset.sum_le_sum fun j hj ↦ (le_abs_self _).trans (hN j hj)
        _ = (M : ℝ) * ((ε / (8 * ((M : ℝ) + 1))) * (N : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (ε / 8) * (N : ℝ) := by
            rw [show (M : ℝ) * ((ε / (8 * ((M : ℝ) + 1))) * (N : ℝ)) =
              ((M : ℝ) / ((M : ℝ) + 1)) * ((ε / 8) * (N : ℝ)) by field_simp]
            exact mul_le_of_le_one_left (by positivity)
              ((div_le_one (by positivity)).mpr (by linarith))
    filter_upwards [hmarkω M, hev_birk, hev_tail, eventually_ge_atTop 1]
      with N hmarkN hbirkN htailN hN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hbirkN' := (div_lt_iff₀ hN_pos).mp hbirkN
    dsimp only [ε] at hmarkN hbirkN' htailN ⊢
    nlinarith

/-- Single-block infinite-future Markov conditional lower bound for `condInfoFun`. -/
lemma ae_eventually_condInfoFun_singleBlock_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂)
    {Q : Finpartition (Set.univ : Set Ω)} (hQ : ∀ A ∈ Q.parts, MeasurableSet A)
    (R : ℕ → Finpartition (Set.univ : Set Ω)) (hR : ∀ N, ∀ C ∈ (R N).parts, MeasurableSet C)
    (hR_future : ∀ N : ℕ, ⌈c₁ * (N : ℝ)⌉₊ < ⌈c₂ * (N : ℝ)⌉₊ →
      MeasurableSpace.generateFrom ((R N).parts : Set (Set Ω)) ≤
        (⨆ n : ℕ, futureSigma T Q n).comap (T^[⌈c₂ * (N : ℝ)⌉₊ - 1])) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * ((c₂ - c₁) * μ[condInfoFun (⨆ n : ℕ, futureSigma T Q n) μ Q |
        MeasurableSpace.invariants T] ω - ε) ≤
        condInfoFun (MeasurableSpace.generateFrom ((R N).parts : Set (Set Ω))) μ
          ((Q.dynamicalRefinement T (⌈c₂ * (N : ℝ)⌉₊ - ⌈c₁ * (N : ℝ)⌉₊)).preimage
            (T^[⌈c₁ * (N : ℝ)⌉₊])) ω := by
  classical
  suffices hrat : ∀ q : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * ((c₂ - c₁) * μ[condInfoFun (⨆ n : ℕ, futureSigma T Q n) μ Q |
        MeasurableSpace.invariants T] ω - 1 / ((q : ℝ) + 1)) ≤
        condInfoFun (MeasurableSpace.generateFrom ((R N).parts : Set (Set Ω))) μ
          ((Q.dynamicalRefinement T (⌈c₂ * (N : ℝ)⌉₊ - ⌈c₁ * (N : ℝ)⌉₊)).preimage
            (T^[⌈c₁ * (N : ℝ)⌉₊])) ω by
    filter_upwards [ae_all_iff.mpr hrat] with ω hω ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    exact (hω q).mono fun N hN ↦ (mul_le_mul_of_nonneg_left (by linarith)
      (Nat.cast_nonneg N)).trans hN
  intro q
  rcases eq_or_lt_of_le (sub_nonneg.mpr hc) with hc_eq | hc_pos
  · have hc12 : c₁ = c₂ := by linarith
    subst hc12
    filter_upwards [ae_all_iff.mpr fun N ↦ condInfoFun_top_generateFrom_ae_eq (hR N)] with ω hω
    refine Eventually.of_forall fun N ↦ ?_
    rw [Nat.sub_self, Finpartition.dynamicalRefinement_zero, Finpartition.preimage_top, hω N,
      sub_self, zero_mul, zero_sub, mul_neg]
    exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg N) (by positivity))
  · let ε : ℝ := 1 / ((q : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let fInf : Ω → ℝ := condInfoFun (⨆ n : ℕ, futureSigma T Q n) μ Q
    have hfInf_int : Integrable fInf μ := integrable_condInfoFun_iSup hT.measurable hQ
    let t₁ (N : ℕ) : ℕ := ⌈c₁ * (N : ℝ)⌉₊
    let t₂ (N : ℕ) : ℕ := ⌈c₂ * (N : ℝ)⌉₊
    let L (N : ℕ) : ℕ := t₂ N - t₁ N
    let Qstep (N r : ℕ) : Finpartition (Set.univ : Set Ω) := Q.preimage (T^[t₁ N + r])
    let ℱstep (N r : ℕ) : MeasurableSpace Ω :=
      (⨆ n : ℕ, futureSigma T Q n).comap (T^[t₁ N + r])
    have hjoin_eq (N : ℕ) : (Finset.range (L N)).inf (Qstep N) =
        (Q.dynamicalRefinement T (L N)).preimage (T^[t₁ N]) :=
      Finpartition.inf_range_preimage_add_eq_preimage_dynamicalRefinement T Q
        (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)))
    have hℱ_anti_step (N r s : ℕ) (hrs : r ≤ s) : ℱstep N s ≤ ℱstep N r := by
      dsimp only [ℱstep]
      rw [show t₁ N + s = (s - r) + (t₁ N + r) by omega,
        Function.iterate_add, ← MeasurableSpace.comap_comp]
      refine MeasurableSpace.comap_mono ?_
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun n ↦ le_iSup_of_le (s - r + n) ?_
      rw [← comap_futureSigma_add_eq T Q (s - r) n]; exact le_sup_right
    have hℱ_le_step (N r : ℕ) : ℱstep N r ≤ ‹MeasurableSpace Ω› :=
      (MeasurableSpace.comap_mono (iSup_le (futureSigma_le hQ hT.measurable))).trans
        (hT.measurable.iterate _).comap_le
    have hℱ_sup (N : ℕ) (hL : 0 < L N) : ∀ r < L N, MeasurableSpace.generateFrom
        ((((Finset.Ico (r + 1) (L N)).inf (Qstep N)) ⊓ R N).parts : Set (Set Ω)) ≤ ℱstep N r := by
      intro r hr; rw [generateFrom_parts_inf_eq_sup]; refine sup_le ?_ ?_
      · have hinf_gen (S : Finset ℕ) : MeasurableSpace.generateFrom
            ((S.inf (Qstep N)).parts : Set (Set Ω)) ≤
            ⨆ s ∈ S, MeasurableSpace.generateFrom ((Qstep N s).parts : Set (Set Ω)) := by
          induction S using Finset.induction with
          | empty => rw [Finset.inf_empty, generateFrom_parts_top_eq_bot]; exact bot_le
          | @insert s S _ ihS =>
            rw [Finset.inf_insert, generateFrom_parts_inf_eq_sup, Finset.iSup_insert]
            exact sup_le le_sup_left (ihS.trans le_sup_right)
        refine (hinf_gen (Finset.Ico (r + 1) (L N))).trans (iSup₂_le fun s hs ↦ ?_)
        have hs' := Finset.mem_Ico.mp hs
        dsimp only [Qstep, ℱstep]
        rw [generateFrom_parts_preimage_eq_comap,
          show t₁ N + s = (s - r) + (t₁ N + r) by omega,
          Function.iterate_add, ← MeasurableSpace.comap_comp]
        refine MeasurableSpace.comap_mono (le_trans ?_ (le_iSup (futureSigma T Q) (s - r)))
        rw [futureSigma_def]
        exact (le_iSup₂ (f := fun j (_ : j ∈ Finset.range (s - r)) ↦
          (MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))).comap (T^[j + 1]))
          (s - r - 1) (Finset.mem_range.mpr (by omega))).trans_eq' (by congr 2; omega)
      · have hlt : t₁ N < t₂ N := by dsimp only [L] at hL; omega
        refine (hR_future N hlt).trans ((Eq.le ?_).trans (hℱ_anti_step N r (L N - 1) (by omega)))
        dsimp only [ℱstep, L]
        rw [show t₁ N + (t₂ N - t₁ N - 1) = t₂ N - 1 by omega]
    have hexp (N : ℕ) :
        Integrable (fun ω ↦ Real.exp (∑ r ∈ Finset.range (L N),
          condInfoFun (ℱstep N r) μ (Qstep N r) ω -
          condInfoFun (MeasurableSpace.generateFrom ((R N).parts : Set (Set Ω))) μ
            ((Finset.range (L N)).inf (Qstep N)) ω)) μ ∧
        ∫ ω, Real.exp (∑ r ∈ Finset.range (L N), condInfoFun (ℱstep N r) μ (Qstep N r) ω -
          condInfoFun (MeasurableSpace.generateFrom ((R N).parts : Set (Set Ω))) μ
            ((Finset.range (L N)).inf (Qstep N)) ω) ∂μ ≤ 1 := by
      by_cases hL : 0 < L N
      · exact exp_sum_sub_condInfoFun_finsetInf_integral_le_one (μ := μ) (L N) (Qstep N)
          (fun r _ _ hA ↦ Finpartition.measurableSet_of_mem_preimage hQ
            (hT.measurable.iterate _) hA) (R N) (hR N) (ℱstep N) (hℱ_sup N hL)
          (fun r s hrs _ ↦ hℱ_anti_step N r s hrs) (fun r _ ↦ hℱ_le_step N r)
      · rw [Nat.eq_zero_of_not_pos hL]
        exact exp_sum_sub_condInfoFun_finsetInf_integral_le_one (μ := μ) 0 (Qstep N) (by simp)
          (R N) (hR N) (ℱstep N) (by simp) (by simp) (by simp)
    filter_upwards [ae_eventually_le_of_integral_exp_le_one
        (fun N ↦ (hexp N).1) (fun N ↦ (hexp N).2) (by positivity : 0 < ε / 2),
      ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun r ↦ condInfoFun_comap_iterate_ae_eq hT hQ _
        (iSup_le (futureSigma_le hQ hT.measurable)) (t₁ N + r),
      (ae_tendsto_sum_ceil_div_condExp hT hfInf_int hc₁).and
        (ae_tendsto_sum_ceil_div_condExp hT hfInf_int (hc₁.trans hc))] with ω hbcω hstepω ⟨h1, h2⟩
    have hbirk : Tendsto (fun N : ℕ ↦
        (∑ r ∈ Finset.Ico (t₁ N) (t₂ N), fInf (T^[r] ω)) / (N : ℝ)) atTop
        (𝓝 ((c₂ - c₁) * μ[fInf | MeasurableSpace.invariants T] ω)) := by
      have hsub := h2.sub h1; rw [← sub_mul] at hsub
      refine hsub.congr fun N ↦ ?_
      have ht12 : t₁ N ≤ t₂ N :=
        Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N))
      dsimp only [t₁, t₂] at ht12 ⊢
      rw [← sub_div, ← Finset.sum_range_add_sum_Ico _ ht12, add_sub_cancel_left]
    have hev_birk := hbirk.eventually (Ioi_mem_nhds
      (show (c₂ - c₁) * μ[fInf | MeasurableSpace.invariants T] ω - ε / 2 <
        (c₂ - c₁) * μ[fInf | MeasurableSpace.invariants T] ω by linarith))
    filter_upwards [hbcω, hev_birk, eventually_ge_atTop 1] with N hN hbirkN hN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    rw [hjoin_eq N] at hN
    have hsum_eq : ∑ r ∈ Finset.range (L N), condInfoFun (ℱstep N r) μ (Qstep N r) ω =
        ∑ r ∈ Finset.Ico (t₁ N) (t₂ N), fInf (T^[r] ω) := by
      rw [Finset.sum_congr rfl fun r _ ↦ hstepω N r]
      have ht12 : t₁ N ≤ t₂ N :=
        Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N))
      rw [show Finset.Ico (t₁ N) (t₂ N) = (Finset.range (L N)).image (t₁ N + ·) by
        ext x; simp only [L, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun hx ↦ ⟨x - t₁ N, by omega, by omega⟩, by rintro ⟨r, hr, rfl⟩; omega⟩,
        Finset.sum_image fun _ _ _ _ h ↦ Nat.add_left_cancel h]
    have hbirkN' := (lt_div_iff₀ hN_pos).mp hbirkN
    dsimp only [ε] at hN hbirkN' ⊢
    linarith

end WeightedSMBProof

end MeasureTheory
