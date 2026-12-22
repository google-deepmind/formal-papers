module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliNaturalExtension

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Non-Invertible Shapira Formula, Scale–Cover Sandwich, and Disintegration for Romagnoli Entropy

Building on `PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliNaturalExtension`, this module
establishes the main dynamical theorems for Romagnoli's upper open-cover measure entropy
$h_\mu^+(f, \mathcal{U})$ without any invertibility hypothesis on $f$:

- **Non-invertible Shapira open-cover entropy formula**: on a standard Borel probability space, for
  every ergodic transformation $f : X \to X$, every finite measurable cover $\mathcal{U}$ of
  `Set.univ`, and every $0 < \delta < 1$,
  $$\lim_{n \to \infty} \frac{1}{n} \log \mathcal{N}_\mu^\delta(\mathcal{U}_f^{(n)})
    = h_\mu^+(f, \mathcal{U})$$
  (`MeasureTheory.katokOpenCoverLowerEntropy_eq_romagnoliOpenCoverEntropy`,
  `MeasureTheory.katokOpenCoverUpperEntropy_eq_romagnoliOpenCoverEntropy`).
  The upper bound avoids Local Abramov and Rokhlin $k$-towers via the Shannon–McMillan–Breiman
  pigeonhole argument on $f^k$ at threshold $\delta' = 1 - \frac{1}{2k}$, combined with the
  $\delta$-independence of the lifted invertible Shapira formula on the natural extension.
- **Non-invertible scale–cover sandwich inequality**:
  `MeasureTheory.katokUpperScaleEntropy_le_romagnoliOpenCoverEntropy_le_katokLowerScaleEntropy`.
- **Ergodic disintegration and finite-convex-combination approximation**:
  `MeasureTheory.integrable_romagnoliOpenCoverEntropy_ergodicComponent`,
  `MeasureTheory.MeasurePreserving.romagnoliOpenCoverEntropy_eq_integral_ergodicComponent`, and
  `MeasureTheory.MeasurePreserving.exists_finset_convex_comb_ergodic_romagnoliOpenCoverEntropy_le`.
- **`[Nontrivial]` separation witnesses**: zero vs. strictly positive Romagnoli open-cover entropy
  (`MeasureTheory.exists_nontrivial_romagnoliOpenCoverEntropy_zero_and_pos`).

## Main declarations

- `MeasureTheory.katokOpenCoverLowerEntropy_eq_romagnoliOpenCoverEntropy`
- `MeasureTheory.katokOpenCoverUpperEntropy_eq_romagnoliOpenCoverEntropy`
- `MeasureTheory.katokUpperScaleEntropy_le_romagnoliOpenCoverEntropy_le_katokLowerScaleEntropy`
- `MeasureTheory.integrable_romagnoliOpenCoverEntropy_ergodicComponent`
- `MeasureTheory.MeasurePreserving.romagnoliOpenCoverEntropy_eq_integral_ergodicComponent`
- `MeasureTheory.MeasurePreserving.exists_finset_convex_comb_ergodic_romagnoliOpenCoverEntropy_le`
- `MeasureTheory.exists_nontrivial_romagnoliOpenCoverEntropy_zero_and_pos`
-/

@[expose] public section

open Dynamics ExpGrowth Filter Finset Function ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

/-! ### Section 1: Non-Invertible Shapira Formula and Scale–Cover Sandwich -/

section NonInvertibleShapira

variable {X : Type*} [MeasurableSpace X]

private lemma katokOpenCoverLowerEntropy_le_div_partitionEntropy_iterate
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {𝒰 : Set (Set X)} {k : ℕ} (hk : 1 ≤ k) {ξ : Finpartition (Set.univ : Set X)}
    (hξ : ∀ C ∈ ξ.parts, MeasurableSet C)
    (href : IsCoverRefinement (ξ.parts : Set (Set X)) (dynSetCover f 𝒰 k)) :
    katokOpenCoverLowerEntropy μ f 𝒰 (1 - 1 / (2 * (k : ℝ≥0∞))) ≤
      ENNReal.ofReal (partitionEntropy μ ξ / (k : ℝ)) := by
  classical
  let g := f^[k]
  have hmp : MeasurePreserving f μ μ := hErg.toMeasurePreserving
  have hg : MeasurePreserving g μ μ := hmp.iterate k
  let Ik : X → ℝ := μ[condInfoFun (⨆ j : ℕ, futureSigma g ξ j) μ ξ | MeasurableSpace.invariants g]
  have hIk_meas_inv : Measurable[MeasurableSpace.invariants g] Ik :=
    stronglyMeasurable_condExp.measurable
  have hIk_meas : Measurable Ik := hIk_meas_inv.mono (MeasurableSpace.invariants_le g) le_rfl
  have hIk_inv (x : X) : Ik (g x) = Ik x := Set.mem_singleton_iff.mp <|
    ((hIk_meas_inv (measurableSet_singleton (Ik x))).2.symm ▸ Set.mem_singleton (Ik x) :
      x ∈ g ⁻¹' (Ik ⁻¹' {Ik x}))
  have hIk_int : Integrable Ik μ := integrable_condExp
  have hIk_integral : ∫ x, Ik x ∂μ = dynamicalPartitionEntropy g μ ξ := by
    rw [integral_condExp (MeasurableSpace.invariants_le g),
      hg.integral_condInfoFun_iSup_eq_dynamicalPartitionEntropy hξ]
  let J : X → ℝ := fun x ↦ (1 / (k : ℝ)) * ∑ s ∈ Finset.range k, Ik (f^[s] x)
  have hJ_int : Integrable J μ :=
    (integrable_finsetSum (Finset.range k) fun s _ ↦
      (hmp.iterate s).integrable_comp_of_integrable hIk_int).const_mul _
  have hJ_inv (x : X) : J (f x) = J x := by
    dsimp only [J]; congr 1
    have hshift : ∑ s ∈ Finset.range k, Ik (f^[s] (f x)) =
        ∑ s ∈ Finset.range k, Ik (f^[s + 1] x) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [← Function.iterate_succ_apply]
    have h1 := (Finset.sum_range_succ' (fun s ↦ Ik (f^[s] x)) k).symm
    have h2 := Finset.sum_range_succ (fun s ↦ Ik (f^[s] x)) k
    have h0k : Ik (f^[k] x) = Ik (f^[0] x) := hIk_inv x
    linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hJ_integral : ∫ x, J x ∂μ = dynamicalPartitionEntropy g μ ξ := by
    dsimp only [J]
    rw [integral_const_mul,
      integral_finsetSum (Finset.range k) (f := fun s x ↦ Ik (f^[s] x)) fun s _ ↦
        (hmp.iterate s).integrable_comp_of_integrable hIk_int]
    have hterm (s : ℕ) : ∫ x, Ik (f^[s] x) ∂μ = ∫ x, Ik x ∂μ := by
      rw [← (hmp.iterate s).map_eq, integral_map ((hmp.iterate s).measurable.aemeasurable)
        hIk_meas.aestronglyMeasurable, (hmp.iterate s).map_eq]
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hIk_integral]
    field_simp
  have hJ_const : ∀ᵐ x ∂μ, J x = dynamicalPartitionEntropy g μ ξ := by
    filter_upwards [hErg.ae_tendsto_birkhoffAverage_integral hJ_int] with x hx
    have hba (n : ℕ) (hn : 1 ≤ n) : birkhoffAverage ℝ f J n x = J x := by
      have hiter (m : ℕ) : J (f^[m] x) = J x := by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', hJ_inv, ih]
      simp only [birkhoffAverage, birkhoffSum, hiter, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, smul_eq_mul]; field_simp
    rw [tendsto_nhds_unique
      (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hba n hn).symm)) hx,
      hJ_integral]
  let hval : ℝ := dynamicalPartitionEntropy g μ ξ
  let G : Set X := {x : X | Ik x ≤ hval}
  have hG_meas : MeasurableSet G := measurableSet_le hIk_meas measurable_const
  have hG_ge : (1 : ℝ≥0∞) / (k : ℝ≥0∞) ≤ μ G := by
    have hG_union : μ (⋃ s ∈ Finset.range k, f^[s] ⁻¹' G) = 1 := by
      rw [← measure_univ (μ := μ)]; refine measure_congr ?_
      filter_upwards [hJ_const] with x hx
      refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
      by_contra hno
      simp only [Set.mem_iUnion, Set.mem_preimage, G, Set.mem_ofPred_eq, not_exists, not_le] at hno
      have hlt : (k : ℝ) * hval < ∑ s ∈ Finset.range k, Ik (f^[s] x) :=
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] :
          (k : ℝ) * hval = ∑ _s ∈ Finset.range k, hval).trans_lt
          (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hno)
      have hJ_gt : hval < J x := by
        dsimp only [J]; rw [one_div_mul_eq_div, lt_div_iff₀ hk_pos]; linarith
      linarith
    have hsum : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) * μ G :=
      hG_union.symm.le.trans <| (measure_biUnion_finset_le _ _).trans_eq <| by
        rw [Finset.sum_congr rfl fun s _ ↦
              (hmp.iterate s).measure_preimage hG_meas.nullMeasurableSet,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      (Or.inl (ENNReal.natCast_ne_top k))]
    simpa [mul_comm] using hsum
  let δ' : ℝ≥0∞ := 1 - 1 / (2 * (k : ℝ≥0∞))
  have hrem_lt_G : 1 - δ' < μ G := by
    have hhalf_le1 : 1 / (2 * (k : ℝ≥0∞)) ≤ 1 := ENNReal.div_le_of_le_mul (by
      rw [one_mul]; have h1k : (1 : ℝ≥0∞) ≤ k := by exact_mod_cast hk
      calc (1 : ℝ≥0∞) ≤ 2 * 1 := by norm_num
        _ ≤ 2 * k := by gcongr)
    rw [show 1 - δ' = 1 / (2 * (k : ℝ≥0∞)) from ENNReal.sub_sub_cancel ENNReal.one_ne_top hhalf_le1]
    have hlt_k : 1 / (2 * (k : ℝ≥0∞)) < 1 / (k : ℝ≥0∞) := by
      rw [one_div, one_div, ENNReal.inv_lt_inv]
      have hk_pos_e : (0 : ℝ≥0∞) < k := Nat.cast_pos.mpr hk
      have h1lt2 : (1 : ℝ≥0∞) < 2 := by norm_num
      simpa [mul_comm] using ENNReal.mul_lt_mul_right hk_pos_e.ne' (ENNReal.natCast_ne_top k) h1lt2
    exact lt_of_lt_of_le hlt_k hG_ge
  suffices hforall : ∀ η > 0,
      katokOpenCoverLowerEntropy μ f 𝒰 δ' ≤ ENNReal.ofReal ((hval + η) / (k : ℝ)) by
    have hle_hval : katokOpenCoverLowerEntropy μ f 𝒰 δ' ≤ ENNReal.ofReal (hval / (k : ℝ)) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases eq_or_ne ε ⊤ with rfl | hε_top
      · simp
      · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
        have h1 := hforall (ε.toReal * (k : ℝ)) (mul_pos hε_pos hk_pos)
        rwa [add_div, mul_div_cancel_right₀ _ hk_pos.ne',
          ENNReal.ofReal_add (div_nonneg (dynamicalPartitionEntropy_nonneg g ξ) hk_pos.le)
            hε_pos.le, ENNReal.ofReal_toReal hε_top] at h1
    exact hle_hval.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (hg.dynamicalPartitionEntropy_le_partitionEntropy hξ) hk_pos.le))
  intro η hη
  let Z : Set X := ⋃ (q : ℕ), ⋃ A ∈ (ξ.dynamicalRefinement g q).parts.filter (fun A ↦ μ A = 0), A
  have hZ0 : μ Z = 0 := measure_iUnion_null fun q ↦
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun _ hA ↦ (Finset.mem_filter.mp hA).2
  let E : ℕ → Set X := fun N ↦
    {x : X | x ∈ G ∧ x ∉ Z ∧
      ∀ q ≥ N, (1 / (q : ℝ)) * infoFun μ (ξ.dynamicalRefinement g q) x ≤ hval + η}
  have hE_union : μ (⋃ N : ℕ, E N) = μ G := by
    refine measure_congr ?_
    have hnotZ : ∀ᵐ x ∂μ, x ∉ Z := mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hZ0)
    filter_upwards [hg.ae_tendsto_infoFun_dynamicalRefinement_div hξ, hnotZ] with x hx hxZ
    refine ⟨fun h ↦ let ⟨_, hxE⟩ := Set.mem_iUnion.mp h; hxE.1, fun hxG ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually (gt_mem_nhds
      (lt_of_le_of_lt hxG (lt_add_of_pos_right hval hη))))
    exact Set.mem_iUnion.mpr ⟨N, hxG, hxZ, fun q hq ↦ (hN q hq).le⟩
  have htend : Tendsto (fun N ↦ μ (E N)) atTop (𝓝 (μ G)) :=
    hE_union ▸ tendsto_measure_iUnion_atTop fun _ _ hmn _ ⟨hxG, hxZ, hx⟩ ↦
      ⟨hxG, hxZ, fun q hq ↦ hx q (hmn.trans hq)⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (lt_mem_nhds hrem_lt_G))
  have hfreq : ∃ᶠ n : ℕ in atTop,
      (katokOpenCoverMincard μ f n 𝒰 δ' : ℝ≥0∞) ≤
        EReal.exp ((((hval + η) / (k : ℝ) : ℝ) : EReal) * n) := by
    rw [Filter.frequently_atTop]; intro M₀
    let q : ℕ := max (max N₀ 1) M₀
    have hqN : N₀ ≤ q := (le_max_left _ _).trans (le_max_left _ _)
    have hq1 : 1 ≤ q := (le_max_right _ _).trans (le_max_left _ _)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    refine ⟨q * k, le_trans (le_max_right _ _) (Nat.le_mul_of_pos_right q hk), ?_⟩
    let 𝒢 := (ξ.dynamicalRefinement g q).parts.filter fun A ↦
      Real.exp (-(q : ℝ) * (hval + η)) ≤ μ.real A
    have hEsub : E N₀ ⊆ ⋃ A ∈ 𝒢, A := by
      intro x ⟨_, hxZ, hx⟩
      have hsup : (⋃ A ∈ (ξ.dynamicalRefinement g q).parts, A) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using (ξ.dynamicalRefinement g q).sup_parts
      obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      refine Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, ?_⟩, hxA⟩
      have hμA_ne : μ A ≠ 0 := fun h0 ↦
        hxZ (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, h0⟩, hxA⟩⟩)
      have hpos : 0 < μ.real A := ENNReal.toReal_pos hμA_ne (measure_ne_top μ A)
      have hinfo := hx q hqN; rw [infoFun_apply_of_mem μ hA hxA] at hinfo
      have hlog : -Real.log (μ.real A) ≤ (q : ℝ) * (hval + η) := by
        have := mul_le_mul_of_nonneg_left hinfo hq_pos.le
        rwa [← mul_assoc, mul_one_div_cancel hq_pos.ne', one_mul] at this
      exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hpos)
    have hcard_𝒢 : (𝒢.card : ℝ) ≤ Real.exp ((q : ℝ) * (hval + η)) := by
      have hsum_le : ∑ A ∈ 𝒢, μ.real A ≤ 1 := by
        have hdisj : (𝒢 : Set (Set X)).PairwiseDisjoint id := fun A hA B hB hne ↦
          (ξ.dynamicalRefinement g q).disjoint
            (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hne
        have hmeas : ∀ A ∈ 𝒢, MeasurableSet A := fun A hA ↦
          ξ.measurableSet_of_mem_dynamicalRefinement hξ hg.measurable q
            (Finset.mem_filter.mp hA).1
        have hbi := measureReal_biUnion_finset (μ := μ) (s := 𝒢) (f := id) hdisj hmeas
          (fun A _ ↦ measure_ne_top μ A)
        simpa only [id_eq] using hbi.symm.le.trans
          ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      have hmul : (𝒢.card : ℝ) * Real.exp (-(q : ℝ) * (hval + η)) ≤ 1 :=
        (by rw [Finset.sum_const, nsmul_eq_mul] :
          (𝒢.card : ℝ) * Real.exp (-(q : ℝ) * (hval + η)) =
            ∑ _A ∈ 𝒢, Real.exp (-(q : ℝ) * (hval + η))).trans_le <|
          (Finset.sum_le_sum fun A hA ↦ (Finset.mem_filter.mp hA).2).trans hsum_le
      calc (𝒢.card : ℝ) = ((𝒢.card : ℝ) * Real.exp (-(q : ℝ) * (hval + η))) *
              Real.exp ((q : ℝ) * (hval + η)) := by rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp ((q : ℝ) * (hval + η)) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = Real.exp ((q : ℝ) * (hval + η)) := one_mul _
    choose W hW_mem hW_sub using fun A : 𝒢 ↦
      dynamicalRefinement_iterate_refines_dynSetCover_mul href q A.val
        (Finset.mem_filter.mp A.property).1
    let ℋ : Finset (Set X) := 𝒢.attach.image W
    have hℋ_sub : (ℋ : Set (Set X)) ⊆ dynSetCover f 𝒰 (q * k) := fun U hU ↦ by
      obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
      exact hW_mem A
    have hℋ_cov : 1 - δ' ≤ μ (⋃ U ∈ ℋ, U) :=
      (lt_of_lt_of_le (hN₀ N₀ le_rfl) (measure_mono hEsub)).le.trans <| measure_mono fun x hx ↦ by
        obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp hx
        exact Set.mem_iUnion₂.mpr ⟨W ⟨A, hA⟩,
          Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩, hW_sub ⟨A, hA⟩ hxA⟩
    have hcard_ℋ : (ℋ.card : ℝ) ≤ Real.exp (((hval + η) / (k : ℝ)) * ((q * k : ℕ) : ℝ)) :=
      ((Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))).trans hcard_𝒢).trans_eq
        (by congr 1; push_cast; field_simp)
    calc (katokOpenCoverMincard μ f (q * k) 𝒰 δ' : ℝ≥0∞)
        ≤ (ℋ.card : ℝ≥0∞) := ENat.toENNReal_mono (katokOpenCoverMincard_le_card hℋ_sub hℋ_cov)
      _ = ENNReal.ofReal (ℋ.card : ℝ) := (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal (Real.exp (((hval + η) / (k : ℝ)) * ((q * k : ℕ) : ℝ))) :=
          ENNReal.ofReal_le_ofReal hcard_ℋ
      _ = EReal.exp ((((hval + η) / (k : ℝ) : ℝ) : EReal) * (q * k : ℕ)) := by
          rw [show ((((hval + η) / (k : ℝ) : ℝ) : EReal) * ((q * k : ℕ) : EReal)) =
            ((((hval + η) / (k : ℝ)) * ((q * k : ℕ) : ℝ) : ℝ) : EReal) by norm_cast, EReal.exp_coe]
  rw [katokOpenCoverLowerEntropy_def]
  have hnn : 0 ≤ (hval + η) / (k : ℝ) :=
    div_nonneg (add_nonneg (dynamicalPartitionEntropy_nonneg g ξ) hη.le) hk_pos.le
  exact (EReal.toENNReal_le_toENNReal (Frequently.expGrowthInf_le hfreq)).trans_eq (by
    rw [show ((((hval + η) / (k : ℝ) : ℝ) : EReal)) =
      ((ENNReal.ofReal ((hval + η) / (k : ℝ)) : ℝ≥0∞) : EReal) by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hnn], EReal.toENNReal_coe])

private lemma katokOpenCoverLower_and_upper_eq_romagnoliOpenCoverEntropy
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hErg : Ergodic f μ) {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : IsSetCover Set.univ 𝒰)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    katokOpenCoverLowerEntropy μ f 𝒰 δ = ENNReal.ofReal (romagnoliOpenCoverEntropy f μ 𝒰) ∧
      katokOpenCoverUpperEntropy μ f 𝒰 δ = ENNReal.ofReal (romagnoliOpenCoverEntropy f μ 𝒰) := by
  have hmp : MeasurePreserving f μ μ := hErg.toMeasurePreserving
  obtain ⟨μHat, hμHat_prob, hmp_proj0, hmp_eHat, herg_lift⟩ := exists_natExt_measure hmp
  have hErgHat := herg_lift hErg
  let eHat := natExtEquiv f hmp.measurable
  let 𝒰Hat := coverPreimage (natExtProj0 (f := f)) 𝒰
  have h𝒰Hat_fin : 𝒰Hat.Finite := h𝒰_fin.image _
  have h𝒰Hat_meas : ∀ U ∈ 𝒰Hat, MeasurableSet U := fun _ ⟨U, hU, hEq⟩ ↦
    hEq ▸ measurable_natExtProj0 (h𝒰_meas U hU)
  have h𝒰Hat_cov : IsSetCover Set.univ 𝒰Hat := (h𝒰_cov.mono_left (Set.subset_univ _)).coverPreimage
  have hlow_eq (δ' : ℝ≥0∞) :
      katokOpenCoverLowerEntropy μ f 𝒰 δ' = katokOpenCoverLowerEntropy μHat eHat 𝒰Hat δ' := by
    rw [katokOpenCoverLowerEntropy_def, katokOpenCoverLowerEntropy_def]
    congr 2; funext n
    exact congrArg (fun m : ℕ∞ ↦ (m : ℝ≥0∞))
      (katokOpenCoverMincard_natExt_eq hmp.measurable hmp_proj0 h𝒰_meas n δ').symm
  have hup_eq :
      katokOpenCoverUpperEntropy μ f 𝒰 δ = katokOpenCoverUpperEntropy μHat eHat 𝒰Hat δ := by
    rw [katokOpenCoverUpperEntropy_def, katokOpenCoverUpperEntropy_def]
    congr 2; funext n
    exact congrArg (fun m : ℕ∞ ↦ (m : ℝ≥0∞))
      (katokOpenCoverMincard_natExt_eq hmp.measurable hmp_proj0 h𝒰_meas n δ).symm
  have hshapira (δ' : ℝ≥0∞) (h0 : 0 < δ') (h1 : δ' < 1) :
      katokOpenCoverLowerEntropy μ f 𝒰 δ' =
        ENNReal.ofReal (openCoverMeasureEntropy eHat μHat 𝒰Hat) :=
    (hlow_eq δ').trans (katokOpenCoverLowerEntropy_eq_openCoverMeasureEntropy
      hErgHat h𝒰Hat_fin h𝒰Hat_meas h𝒰Hat_cov h0 h1)
  have hrom_eq : openCoverMeasureEntropy eHat μHat 𝒰Hat = romagnoliOpenCoverEntropy f μ 𝒰 := by
    refine le_antisymm ?_
      (romagnoliOpenCoverEntropy_le_natExt_openCoverMeasureEntropy hmp hmp_proj0 hmp_eHat
        h𝒰_fin h𝒰_meas h𝒰_cov)
    rw [romagnoliOpenCoverEntropy_def]
    refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨k, hk, rfl⟩
    have hk1 : 1 ≤ k := Set.mem_Ici.mp hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    let δ' : ℝ≥0∞ := 1 - 1 / (2 * (k : ℝ≥0∞))
    have hδ'0 : 0 < δ' := tsub_pos_of_lt <| by
      rw [one_div, ENNReal.inv_lt_one]
      have h1k : (1 : ℝ≥0∞) ≤ k := by exact_mod_cast hk1
      calc (1 : ℝ≥0∞) < 2 * 1 := by norm_num
        _ ≤ 2 * k := by gcongr
    have hδ'1 : δ' < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by
      rw [one_div]; exact ENNReal.inv_ne_zero.mpr
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top k)))
    obtain ⟨ξ₀, hξ₀, href₀, _⟩ := exists_finpartition_refining_cover_card
      (dynSetCover_finite h𝒰_fin k) (dynSetCover_measurable hmp.measurable h𝒰_meas k)
      (h𝒰_cov.dynSetCover_univ Set.univ k)
    rw [le_div_iff₀ hk_pos, openCoverStaticEntropy_def]
    refine le_csInf ⟨_, ξ₀, hξ₀, href₀, rfl⟩ ?_
    rintro _ ⟨ξ, hξ, href, rfl⟩
    have h1 := katokOpenCoverLowerEntropy_le_div_partitionEntropy_iterate hErg hk1 hξ href
    rw [hshapira δ' hδ'0 hδ'1] at h1
    exact (le_div_iff₀ hk_pos).mp
      ((ENNReal.ofReal_le_ofReal_iff (div_nonneg (partitionEntropy_nonneg ξ) hk_pos.le)).mp h1)
  exact ⟨by rw [hshapira δ hδ0 hδ1, hrom_eq],
    by rw [hup_eq, katokOpenCoverUpperEntropy_eq_openCoverMeasureEntropy hErgHat h𝒰Hat_fin
      h𝒰Hat_meas h𝒰Hat_cov hδ0 hδ1, hrom_eq]⟩

/-- **Non-Invertible Shapira Open-Cover Entropy Formula (Lower Growth Rate)**: on a standard Borel
probability space, for any (not necessarily invertible) ergodic transformation `f : X → X`, any
finite measurable cover `𝒰` of `Set.univ`, and any `0 < δ < 1`,
`katokOpenCoverLowerEntropy μ f 𝒰 δ = ENNReal.ofReal (romagnoliOpenCoverEntropy f μ 𝒰)`. -/
theorem katokOpenCoverLowerEntropy_eq_romagnoliOpenCoverEntropy
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hErg : Ergodic f μ) {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : IsSetCover Set.univ 𝒰)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    katokOpenCoverLowerEntropy μ f 𝒰 δ = ENNReal.ofReal (romagnoliOpenCoverEntropy f μ 𝒰) :=
  (katokOpenCoverLower_and_upper_eq_romagnoliOpenCoverEntropy hErg h𝒰_fin h𝒰_meas h𝒰_cov
    hδ0 hδ1).1

/-- **Non-Invertible Shapira Open-Cover Entropy Formula (Upper Growth Rate)**: on a standard Borel
probability space, for any (not necessarily invertible) ergodic transformation `f : X → X`, any
finite measurable cover `𝒰` of `Set.univ`, and any `0 < δ < 1`,
`katokOpenCoverUpperEntropy μ f 𝒰 δ = ENNReal.ofReal (romagnoliOpenCoverEntropy f μ 𝒰)`. -/
theorem katokOpenCoverUpperEntropy_eq_romagnoliOpenCoverEntropy
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hErg : Ergodic f μ) {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : IsSetCover Set.univ 𝒰)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    katokOpenCoverUpperEntropy μ f 𝒰 δ = ENNReal.ofReal (romagnoliOpenCoverEntropy f μ 𝒰) :=
  (katokOpenCoverLower_and_upper_eq_romagnoliOpenCoverEntropy hErg h𝒰_fin h𝒰_meas h𝒰_cov
    hδ0 hδ1).2

/-- **Non-Invertible Scale–Cover Sandwich Inequality**: for any (not necessarily invertible)
ergodic probability system `(f, μ)` on a standard Borel pseudometric space, any finite measurable
cover `𝒰` of `Set.univ` with diameter bound `ε₁` (`0 ≤ ε₁`) and Lebesgue number at least `ε₂`,
any `ε₁' > ε₁`, and any `0 < δ < 1`,
`katokUpperScaleEntropy μ f ε₁' δ ≤ ENNReal.ofReal (romagnoliOpenCoverEntropy f μ 𝒰)` and
`ENNReal.ofReal (romagnoliOpenCoverEntropy f μ 𝒰) ≤ katokLowerScaleEntropy μ f ε₂ δ`. -/
theorem katokUpperScaleEntropy_le_romagnoliOpenCoverEntropy_le_katokLowerScaleEntropy
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {f : Y → Y} (hErg : Ergodic f μ)
    {𝒰 : Set (Set Y)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) {ε₁ ε₁' ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε_lt : ε₁ < ε₁')
    (hdiam : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ε₁)
    (hleb : ∀ x : Y, ∃ U ∈ 𝒰, Metric.ball x ε₂ ⊆ U)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    katokUpperScaleEntropy μ f ε₁' δ ≤ ENNReal.ofReal (romagnoliOpenCoverEntropy f μ 𝒰) ∧
      ENNReal.ofReal (romagnoliOpenCoverEntropy f μ 𝒰) ≤ katokLowerScaleEntropy μ f ε₂ δ := by
  constructor
  · let δ' : ℝ≥0∞ := δ / 2
    have hδ'0 : 0 < δ' := ENNReal.div_pos hδ0.ne' ENNReal.ofNat_ne_top
    have hδ'_lt : δ' < δ := ENNReal.half_lt_self hδ0.ne' (ne_top_of_lt hδ1)
    have hδ'1 : δ' < 1 := hδ'_lt.trans hδ1
    have hmono : katokUpperScaleEntropy μ f ε₁' δ ≤ katokOpenCoverUpperEntropy μ f 𝒰 δ' := by
      rw [katokUpperScaleEntropy_def, katokOpenCoverUpperEntropy_def]
      refine EReal.toENNReal_le_toENNReal (expGrowthSup_eventually_monotone ?_)
      filter_upwards [eventually_ge_atTop 1] with n _
      exact ENat.toENNReal_mono <|
        (katokBallMincard_lt_le_katokDiamMincard μ f n hε_lt δ).trans
          (katokDiamMincard_le_katokOpenCoverMincard_lt μ f n hε₁ hdiam hδ'_lt hδ'1)
    exact hmono.trans_eq
      (katokOpenCoverUpperEntropy_eq_romagnoliOpenCoverEntropy hErg h𝒰_fin h𝒰_meas h𝒰_cov hδ'0 hδ'1)
  · have hmono : katokOpenCoverLowerEntropy μ f 𝒰 δ ≤ katokLowerScaleEntropy μ f ε₂ δ := by
      rw [katokOpenCoverLowerEntropy_def, katokLowerScaleEntropy_def]
      refine EReal.toENNReal_le_toENNReal (expGrowthInf_eventually_monotone ?_)
      filter_upwards [eventually_ge_atTop 1] with n _
      exact ENat.toENNReal_mono (katokOpenCoverMincard_le_katokBallMincard μ f n hleb δ)
    exact (katokOpenCoverLowerEntropy_eq_romagnoliOpenCoverEntropy hErg h𝒰_fin h𝒰_meas h𝒰_cov
      hδ0 hδ1).symm.le.trans hmono

end NonInvertibleShapira

/-! ### Section 2: Ergodic Disintegration and Convex-Combination Approximation -/

section RomagnoliDisintegration

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

private lemma measurable_openCoverStaticEntropy_probMeasure {𝒱 : Set (Set X)} (h𝒱_fin : 𝒱.Finite)
    (h𝒱_meas : ∀ U ∈ 𝒱, MeasurableSet U) (h𝒱_cov : IsSetCover Set.univ 𝒱) :
    Measurable (fun P : ProbabilityMeasure X ↦ openCoverStaticEntropy (P : Measure X) 𝒱) := by
  let 𝒜 : Set (Set X) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet X ∪ 𝒱)
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have h𝒜_gen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace X› := le_antisymm
    (by rw [generateFrom_generateSetAlgebra_eq]
        exact MeasurableSpace.generateFrom_le fun s hs ↦ hs.elim
          (fun h ↦ MeasurableSpace.generateFrom_countableGeneratingSet (α := X) ▸
            MeasurableSpace.measurableSet_generateFrom h) (h𝒱_meas s))
    (by rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := X),
          generateFrom_generateSetAlgebra_eq]
        exact MeasurableSpace.generateFrom_mono Set.subset_union_left)
  have h𝒜_meas : ∀ ⦃A : Set X⦄, A ∈ 𝒜 → MeasurableSet A := fun A hA ↦
    h𝒜_gen ▸ MeasurableSpace.measurableSet_generateFrom hA
  have h𝒜_count : 𝒜.Countable := countable_generateSetAlgebra
    (MeasurableSpace.countable_countableGeneratingSet.union h𝒱_fin.countable)
  let 𝒫₀ : Set (Finpartition (Set.univ : Set X)) :=
    {ξ | (ξ.parts : Set (Set X)) ⊆ 𝒜 ∧ IsCoverRefinement (ξ.parts : Set (Set X)) 𝒱}
  have h𝒫₀_count : 𝒫₀.Countable := by
    have hfin : ({s : Finset (Set X) | (s : Set (Set X)) ⊆ 𝒜}).Countable := by
      have : Countable 𝒜 := h𝒜_count.to_subtype
      let φ : Finset 𝒜 → Finset (Set X) := fun s ↦ s.map ⟨Subtype.val, Subtype.val_injective⟩
      refine (Set.countable_range φ).mono fun s hs ↦ ?_
      classical
      refine ⟨s.attach.image fun x ↦ ⟨x.val, hs x.property⟩, ?_⟩
      ext A; simp only [φ, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨_, _, ⟨a, ha, h⟩, h2⟩ ↦ by subst h2; cases h; exact ha,
        fun hA ↦ ⟨A, hs hA, ⟨A, hA, rfl⟩, rfl⟩⟩
    exact (hfin.preimage_of_injOn (f := fun ξ : Finpartition (Set.univ : Set X) ↦ ξ.parts)
      fun _ _ _ _ h ↦ Finpartition.ext h).mono fun _ h ↦ h.1
  obtain ⟨ξ₀, hξ₀_meas, hξ₀_ref, _⟩ := exists_finpartition_refining_cover_card h𝒱_fin h𝒱_meas h𝒱_cov
  have h𝒫₀_ne : 𝒫₀.Nonempty := by
    obtain ⟨ξ₁, hξ₁_sub, hξ₁_ref, _⟩ := exists_finpartition_refining_algebra_card h𝒜
      (fun U hU ↦ self_subset_generateSetAlgebra (Or.inr hU)) h𝒱_fin h𝒱_cov
    exact ⟨ξ₁, hξ₁_sub, hξ₁_ref⟩
  obtain ⟨η, hη_surj⟩ := h𝒫₀_count.exists_eq_range h𝒫₀_ne
  have hη_mem (k : ℕ) : η k ∈ 𝒫₀ := hη_surj ▸ Set.mem_range_self k
  have heq : (fun P : ProbabilityMeasure X ↦ openCoverStaticEntropy (P : Measure X) 𝒱) =
      fun P : ProbabilityMeasure X ↦
        (⨅ k : ℕ, ENNReal.ofReal (partitionEntropy (P : Measure X) (η k))).toReal := by
    ext P
    have hinf_eq : openCoverStaticEntropy (P : Measure X) 𝒱 =
        ⨅ k : ℕ, partitionEntropy (P : Measure X) (η k) := by
      refine le_antisymm (le_ciInf fun k ↦ openCoverStaticEntropy_le_partitionEntropy _
        (fun C hC ↦ h𝒜_meas ((hη_mem k).1 hC)) (hη_mem k).2) ?_
      rw [openCoverStaticEntropy_def]
      refine le_csInf ⟨_, ξ₀, hξ₀_meas, hξ₀_ref, rfl⟩ fun _ ⟨ξ, hξ, href, hEq⟩ ↦ hEq ▸
        le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨ζ, hζ_sub, hζ_ref, hcond⟩ := exists_algebra_condPartitionEntropy_lt
        (ν := (P : Measure X)) h𝒜 h𝒜_gen
        (fun U hU ↦ self_subset_generateSetAlgebra (Or.inr hU)) h𝒱_fin h𝒱_cov hξ href hε
      have hζ_mem : ζ ∈ 𝒫₀ := ⟨hζ_sub, hζ_ref⟩
      rw [hη_surj] at hζ_mem; obtain ⟨k, rfl⟩ := hζ_mem
      have hbdd : BddBelow (Set.range fun j : ℕ ↦ partitionEntropy (P : Measure X) (η j)) :=
        ⟨0, by rintro _ ⟨j, rfl⟩; exact partitionEntropy_nonneg (η j)⟩
      have hle_sum : partitionEntropy (P : Measure X) (η k) ≤
          partitionEntropy (P : Measure X) ξ + condPartitionEntropy (P : Measure X) (η k) ξ :=
        (partitionEntropy_anti (fun _ hC ↦ Finpartition.measurableSet_of_mem_inf
          (fun _ hA ↦ h𝒜_meas ((hη_mem k).1 hA)) hξ hC) inf_le_left).trans_eq
          (partitionEntropy_inf_eq_add_condPartitionEntropy _ _ _)
      linarith [ciInf_le hbdd k]
    have hof : ENNReal.ofReal (openCoverStaticEntropy (P : Measure X) 𝒱) =
        ⨅ k : ℕ, ENNReal.ofReal (partitionEntropy (P : Measure X) (η k)) := by
      refine le_antisymm (le_iInf fun k ↦ ENNReal.ofReal_le_ofReal
        (openCoverStaticEntropy_le_partitionEntropy _ (fun C hC ↦ h𝒜_meas ((hη_mem k).1 hC))
          (hη_mem k).2)) ?_
      have hne : (⨅ k : ℕ, ENNReal.ofReal (partitionEntropy (P : Measure X) (η k))) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ 0)
      rw [← ENNReal.ofReal_toReal hne, hinf_eq]
      exact ENNReal.ofReal_le_ofReal (le_ciInf fun k ↦ ENNReal.toReal_le_of_le_ofReal
        (partitionEntropy_nonneg _) (iInf_le _ k))
    rw [← hof, ENNReal.toReal_ofReal (openCoverStaticEntropy_nonneg _ _)]
  rw [heq]
  refine ENNReal.measurable_toReal.comp (Measurable.iInf fun k ↦ ENNReal.measurable_ofReal.comp ?_)
  simp_rw [partitionEntropy_def]
  exact Finset.measurable_sum _ fun A hA ↦ Real.continuous_negMulLog.measurable.comp
    (ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe (h𝒜_meas ((hη_mem k).1 hA))).comp measurable_subtypeVal))

private lemma measurable_romagnoliOpenCoverEntropy_probMeasure {f : X → X} (hf : Measurable f)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) :
    Measurable (fun P : ProbabilityMeasure X ↦ romagnoliOpenCoverEntropy f (P : Measure X) 𝒰) := by
  let g : ℕ → ProbabilityMeasure X → ℝ≥0∞ := fun n P ↦ ENNReal.ofReal
    (openCoverStaticEntropy (P : Measure X) (dynSetCover f 𝒰 (n + 1)) / ((n + 1 : ℕ) : ℝ))
  have hg_meas (n : ℕ) : Measurable (g n) := ENNReal.measurable_ofReal.comp
    ((measurable_openCoverStaticEntropy_probMeasure (dynSetCover_finite (f := f) h𝒰_fin (n + 1))
      (dynSetCover_measurable hf h𝒰_meas (n + 1))
      (h𝒰_cov.dynSetCover_univ (T := f) Set.univ (n + 1))).div_const _)
  have heq : (fun P : ProbabilityMeasure X ↦ romagnoliOpenCoverEntropy f (P : Measure X) 𝒰) =
      fun P ↦ (⨅ n : ℕ, g n P).toReal := by
    ext P
    have hof : ENNReal.ofReal (romagnoliOpenCoverEntropy f (P : Measure X) 𝒰) = ⨅ n : ℕ, g n P := by
      refine le_antisymm (le_iInf fun n ↦ ENNReal.ofReal_le_ofReal
        (romagnoliOpenCoverEntropy_le_div_openCoverStaticEntropy f _ 𝒰 (Nat.le_add_left 1 n))) ?_
      have hne : (⨅ n : ℕ, g n P) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ 0)
      rw [← ENNReal.ofReal_toReal hne]; refine ENNReal.ofReal_le_ofReal ?_
      rw [romagnoliOpenCoverEntropy_def]
      refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ fun _ ⟨m, hm, hEq⟩ ↦ hEq ▸ ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Set.mem_Ici.mp hm)
      simpa only [g, Nat.add_comm 1 n] using ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (openCoverStaticEntropy_nonneg _ _) (Nat.cast_nonneg _))
        (iInf_le (fun k ↦ g k P) n)
    rw [← hof, ENNReal.toReal_ofReal (romagnoliOpenCoverEntropy_nonneg f _ 𝒰)]
  rw [heq]; exact ENNReal.measurable_toReal.comp (Measurable.iInf hg_meas)

private lemma measurable_openCoverStaticEntropy_ergodicComponent {μ : Measure X} [IsFiniteMeasure μ]
    (f : X → X) {𝒱 : Set (Set X)} (h𝒱_fin : 𝒱.Finite) (h𝒱_meas : ∀ U ∈ 𝒱, MeasurableSet U)
    (h𝒱_cov : IsSetCover Set.univ 𝒱) :
    Measurable (fun ω ↦ openCoverStaticEntropy (ergodicComponentKernel μ f ω) 𝒱) := by
  have hcomp : (fun ω ↦ openCoverStaticEntropy (ergodicComponentKernel μ f ω) 𝒱) =
      (fun P : ProbabilityMeasure X ↦ openCoverStaticEntropy (P : Measure X) 𝒱) ∘
        ergodicComponentProbMeasure μ f := by
    ext ω; simp [Function.comp_apply, coe_ergodicComponentProbMeasure]
  rw [hcomp]
  exact (measurable_openCoverStaticEntropy_probMeasure h𝒱_fin h𝒱_meas h𝒱_cov).comp
    (measurable_ergodicComponentProbMeasure μ f)

/-- On a standard Borel probability space with a measure-preserving map $f$ and finite measurable
cover $\mathcal{U}$ of `Set.univ`, the fiberwise Romagnoli open-cover entropy
$\omega \mapsto h_{\kappa_{\mu, f}(\omega)}^+(f, \mathcal{U})$ is integrable. -/
theorem integrable_romagnoliOpenCoverEntropy_ergodicComponent {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) :
    Integrable (fun ω ↦ romagnoliOpenCoverEntropy f (ergodicComponentKernel μ f ω) 𝒰) μ := by
  have hcomp : (fun ω ↦ romagnoliOpenCoverEntropy f (ergodicComponentKernel μ f ω) 𝒰) =
      (fun P : ProbabilityMeasure X ↦ romagnoliOpenCoverEntropy f (P : Measure X) 𝒰) ∘
        ergodicComponentProbMeasure μ f := by
    ext ω; simp [Function.comp_apply, coe_ergodicComponentProbMeasure]
  have hmeas : Measurable (fun ω ↦ romagnoliOpenCoverEntropy f (ergodicComponentKernel μ f ω) 𝒰) :=
    hcomp ▸ (measurable_romagnoliOpenCoverEntropy_probMeasure hf.measurable h𝒰_fin h𝒰_meas
      h𝒰_cov).comp (measurable_ergodicComponentProbMeasure μ f)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max 0 (Real.log h𝒰_fin.toFinset.card))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (romagnoliOpenCoverEntropy_nonneg f _ 𝒰)]
  exact (romagnoliOpenCoverEntropy_le_log_card f h𝒰_fin h𝒰_meas h𝒰_cov).trans (le_max_right _ _)

/-- **Ergodic Disintegration Theorem for Romagnoli's Open-Cover Entropy**: on a standard Borel
probability space, for any (not necessarily invertible) measure-preserving transformation $f$ and
finite measurable cover $\mathcal{U}$ of `Set.univ`,
$h_\mu^+(f, \mathcal{U}) = \int_\Omega h_{\kappa_{\mu, f}(\omega)}^+(f, \mathcal{U})\,d\mu(\omega)$.
-/
theorem MeasurePreserving.romagnoliOpenCoverEntropy_eq_integral_ergodicComponent {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) :
    romagnoliOpenCoverEntropy f μ 𝒰 =
      ∫ ω, romagnoliOpenCoverEntropy f (ergodicComponentKernel μ f ω) 𝒰 ∂μ := by
  have hle_upper : ∫ ω, romagnoliOpenCoverEntropy f (ergodicComponentKernel μ f ω) 𝒰 ∂μ ≤
      romagnoliOpenCoverEntropy f μ 𝒰 := by
    have hstat_le (n : ℕ) :
        ∫ ω, openCoverStaticEntropy (ergodicComponentKernel μ f ω) (dynSetCover f 𝒰 n) ∂μ ≤
          openCoverStaticEntropy μ (dynSetCover f 𝒰 n) := by
      have hVn_fin := dynSetCover_finite (f := f) h𝒰_fin n
      have hVn_meas := dynSetCover_measurable hf.measurable h𝒰_meas n
      have hVn_cov : IsSetCover Set.univ (dynSetCover f 𝒰 n) :=
        h𝒰_cov.dynSetCover_univ (T := f) Set.univ n
      obtain ⟨ξ₀, hξ₀, href₀, _⟩ := exists_finpartition_refining_cover_card hVn_fin hVn_meas hVn_cov
      have hstat_int : Integrable (fun ω ↦ openCoverStaticEntropy (ergodicComponentKernel μ f ω)
          (dynSetCover f 𝒰 n)) μ :=
        Integrable.of_bound
          (measurable_openCoverStaticEntropy_ergodicComponent (μ := μ) f hVn_fin hVn_meas
            hVn_cov).aestronglyMeasurable
          (max 0 (Real.log hVn_fin.toFinset.card)) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (openCoverStaticEntropy_nonneg _ _)]
            exact (openCoverStaticEntropy_le_log_card hVn_fin hVn_meas hVn_cov).trans
              (le_max_right _ _))
      rw [openCoverStaticEntropy_def]
      refine le_csInf ⟨_, ξ₀, hξ₀, href₀, rfl⟩ fun _ ⟨ξ, hξ, href, hEq⟩ ↦ hEq ▸ ?_
      have hnml_bdd {B : Set X} (ω : X) :
          ‖Real.negMulLog ((ergodicComponentKernel μ f ω).real B)‖ ≤ 1 := by
        have h0 : 0 ≤ (ergodicComponentKernel μ f ω).real B := measureReal_nonneg
        have h1 : (ergodicComponentKernel μ f ω).real B ≤ 1 :=
          (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg h0 h1)]
        linarith [Real.negMulLog_le_one_sub_self h0]
      have hpart_int (B : Set X) (hB : B ∈ ξ.parts) :
          Integrable (fun ω ↦ Real.negMulLog ((ergodicComponentKernel μ f ω).real B)) μ :=
        Integrable.of_bound (Real.continuous_negMulLog.measurable.comp
          (ENNReal.measurable_toReal.comp ((measurable_invariants_ergodicComponentKernel_apply
            μ f (hξ B hB)).mono (MeasurableSpace.invariants_le f) le_rfl))).aestronglyMeasurable
          1 (Eventually.of_forall hnml_bdd)
      have hξ_int : Integrable (fun ω ↦ partitionEntropy (ergodicComponentKernel μ f ω) ξ) μ := by
        simp_rw [partitionEntropy_def]; exact integrable_finsetSum ξ.parts hpart_int
      have hj_part (B : Set X) (hB : B ∈ ξ.parts) :
          ∫ ω, Real.negMulLog ((ergodicComponentKernel μ f ω).real B) ∂μ ≤
            Real.negMulLog (μ.real B) := by
        let g : X → ℝ := fun ω ↦ (ergodicComponentKernel μ f ω).real B
        have hg_meas : Measurable g := ENNReal.measurable_toReal.comp
          ((measurable_invariants_ergodicComponentKernel_apply μ f (hξ B hB)).mono
            (MeasurableSpace.invariants_le f) le_rfl)
        have hg_int : Integrable g μ := Integrable.of_bound hg_meas.aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
            exact (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ)
        have hj := Real.concaveOn_negMulLog.le_map_integral
          Real.continuous_negMulLog.continuousOn isClosed_Ici
          (Eventually.of_forall fun _ ↦ (measureReal_nonneg : g _ ∈ Set.Ici (0 : ℝ)))
          hg_int (hpart_int B hB)
        have hmean : ∫ ω, g ω ∂μ = μ.real B := by
          have hcongr :
              g =ᵐ[μ] μ[B.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.invariants f] := by
            filter_upwards [condExp_invariants_ae_eq_integral_ergodicComponentKernel (μ := μ) f
              ((integrable_const (1 : ℝ)).indicator (hξ B hB))] with ω hω
            rw [hω, integral_indicator_const _ (hξ B hB), smul_eq_mul, mul_one]
          rw [integral_congr_ae hcongr, integral_condExp (MeasurableSpace.invariants_le f),
            integral_indicator_const _ (hξ B hB), smul_eq_mul, mul_one]
        rwa [hmean] at hj
      calc ∫ ω, openCoverStaticEntropy (ergodicComponentKernel μ f ω) (dynSetCover f 𝒰 n) ∂μ
          ≤ ∫ ω, partitionEntropy (ergodicComponentKernel μ f ω) ξ ∂μ :=
            integral_mono hstat_int hξ_int fun ω ↦
              openCoverStaticEntropy_le_partitionEntropy _ hξ href
        _ = ∑ B ∈ ξ.parts, ∫ ω, Real.negMulLog ((ergodicComponentKernel μ f ω).real B) ∂μ := by
            simp_rw [partitionEntropy_def]; exact integral_finsetSum ξ.parts hpart_int
        _ ≤ ∑ B ∈ ξ.parts, Real.negMulLog (μ.real B) := Finset.sum_le_sum hj_part
    have hdom : Tendsto (fun n : ℕ ↦
        ∫ ω, openCoverStaticEntropy (ergodicComponentKernel μ f ω) (dynSetCover f 𝒰 n) / (n : ℝ) ∂μ)
        atTop (𝓝 (∫ ω, romagnoliOpenCoverEntropy f (ergodicComponentKernel μ f ω) 𝒰 ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ max 0 (Real.log h𝒰_fin.toFinset.card))
        (fun n ↦ ((measurable_openCoverStaticEntropy_ergodicComponent (μ := μ) f
          (dynSetCover_finite h𝒰_fin n) (dynSetCover_measurable hf.measurable h𝒰_meas n)
          (h𝒰_cov.dynSetCover_univ (T := f) Set.univ n)).div_const (n : ℝ)).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ?_) (by
          filter_upwards [ae_measurePreserving_ergodicComponentKernel hf] with ω hmp
          exact hmp.tendsto_openCoverStaticEntropy_div h𝒰_fin h𝒰_meas h𝒰_cov)
      filter_upwards [ae_measurePreserving_ergodicComponentKernel hf] with ω hmp
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (openCoverStaticEntropy_nonneg _ _)
        (Nat.cast_nonneg n))]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hsub := hmp.subadditive_openCoverStaticEntropy h𝒰_fin h𝒰_meas h𝒰_cov
        have hlin : ∀ m : ℕ, openCoverStaticEntropy (ergodicComponentKernel μ f ω)
            (dynSetCover f 𝒰 m) ≤
              (m : ℝ) * openCoverStaticEntropy (ergodicComponentKernel μ f ω) 𝒰 := by
          intro m; induction m with
          | zero => rw [openCoverStaticEntropy_dynSetCover_zero, Nat.cast_zero, zero_mul]
          | succ m ih =>
            have hstep := hsub m 1; dsimp only at hstep; rw [dynSetCover_one] at hstep
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            exact hstep.trans (add_le_add ih le_rfl)
        exact ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).mpr
          ((hlin n).trans_eq (mul_comm _ _))).trans
          ((openCoverStaticEntropy_le_log_card h𝒰_fin h𝒰_meas h𝒰_cov).trans (le_max_right _ _))
    exact le_of_tendsto_of_tendsto hdom
      (hf.tendsto_openCoverStaticEntropy_div h𝒰_fin h𝒰_meas h𝒰_cov)
      ((eventually_ge_atTop 1).mono fun n _ ↦ by
        dsimp only; rw [integral_div]
        exact div_le_div_of_nonneg_right (hstat_le n) (Nat.cast_nonneg n))
  refine le_antisymm ?_ hle_upper
  have : StandardBorelSpace (NatExtOrbit f) := standardBorelSpace_natExtOrbit hf.measurable
  obtain ⟨μHat, hμHat_prob, hmp_proj0, hmp_eHat, _⟩ := exists_natExt_measure hf
  let eHat := natExtEquiv f hf.measurable
  let π₀ : NatExtOrbit f → X := natExtProj0
  let 𝒰Hat := coverPreimage π₀ 𝒰
  have h𝒰Hat_fin : 𝒰Hat.Finite := h𝒰_fin.image _
  have h𝒰Hat_meas : ∀ U ∈ 𝒰Hat, MeasurableSet U := fun _ ⟨U, hU, hEq⟩ ↦
    hEq ▸ measurable_natExtProj0 (h𝒰_meas U hU)
  have h𝒰Hat_cov : IsSetCover Set.univ 𝒰Hat := (h𝒰_cov.mono_left (Set.subset_univ _)).coverPreimage
  let pushπ : NatExtOrbit f → ProbabilityMeasure X := fun ωHat ↦
    ⟨(ergodicComponentKernel μHat eHat ωHat).map π₀,
      (Measure.isProbabilityMeasure_map_iff measurable_natExtProj0.aemeasurable).mpr inferInstance⟩
  have hpush_meas : Measurable pushπ := by
    refine Measurable.subtype_mk ?_
    have heq : (fun ωHat ↦ (ergodicComponentKernel μHat eHat ωHat).map π₀) =
        (fun τ : Measure (NatExtOrbit f) ↦ τ.map π₀) ∘
          Subtype.val ∘ ergodicComponentProbMeasure μHat eHat := by
      funext ωHat
      exact congrArg (Measure.map π₀) (coe_ergodicComponentProbMeasure μHat eHat ωHat).symm
    rw [heq]
    exact (Measure.measurable_map π₀ measurable_natExtProj0).comp
      (measurable_subtypeVal.comp (measurable_ergodicComponentProbMeasure μHat eHat))
  let πMix : Measure (ProbabilityMeasure X) := μHat.map pushπ
  have hbind : πMix.bind (fun P : ProbabilityMeasure X ↦ (P : Measure X)) = μ := by
    change (μHat.map pushπ).bind (Subtype.val : ProbabilityMeasure X → Measure X) = μ
    rw [Measure.bind_map hpush_meas.aemeasurable measurable_subtypeVal.aemeasurable]
    change μHat.bind (fun ωHat ↦ (ergodicComponentKernel μHat eHat ωHat).map π₀) = μ
    rw [← Measure.map_bind (ergodicComponentKernel μHat eHat).measurable.aemeasurable
      measurable_natExtProj0.aemeasurable,
      show μHat.bind (ergodicComponentKernel μHat eHat) =
        (ergodicComponentKernel μHat eHat) ∘ₘ μHat from rfl,
      ergodicComponentKernel_comp_self, hmp_proj0.map_eq]
  have hpush_erg_ae :
      ∀ᵐ ωHat ∂μHat, Ergodic f ((pushπ ωHat : ProbabilityMeasure X) : Measure X) := by
    filter_upwards [ae_ergodic_ergodicComponentKernel hmp_eHat] with ωHat hErgω
    have hmp_f : MeasurePreserving f ((ergodicComponentKernel μHat eHat ωHat).map π₀)
        ((ergodicComponentKernel μHat eHat ωHat).map π₀) := by
      refine ⟨hf.measurable, ?_⟩
      rw [Measure.map_map hf.measurable measurable_natExtProj0,
        ← (semiconj_natExtProj0 hf.measurable).comp_eq,
        ← Measure.map_map measurable_natExtProj0 eHat.measurable, hErgω.toMeasurePreserving.map_eq]
    refine Ergodic.of_preimage_eq hmp_f fun E hE hfE ↦ ?_
    have heE : eHat ⁻¹' (π₀ ⁻¹' E) = π₀ ⁻¹' E := by
      rw [← Set.preimage_comp, (semiconj_natExtProj0 hf.measurable).comp_eq, Set.preimage_comp, hfE]
    rw [eventuallyEmptyOrUniv_iff]
    rcases hErgω.ae_empty_or_univ (measurable_natExtProj0 hE).nullMeasurableSet
        (Eventually.of_forall (Set.ext_iff.mp heE))
        with h0 | h1
    · right
      change ∀ᵐ x ∂((ergodicComponentKernel μHat eHat ωHat).map π₀), x ∉ E
      rw [ae_iff]; simp only [not_not]
      change ((ergodicComponentKernel μHat eHat ωHat).map π₀) E = 0
      rw [Measure.map_apply measurable_natExtProj0 hE]
      simpa using h0
    · left
      change ∀ᵐ x ∂((ergodicComponentKernel μHat eHat ωHat).map π₀), x ∈ E
      rw [ae_iff]
      change ((ergodicComponentKernel μHat eHat ωHat).map π₀) Eᶜ = 0
      rw [Measure.map_apply measurable_natExtProj0 hE.compl]
      simpa using h1
  have herg_mix : ∀ᵐ P : ProbabilityMeasure X ∂πMix, Ergodic f (P : Measure X) := by
    rw [ae_map_iff hpush_meas.aemeasurable (measurableSet_ergodic_probabilityMeasure hf.measurable)]
    exact hpush_erg_ae
  have hmix_eq : πMix = ergodicMixingMeasure μ f :=
    eq_ergodicMixingMeasure_of_bind_eq_of_ae_ergodic hf hbind herg_mix
  have hfiber_eq : ∀ᵐ ωHat ∂μHat,
      openCoverMeasureEntropy eHat (ergodicComponentKernel μHat eHat ωHat) 𝒰Hat =
        romagnoliOpenCoverEntropy f ((pushπ ωHat : ProbabilityMeasure X) : Measure X) 𝒰 := by
    filter_upwards [ae_ergodic_ergodicComponentKernel hmp_eHat, hpush_erg_ae]
      with ωHat hErgω hErgPush
    have hmp_p : MeasurePreserving π₀ (ergodicComponentKernel μHat eHat ωHat)
        ((pushπ ωHat : ProbabilityMeasure X) : Measure X) := ⟨measurable_natExtProj0, rfl⟩
    have hlow : katokOpenCoverLowerEntropy (ergodicComponentKernel μHat eHat ωHat) eHat 𝒰Hat
          (1 / 2) =
        katokOpenCoverLowerEntropy ((pushπ ωHat : ProbabilityMeasure X) : Measure X) f 𝒰
          (1 / 2) := by
      rw [katokOpenCoverLowerEntropy_def, katokOpenCoverLowerEntropy_def]
      congr 2; funext n
      exact congrArg (fun m : ℕ∞ ↦ (m : ℝ≥0∞))
        (katokOpenCoverMincard_natExt_eq hf.measurable hmp_p h𝒰_meas n (1 / 2))
    have h1 := katokOpenCoverLowerEntropy_eq_openCoverMeasureEntropy hErgω h𝒰Hat_fin h𝒰Hat_meas
      h𝒰Hat_cov (δ := 1 / 2) (by norm_num) (by norm_num)
    have h2 := katokOpenCoverLowerEntropy_eq_romagnoliOpenCoverEntropy hErgPush h𝒰_fin h𝒰_meas
      h𝒰_cov (δ := 1 / 2) (by norm_num) (by norm_num)
    rw [h1, h2] at hlow
    exact (ENNReal.ofReal_eq_ofReal_iff (openCoverMeasureEntropy_nonneg _ _ _)
      (romagnoliOpenCoverEntropy_nonneg _ _ _)).mp hlow
  let F : ProbabilityMeasure X → ℝ := fun P ↦ romagnoliOpenCoverEntropy f (P : Measure X) 𝒰
  have hF_meas : Measurable F :=
    measurable_romagnoliOpenCoverEntropy_probMeasure hf.measurable h𝒰_fin h𝒰_meas h𝒰_cov
  calc romagnoliOpenCoverEntropy f μ 𝒰
      ≤ openCoverMeasureEntropy eHat μHat 𝒰Hat :=
        romagnoliOpenCoverEntropy_le_natExt_openCoverMeasureEntropy hf hmp_proj0 hmp_eHat
          h𝒰_fin h𝒰_meas h𝒰_cov
    _ = ∫ ωHat, openCoverMeasureEntropy eHat (ergodicComponentKernel μHat eHat ωHat) 𝒰Hat ∂μHat :=
        hmp_eHat.openCoverMeasureEntropy_eq_integral_ergodicComponent h𝒰Hat_fin h𝒰Hat_meas h𝒰Hat_cov
    _ = ∫ ωHat, F (pushπ ωHat) ∂μHat := integral_congr_ae hfiber_eq
    _ = ∫ P, F P ∂πMix := (integral_map hpush_meas.aemeasurable hF_meas.aestronglyMeasurable).symm
    _ = ∫ P, F P ∂(ergodicMixingMeasure μ f) := by rw [hmix_eq]
    _ = ∫ ω, romagnoliOpenCoverEntropy f (ergodicComponentKernel μ f ω) 𝒰 ∂μ := by
        rw [ergodicMixingMeasure_def, integral_map
          (measurable_ergodicComponentProbMeasure μ f).aemeasurable hF_meas.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        simp only [F, coe_ergodicComponentProbMeasure]

private noncomputable def romBinUnit (N : ℕ) (x : ℝ) : Fin (N + 1) :=
  ⟨min N ⌊(N : ℝ) * x⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- **Finite convex combination of ergodic measures approximating Romagnoli open-cover entropy and
an observable integral**: on a compact metric Borel space, given an $f$-invariant probability
measure $\mu$, a finite open cover $\mathcal{U}$ of `Set.univ`, a continuous observable
$\varphi : X \to \mathbb{R}$, and $\delta > 0$, there exist $j \in \mathbb{N}$, strictly positive
weights $w : \mathrm{Fin}\, j \to \mathbb{R}$ summing to $1$, and $f$-ergodic probability measures
$\nu : \mathrm{Fin}\, j \to \mathrm{ProbabilityMeasure}\, X$ such that
1. $h_\mu^+(f, \mathcal{U}) \le \sum_i w_i\, h_{\nu_i}^+(f, \mathcal{U}) + \delta$, and
2. $\bigl|\int \varphi\, d(\sum_i w_i \nu_i) - \int \varphi\, d\mu\bigr| < \delta$. -/
theorem MeasurePreserving.exists_finset_convex_comb_ergodic_romagnoliOpenCoverEntropy_le
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {f : Y → Y} (hf : MeasurePreserving f μ μ)
    {𝒰 : Set (Set Y)} (h𝒰_fin : 𝒰.Finite) (h𝒰_open : IsOpenCover Set.univ 𝒰)
    {φ : Y → ℝ} (hφ : Continuous φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (j : ℕ) (w : Fin j → ℝ) (ν : Fin j → ProbabilityMeasure Y),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, Ergodic f (ν i : Measure Y)) ∧
      romagnoliOpenCoverEntropy f μ 𝒰 ≤
        (∑ i, w i * romagnoliOpenCoverEntropy f (ν i : Measure Y) 𝒰) + δ ∧
      |(∫ x, φ x ∂(∑ i : Fin j, ENNReal.ofReal (w i) • (ν i : Measure Y))) -
        ∫ x, φ x ∂μ| < δ := by
  classical
  have h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U := fun U hU ↦ (h𝒰_open.isOpen hU).measurableSet
  obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x : Y, |φ x| ≤ M := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
    refine ⟨max C 0 + 1, by positivity, fun x ↦ ?_⟩
    have hx := hC x (Set.mem_univ x); rw [Real.norm_eq_abs] at hx; linarith [le_max_left C 0]
  have hφ_int_any (τ : Measure Y) [IsProbabilityMeasure τ] : Integrable φ τ :=
    Integrable.of_bound hφ.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
  let h : Y → ℝ := fun ω ↦ romagnoliOpenCoverEntropy f (ergodicComponentKernel μ f ω) 𝒰
  let g : Y → ℝ := fun ω ↦ ∫ x, φ x ∂(ergodicComponentKernel μ f ω)
  have hh_int := integrable_romagnoliOpenCoverEntropy_ergodicComponent hf h𝒰_fin h𝒰_meas
    h𝒰_open.isSetCover
  have hg_ae : μ[φ | MeasurableSpace.invariants f] =ᵐ[μ] g :=
    condExp_invariants_ae_eq_integral_ergodicComponentKernel f (hφ_int_any μ)
  have hg_bound (ω : Y) : |g ω| ≤ M := abs_integral_le_integral_abs.trans
    ((integral_mono (hφ_int_any _).abs (integrable_const M) hM).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
  have hg_integral : ∫ ω, g ω ∂μ = ∫ x, φ x ∂μ := by
    rw [← integral_congr_ae hg_ae, integral_condExp (MeasurableSpace.invariants_le f)]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / δ)
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0; simp at hN; linarith [div_pos (mul_pos two_pos hM_pos) hδ]
  have hwidth : 2 * M / N < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    exact ((div_lt_iff₀ hδ).mp hN).trans_eq (mul_comm _ _)
  let g₀ : Y → ℝ := fun ω ↦ max (-M) (min M (μ[φ | MeasurableSpace.invariants f] ω))
  have hg₀_meas : Measurable g₀ := measurable_const.max (measurable_const.min
    ((stronglyMeasurable_condExp.mono (MeasurableSpace.invariants_le f)).measurable))
  have hg₀_ae : g₀ =ᵐ[μ] g := hg_ae.mono fun ω hω ↦ by
    dsimp only [g₀]; rw [hω]; have hb := abs_le.mp (hg_bound ω)
    rw [min_eq_right hb.2, max_eq_right hb.1]
  have hg₀_int : Integrable g₀ μ := Integrable.of_bound hg₀_meas.aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  let bin : Y → Fin (N + 1) := fun ω ↦ romBinUnit N ((g₀ ω + M) / (2 * M))
  let C : Fin (N + 1) → Set Y := fun r ↦ bin ⁻¹' {r}
  have hC_meas (r : Fin (N + 1)) : MeasurableSet (C r) := by
    have hpre : C r = (fun ω ↦ min N ⌊(N : ℝ) * ((g₀ ω + M) / (2 * M))⌋₊) ⁻¹' {r.val} := by
      ext ω; simp only [C, bin, romBinUnit, Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]
    rw [hpre]
    exact ((measurable_from_top (f := fun k : ℕ ↦ min N k)).comp (Nat.measurable_floor.comp
      (measurable_const.mul ((hg₀_meas.add measurable_const).div_const _))))
      (measurableSet_singleton r.val)
  have hC_disj : Pairwise (Disjoint on C) := fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((Set.mem_singleton_iff.mp h₁).symm.trans (Set.mem_singleton_iff.mp h₂))
  have hC_union : (⋃ r ∈ (Finset.univ : Finset (Fin (N + 1))), C r) = Set.univ := by ext ω; simp [C]
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun r ↦ 0 < μ.real (C r)
  have hint_pos_cells (u : Y → ℝ) (hu : Integrable u μ) :
      ∫ ω, u ω ∂μ = ∑ r : S, ∫ ω in C r.val, u ω ∂μ := by
    conv_lhs => rw [← Measure.restrict_univ (μ := μ), ← hC_union]
    rw [integral_biUnion_finset Finset.univ (fun r _ ↦ hC_meas r) (fun _ _ _ _ hne ↦ hC_disj hne)
        (fun _ _ ↦ hu.integrableOn),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r ↦ 0 < μ.real (C r)),
      Finset.sum_eq_zero (s := Finset.univ.filter fun r ↦ ¬0 < μ.real (C r)) fun r hr ↦ by
        have hEr0 : μ.real (C r) = 0 :=
          le_antisymm (not_lt.mp (Finset.mem_filter.mp hr).2) measureReal_nonneg
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hEr0
        exact setIntegral_measure_zero _ (hEr0.resolve_right (measure_ne_top μ _)),
      add_zero, ← Finset.sum_coe_sort S]
  have hpick (r : Fin (N + 1)) (hr : r ∈ S) :
      ∃ ω ∈ C r, Ergodic f (ergodicComponentKernel μ f ω) ∧ g₀ ω = g ω ∧
        (∫ x in C r, h x ∂μ) / μ.real (C r) ≤ h ω := by
    have hr_pos : 0 < μ.real (C r) := (Finset.mem_filter.mp hr).2
    have hμCr_ne : μ (C r) ≠ 0 := fun h0 ↦ by
      rw [Measure.real, h0, ENNReal.toReal_zero] at hr_pos; exact lt_irrefl 0 hr_pos
    let avg : ℝ := (∫ x in C r, h x ∂μ) / μ.real (C r)
    by_contra hnone; push Not at hnone
    have hdiff_pos : ∀ᵐ ω ∂(μ.restrict (C r)), 0 < avg - h ω := by
      filter_upwards [ae_restrict_mem (hC_meas r),
        ae_restrict_of_ae (ae_ergodic_ergodicComponentKernel hf),
        ae_restrict_of_ae hg₀_ae] with ω hωC herg hg0 using sub_pos.mpr (hnone ω hωC herg hg0)
    have hint_pos : 0 < ∫ ω in C r, (avg - h ω) ∂μ := by
      have : NeZero (μ.restrict (C r)) := ⟨fun h0 ↦
        hμCr_ne (by simpa using congrArg (fun τ : Measure Y ↦ τ Set.univ) h0)⟩
      exact (integral_pos_iff_support_of_nonneg_ae (hdiff_pos.mono fun _ h ↦ h.le)
        ((integrable_const avg).sub hh_int.integrableOn)).mpr (by
          rw [measure_congr (hdiff_pos.mono fun ω hω ↦ by simp [Function.mem_support, hω.ne'] :
            Function.support (fun ω ↦ avg - h ω) =ᵐ[μ.restrict (C r)] Set.univ),
            Measure.restrict_apply_univ]
          exact pos_iff_ne_zero.mpr hμCr_ne)
    rw [integral_sub (integrable_const avg).integrableOn hh_int.integrableOn,
      setIntegral_const, smul_eq_mul, mul_div_cancel₀ _ hr_pos.ne', sub_self] at hint_pos
    exact lt_irrefl 0 hint_pos
  choose ωr hωr_mem hωr_erg hωr_g hωr_h using fun r : S ↦ hpick r.val r.property
  let j := S.card; let e : Fin j ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let w : Fin j → ℝ := fun i ↦ μ.real (C (e i).val)
  let ν : Fin j → ProbabilityMeasure Y := fun i ↦ ergodicComponentProbMeasure μ f (ωr (e i))
  have hw_pos (i : Fin j) : 0 < w i := (Finset.mem_filter.mp (e i).property).2
  have hsum_S : ∑ r : S, μ.real (C r.val) = 1 := by
    simpa [setIntegral_const, integral_const, probReal_univ] using
      (hint_pos_cells (fun _ ↦ (1 : ℝ)) (integrable_const 1)).symm
  have hw_sum : ∑ i : Fin j, w i = 1 := by
    change ∑ i : Fin j, μ.real (C (e i).val) = 1
    rw [Equiv.sum_comp e (fun r : S ↦ μ.real (C r.val)), hsum_S]
  have hν_erg (i : Fin j) : Ergodic f (ν i : Measure Y) := by
    dsimp only [ν]; rw [coe_ergodicComponentProbMeasure]; exact hωr_erg (e i)
  have hent_le : romagnoliOpenCoverEntropy f μ 𝒰 ≤
      (∑ i : Fin j, w i * romagnoliOpenCoverEntropy f (ν i : Measure Y) 𝒰) + δ := by
    have hrew : ∑ i : Fin j, w i * romagnoliOpenCoverEntropy f (ν i : Measure Y) 𝒰 =
        ∑ r : S, μ.real (C r.val) * h (ωr r) := by
      simp_rw [show ∀ i : Fin j, w i * romagnoliOpenCoverEntropy f (ν i : Measure Y) 𝒰 =
        μ.real (C (e i).val) * h (ωr (e i)) from fun i ↦ by
          dsimp only [w, ν, h]; rw [coe_ergodicComponentProbMeasure]]
      exact Equiv.sum_comp e (fun r : S ↦ μ.real (C r.val) * h (ωr r))
    rw [hf.romagnoliOpenCoverEntropy_eq_integral_ergodicComponent h𝒰_fin h𝒰_meas h𝒰_open.isSetCover,
      hint_pos_cells h hh_int, hrew]
    exact (Finset.sum_le_sum fun r _ ↦ by
      have hrp : 0 < μ.real (C r.val) := (Finset.mem_filter.mp r.property).2
      exact ((div_le_iff₀ hrp).mp (hωr_h r)).trans_eq (mul_comm _ _)).trans (by linarith)
  have hbin_diff (r : S) : ∀ ω ∈ C r.val, |g₀ (ωr r) - g₀ ω| ≤ 2 * M / N := fun ω hω ↦ by
    have hbounds (x : Y) (hx : x ∈ C r.val) : (r.val.val : ℝ) / N ≤ (g₀ x + M) / (2 * M) ∧
        (g₀ x + M) / (2 * M) ≤ ((r.val.val : ℝ) + 1) / N := by
      have hmin_eq : min N ⌊(N : ℝ) * ((g₀ x + M) / (2 * M))⌋₊ = r.val.val := congrArg Fin.val hx
      have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hx0 : 0 ≤ (g₀ x + M) / (2 * M) := div_nonneg (by
        linarith [le_max_left (-M) (min M (μ[φ | MeasurableSpace.invariants f] x))]) (by positivity)
      have hx1 : (g₀ x + M) / (2 * M) ≤ 1 := (div_le_one (by positivity)).mpr (by
        linarith [max_le (by linarith : -M ≤ M)
          (min_le_left M (μ[φ | MeasurableSpace.invariants f] x))])
      rw [← hmin_eq]; rcases le_or_gt N ⌊(N : ℝ) * ((g₀ x + M) / (2 * M))⌋₊ with hge | hlt
      · rw [min_eq_left hge]
        have hfl : (N : ℝ) ≤ (N : ℝ) * ((g₀ x + M) / (2 * M)) :=
          (Nat.cast_le.mpr hge).trans (Nat.floor_le (by positivity))
        rw [show (g₀ x + M) / (2 * M) = 1 from le_antisymm hx1 (by nlinarith), div_self hNr.ne']
        exact ⟨le_rfl, (one_le_div hNr).mpr (by linarith)⟩
      · rw [min_eq_right hlt.le, div_le_iff₀ hNr, le_div_iff₀ hNr, mul_comm _ (N : ℝ)]
        exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
    have hb1 := hbounds (ωr r) (hωr_mem r); have hb2 := hbounds ω hω
    have hq_diff : |(g₀ (ωr r) - g₀ ω) / (2 * M)| ≤ 1 / (N : ℝ) := by
      rw [show (g₀ (ωr r) - g₀ ω) / (2 * M) =
        (g₀ (ωr r) + M) / (2 * M) - (g₀ ω + M) / (2 * M) by ring, abs_le]
      have hsub : ((r.val.val : ℝ) + 1) / N - (r.val.val : ℝ) / N = 1 / (N : ℝ) := by ring
      constructor <;> linarith
    rw [abs_div, abs_of_pos (mul_pos two_pos hM_pos),
      div_le_iff₀ (mul_pos two_pos hM_pos)] at hq_diff
    exact hq_diff.trans_eq (by ring)
  have hint_sum : ∫ x, φ x ∂(∑ i : Fin j, ENNReal.ofReal (w i) • (ν i : Measure Y)) =
      ∑ i : Fin j, w i * ∫ x, φ x ∂(ν i : Measure Y) := by
    have hgo : ∀ t : Finset (Fin j),
        ∫ x, φ x ∂(∑ i ∈ t, ENNReal.ofReal (w i) • (ν i : Measure Y)) =
          ∑ i ∈ t, w i * ∫ x, φ x ∂(ν i : Measure Y) ∧
        Integrable φ (∑ i ∈ t, ENNReal.ofReal (w i) • (ν i : Measure Y)) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp [integrable_zero_measure]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have ha_int : Integrable φ (ENNReal.ofReal (w a) • (ν a : Measure Y)) :=
          (hφ_int_any _).smul_measure ENNReal.ofReal_ne_top
        exact ⟨by rw [integral_add_measure ha_int ih.2, integral_smul_measure,
            ENNReal.toReal_ofReal (hw_pos a).le, smul_eq_mul, ih.1], ha_int.add_measure ih.2⟩
    exact (hgo Finset.univ).1
  have hphi_lt :
      |(∫ x, φ x ∂(∑ i : Fin j, ENNReal.ofReal (w i) • (ν i : Measure Y))) - ∫ x, φ x ∂μ| < δ := by
    rw [hint_sum]
    have hsum_lhs : ∑ i : Fin j, w i * ∫ x, φ x ∂(ν i : Measure Y) =
        ∑ r : S, ∫ _ω in C r.val, g₀ (ωr r) ∂μ := by
      simp_rw [show ∀ i : Fin j, w i * ∫ x, φ x ∂(ν i : Measure Y) =
        μ.real (C (e i).val) * g (ωr (e i)) from fun i ↦ by
          dsimp only [w, ν, g]; rw [coe_ergodicComponentProbMeasure]]
      rw [Equiv.sum_comp e (fun r : S ↦ μ.real (C r.val) * g (ωr r))]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [setIntegral_const, smul_eq_mul, hωr_g r]
    rw [hsum_lhs, ← hg_integral, ← integral_congr_ae hg₀_ae, hint_pos_cells g₀ hg₀_int,
      ← Finset.sum_sub_distrib]
    calc |∑ r : S, ((∫ _ω in C r.val, g₀ (ωr r) ∂μ) - ∫ ω in C r.val, g₀ ω ∂μ)|
        ≤ ∑ r : S, |(∫ _ω in C r.val, g₀ (ωr r) ∂μ) - ∫ ω in C r.val, g₀ ω ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : S, μ.real (C r.val) * (2 * M / N) := Finset.sum_le_sum fun r _ ↦ by
          rw [← integral_sub (integrable_const _).integrableOn hg₀_int.integrableOn]
          exact abs_integral_le_integral_abs.trans
            ((setIntegral_mono_on ((integrable_const _).sub hg₀_int).abs.integrableOn
              (integrable_const _).integrableOn (hC_meas r.val) (hbin_diff r)).trans_eq
              (by rw [setIntegral_const, smul_eq_mul]))
      _ = 2 * M / N := by rw [← Finset.sum_mul, hsum_S, one_mul]
      _ < δ := hwidth
  exact ⟨j, w, ν, hw_pos, hw_sum, hν_erg, hent_le, hphi_lt⟩

end RomagnoliDisintegration

/-! ### Section 3: `[Nontrivial]` Separation Witnesses -/

section Witnesses

/-- Nontrivial separation witnesses for Romagnoli's open-cover measure entropy:
(i) a nontrivial probability dynamical system and finite measurable cover with
`romagnoliOpenCoverEntropy = 0`, and (ii) a nontrivial probability dynamical system and finite
measurable cover with `0 < romagnoliOpenCoverEntropy`. -/
theorem exists_nontrivial_romagnoliOpenCoverEntropy_zero_and_pos :
    (∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (μ : Measure X)
        (_ : IsProbabilityMeasure μ) (T : X → X) (𝒰 : Set (Set X)),
        MeasurePreserving T μ μ ∧ 𝒰.Finite ∧ (∀ U ∈ 𝒰, MeasurableSet U) ∧
          IsSetCover Set.univ 𝒰 ∧ romagnoliOpenCoverEntropy T μ 𝒰 = 0) ∧
    (∃ (Y : Type) (_ : Nontrivial Y) (_ : MeasurableSpace Y) (ν : Measure Y)
        (_ : IsProbabilityMeasure ν) (S : Y → Y) (𝒱 : Set (Set Y)),
        MeasurePreserving S ν ν ∧ 𝒱.Finite ∧ (∀ U ∈ 𝒱, MeasurableSet U) ∧
          IsSetCover Set.univ 𝒱 ∧ 0 < romagnoliOpenCoverEntropy S ν 𝒱) := by
  constructor
  · let p : Measure Bool := ProbabilityTheory.uniformOn Set.univ
    have hp : IsProbabilityMeasure p :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let 𝒰 : Set (Set Bool) := {Set.univ}
    refine ⟨Bool, inferInstance, inferInstance, p, hp, id, 𝒰, MeasurePreserving.id p,
      Set.finite_singleton _, fun _ hU ↦ Set.mem_singleton_iff.mp hU ▸ .univ,
      isSetCover_singleton_univ _, le_antisymm ?_ (romagnoliOpenCoverEntropy_nonneg id p 𝒰)⟩
    have hlog := romagnoliOpenCoverEntropy_le_log_card id (μ := p) (Set.finite_singleton Set.univ)
      (fun _ hU ↦ Set.mem_singleton_iff.mp hU ▸ .univ) (isSetCover_singleton_univ _)
    have hcard : ((Set.finite_singleton (Set.univ : Set Bool)).toFinset.card : ℝ) = 1 := by simp
    exact hlog.trans_eq (by rw [hcard, Real.log_one])
  · let p : Measure Bool := ProbabilityTheory.uniformOn Set.univ
    have hp : IsProbabilityMeasure p :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let ν : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ p
    let S : (ℕ → Bool) → (ℕ → Bool) := TauCeti.Probability.shift Bool
    let Q : Finpartition (Set.univ : Set (ℕ → Bool)) := Finpartition.ofFibers fun ω ↦ ω 0
    have hErg : Ergodic S ν := Measure.ergodic_shift_infinitePi_const p
    have hQ_meas : ∀ A ∈ Q.parts, MeasurableSet A := fun _ hA ↦
      Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply 0) hA
    have hQ_cov : IsSetCover Set.univ (Q.parts : Set (Set (ℕ → Bool))) := by
      rw [isSetCover_iff, ← Finset.sup_id_set_eq_sUnion, Q.sup_parts]
    have hge_dyn (n : ℕ) : partitionEntropy ν (Q.dynamicalRefinement S n) ≤
        openCoverStaticEntropy ν (dynSetCover S (Q.parts : Set (Set (ℕ → Bool))) n) := by
      obtain ⟨ξ₀, hξ₀, href₀, _⟩ := exists_finpartition_refining_cover_card
        (dynSetCover_finite (f := S) Q.parts.finite_toSet n)
        (dynSetCover_measurable hErg.measurable hQ_meas n)
        (hQ_cov.dynSetCover_univ (T := S) Set.univ n)
      rw [openCoverStaticEntropy_def]
      refine le_csInf ⟨_, ξ₀, hξ₀, href₀, rfl⟩ fun _ ⟨ξ, hξ, href, hEq⟩ ↦ hEq ▸
        partitionEntropy_anti hξ (fun C hC ↦ ?_)
      have hle_step (j : ℕ) (hj : j < n) : ξ ≤ Q.preimage (S^[j]) := fun D hD ↦ by
        obtain ⟨E, hE, hDE⟩ := href D hD
        cases n with
        | zero => omega
        | succ n' =>
          obtain ⟨A, hA, rfl⟩ := mem_dynSetCover_succ_iff.mp hE
          have hsub : D ⊆ S^[j] ⁻¹' A ⟨j, hj⟩ :=
            hDE.trans (Set.iInter_subset (fun k : Fin (n' + 1) ↦ S^[k.val] ⁻¹' A k) ⟨j, hj⟩)
          have hne : (S^[j] ⁻¹' A ⟨j, hj⟩).Nonempty :=
            (Set.ne_empty_iff_nonempty.mp (ξ.ne_bot hD)).mono hsub
          exact ⟨S^[j] ⁻¹' A ⟨j, hj⟩, Finpartition.mem_parts_preimage_iff.mpr
            ⟨Set.ne_empty_iff_nonempty.mpr hne, A ⟨j, hj⟩, hA ⟨j, hj⟩, rfl⟩, hsub⟩
      have hle_n : ∀ m ≤ n, ξ ≤ Q.dynamicalRefinement S m := fun m hm ↦ by
        induction m with
        | zero => exact le_top
        | succ m ih =>
          rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
          exact le_inf (ih (Nat.le_of_succ_le hm)) (hle_step m hm)
      exact hle_n n le_rfl hC
    have hrom_ge : dynamicalPartitionEntropy S ν Q ≤
        romagnoliOpenCoverEntropy S ν (Q.parts : Set (Set (ℕ → Bool))) :=
      le_of_tendsto_of_tendsto (hErg.toMeasurePreserving.tendsto_partitionEntropy_div hQ_meas)
        (hErg.toMeasurePreserving.tendsto_openCoverStaticEntropy_div Q.parts.finite_toSet hQ_meas
          hQ_cov)
        ((eventually_ge_atTop 1).mono fun n _ ↦ div_le_div_of_nonneg_right (hge_dyn n)
          (Nat.cast_nonneg n))
    have hdyn_pos : 0 < dynamicalPartitionEntropy S ν Q := by
      have hks : kolmogorovSinaiEntropy S ν = ENNReal.ofReal (Real.log 2) :=
        kolmogorovSinaiEntropy_shift_bool_uniform
      have hgen : kolmogorovSinaiEntropy S ν =
          ENNReal.ofReal (dynamicalPartitionEntropy S ν Q) := by
        refine hErg.toMeasurePreserving.kolmogorovSinaiEntropy_eq_of_generateFrom_eq
          (le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA ↦
            let ⟨j, hj⟩ := Set.mem_iUnion.mp hA
            Finpartition.measurableSet_of_mem_preimage hQ_meas (hErg.measurable.iterate j) hj))
        change MeasurableSpace.pi ≤ _
        refine iSup_le fun j ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun s _ ↦ ?_
        change MeasurableSet[MeasurableSpace.generateFrom
          (⋃ k : ℕ, ((Q.preimage (S^[k])).parts : Set (Set (ℕ → Bool))))]
          ((fun ω : ℕ → Bool ↦ ω j) ⁻¹' s)
        rw [show (fun ω : ℕ → Bool ↦ ω j) ⁻¹' s = ⋃ b ∈ s, (fun ω : ℕ → Bool ↦ ω j) ⁻¹' {b} by
          ext ω; simp]
        refine MeasurableSet.biUnion (Set.to_countable s) fun b _ ↦ ?_
        have hshift (m : ℕ) (ω : ℕ → Bool) (k : ℕ) : S^[m] ω k = ω (k + m) := by
          induction m generalizing k with
          | zero => simp
          | succ m ih =>
            rw [Function.iterate_succ_apply']; dsimp only [S]
            rw [TauCeti.Probability.shift_apply, ih]; congr 1; omega
        exact MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨j,
          Finpartition.mem_parts_preimage_iff.mpr ⟨Set.ne_empty_iff_nonempty.mpr ⟨fun _ ↦ b, rfl⟩,
            (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {b}, Finpartition.mem_ofFibers_parts.mpr ⟨fun _ ↦ b, rfl⟩,
            by ext ω; simp [hshift]⟩⟩)
      rw [hks] at hgen
      have heq : dynamicalPartitionEntropy S ν Q = Real.log 2 :=
        ((ENNReal.ofReal_eq_ofReal_iff (Real.log_nonneg (by norm_num))
          (dynamicalPartitionEntropy_nonneg S Q)).mp hgen).symm
      rw [heq]; exact Real.log_pos (by norm_num)
    exact ⟨ℕ → Bool, inferInstance, inferInstance, ν, inferInstance, S,
      (Q.parts : Set (Set (ℕ → Bool))), hErg.toMeasurePreserving, Q.parts.finite_toSet, hQ_meas,
      hQ_cov, hdyn_pos.trans_le hrom_ge⟩

end Witnesses

end MeasureTheory
