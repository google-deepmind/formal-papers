module

public import PaperLib.Probability.RegularVariation.HeavyTailedWalk
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Single-Big-Jump Principle for Heavy-Tailed Multivariate Random Walks

This module builds on `PaperLib.Probability.RegularVariation.HeavyTailedWalk` to establish the
Hult--Lindskog--Mikosch--Samorodnitsky Portmanteau single-big-jump large-deviation bounds,
relative single-jump tail-ratio limits, the general finite-window catastrophe symmetric-difference
theorem, and a concrete non-degenerate i.i.d. symmetric Pareto product-measure witness under
standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsVaguelyRegularlyVarying.le_liminf_finset_sum_tail_ratio`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.limsup_finset_sum_tail_ratio_le`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.tendsto_finset_sum_tail_ratio`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.le_liminf_partialSum_tail_ratio`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.limsup_partialSum_tail_ratio_le`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.tendsto_partialSum_tail_ratio`:
  Portmanteau single-big-jump large-deviation bounds and continuity-set limits for finite windows
  and random-walk partial sums.
* `ProbabilityTheory.IsVaguelyRegularlyVarying.le_liminf_finset_sum_div_single_tail`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.limsup_finset_sum_div_single_tail_le`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.tendsto_finset_sum_div_single_tail`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.le_liminf_partialSum_div_single_tail`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.limsup_partialSum_div_single_tail_le`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.tendsto_partialSum_div_single_tail`:
  relative single-big-jump Portmanteau bounds normalized by $|J_n| \mathbb{P}(Y_0 \in n \Gamma)$.
* `IsVaguelyRegularlyVarying.tendsto_symmDiff_finset_sum_mem_smul_div_norm_tail`:
  general finite-window catastrophe symmetric-difference theorem.
* `ProbabilityTheory.exists_singleBigJump_pareto_witness`: concrete non-degenerate i.i.d. symmetric
  Pareto random-walk witness on $\mathbb{Z}$.

## References

* Jiaqi Wang, Gennady Samorodnitsky, *Clustering of large deviations events in heavy-tailed
  moving average processes: The catastrophe principle in the short-memory case*,
  arXiv:2506.10256 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Tail-measure continuity along outer thickenings and inner shrinkages -/

section TailContinuity

variable {d : ℕ}

private lemma smul_sdiff_set {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ} (hu : 0 < u) (A B : Set E) : u • (A \ B) = u • A \ u • B := by
  ext y; simp only [Set.mem_smul_set, Set.mem_sdiff, not_exists, not_and]
  refine ⟨fun ⟨x, ⟨hxA, hxB⟩, hxy⟩ ↦ ⟨⟨x, hxA, hxy⟩, fun z hzB hzy ↦ hxB ?_⟩,
    fun ⟨⟨x, hxA, hxy⟩, hyB⟩ ↦ ⟨x, ⟨hxA, fun hxB ↦ hyB x hxB hxy⟩, hxy⟩⟩
  exact ((Homeomorph.smulOfNeZero u hu.ne').injective (hxy.trans hzy.symm)) ▸ hzB

private lemma measurableSet_pos_smul {u : ℝ} (hu : 0 < u)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) : MeasurableSet (u • S) :=
  ((Homeomorph.smulOfNeZero u
    hu.ne').isOpenEmbedding.measurableEmbedding.measurableSet_image).mpr hS

private lemma cthickening_half_lt_top (μ : LocallyFiniteMeasure (PuncturedERealSpace d))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hΨ : Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    tailMeasureEuclidean μ (Metric.cthickening (δ₀ / 2) Ψ) < ∞ := by
  have hsub := cthickening_subset_compl_closedBall hΨ (half_pos hδ₀).le (half_lt_self hδ₀)
  refine (measure_mono (hsub.trans ?_)).trans_lt
    (tailMeasureEuclidean_compl_ball_lt_top μ (by linarith : 0 < (δ₀ - δ₀ / 2) / 2))
  exact Set.compl_subset_compl.mpr Metric.ball_subset_closedBall

private lemma tendsto_tailMeasureEuclidean_cthickening
    (μ : LocallyFiniteMeasure (PuncturedERealSpace d))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    Tendsto (fun ε : ℝ ↦ (tailMeasureEuclidean μ).real (Metric.cthickening ε Ψ)) (𝓝[>] 0)
      (𝓝 ((tailMeasureEuclidean μ).real (closure Ψ))) := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := hΨ_bdd
  have hfin_half := (cthickening_half_lt_top μ hδ₀ hΨ).ne
  have hcl_fin : tailMeasureEuclidean μ (closure Ψ) ≠ ∞ :=
    ((measure_mono (Metric.closure_subset_cthickening (δ₀ / 2) Ψ)).trans_lt hfin_half.lt_top).ne
  have hm := tendsto_measure_biInter_gt (μ := tailMeasureEuclidean μ)
    (s := fun ε : ℝ ↦ Metric.cthickening ε Ψ) (a := 0)
    (fun _ _ ↦ Metric.isClosed_cthickening.measurableSet.nullMeasurableSet)
    (fun _ _ _ hij ↦ Metric.cthickening_mono hij Ψ) ⟨δ₀ / 2, half_pos hδ₀, hfin_half⟩
  have hInter : (⋂ r > (0 : ℝ), Metric.cthickening r Ψ) = closure Ψ :=
    (Metric.closure_eq_iInter_cthickening Ψ).symm
  rw [hInter] at hm; exact (ENNReal.tendsto_toReal hcl_fin).comp hm

private lemma tendsto_tailMeasureEuclidean_cthickening_sdiff_interior
    (μ : LocallyFiniteMeasure (PuncturedERealSpace d))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    Tendsto (fun ε : ℝ ↦ (tailMeasureEuclidean μ).real (Metric.cthickening ε Ψ \ interior Ψ))
      (𝓝[>] 0) (𝓝 ((tailMeasureEuclidean μ).real (frontier Ψ))) := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := hΨ_bdd
  have hfin_half : tailMeasureEuclidean μ (Metric.cthickening (δ₀ / 2) Ψ \ interior Ψ) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt (cthickening_half_lt_top μ hδ₀ hΨ)).ne
  have hInter : (⋂ r > (0 : ℝ), (Metric.cthickening r Ψ \ interior Ψ)) = frontier Ψ := by
    ext x; simp only [Set.mem_iInter, Set.mem_sdiff, frontier]
    rw [Metric.closure_eq_iInter_cthickening Ψ, Set.mem_iInter₂]
    exact ⟨fun h ↦ ⟨fun r hr ↦ (h r hr).1, (h 1 zero_lt_one).2⟩,
      fun ⟨hcl, hint⟩ r hr ↦ ⟨hcl r hr, hint⟩⟩
  have hfr_sub : frontier Ψ ⊆ Metric.cthickening (δ₀ / 2) Ψ \ interior Ψ := by
    rw [← hInter]
    intro x hx
    simp only [Set.mem_iInter] at hx
    exact hx (δ₀ / 2) (half_pos hδ₀)
  have hfr_fin : tailMeasureEuclidean μ (frontier Ψ) ≠ ∞ :=
    ((measure_mono hfr_sub).trans_lt hfin_half.lt_top).ne
  have hm := tendsto_measure_biInter_gt (μ := tailMeasureEuclidean μ)
    (s := fun ε : ℝ ↦ Metric.cthickening ε Ψ \ interior Ψ) (a := 0)
    (fun _ _ ↦ (Metric.isClosed_cthickening.measurableSet.diff
      isOpen_interior.measurableSet).nullMeasurableSet)
    (fun _ _ _ hij ↦ sdiff_le_sdiff_right (Metric.cthickening_mono hij Ψ))
    ⟨δ₀ / 2, half_pos hδ₀, hfin_half⟩
  rw [hInter] at hm; exact (ENNReal.tendsto_toReal hfr_fin).comp hm

private lemma tendsto_tailMeasureEuclidean_closure_sdiff_innerCthickening
    (μ : LocallyFiniteMeasure (PuncturedERealSpace d))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    Tendsto (fun ε : ℝ ↦ (tailMeasureEuclidean μ).real (closure Ψ \ innerCthickening ε Ψ))
      (𝓝[>] 0) (𝓝 ((tailMeasureEuclidean μ).real (frontier Ψ))) := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := hΨ_bdd
  have hcl_fin : tailMeasureEuclidean μ (closure Ψ) ≠ ∞ :=
    ((measure_mono (Metric.closure_subset_cthickening (δ₀ / 2) Ψ)).trans_lt
      (cthickening_half_lt_top μ hδ₀ hΨ)).ne
  have hInter : (⋂ r > (0 : ℝ), (closure Ψ \ innerCthickening r Ψ)) = frontier Ψ := by
    ext x; simp only [Set.mem_iInter, Set.mem_sdiff, frontier]
    rw [← iUnion_innerCthickening_eq_interior Ψ, Set.mem_iUnion₂]
    exact ⟨fun h ↦ ⟨(h 1 zero_lt_one).1, fun ⟨r, hr, hxr⟩ ↦ (h r hr).2 hxr⟩,
      fun ⟨hcl, hint⟩ r hr ↦ ⟨hcl, fun hxr ↦ hint ⟨r, hr, hxr⟩⟩⟩
  have hfr_fin : tailMeasureEuclidean μ (frontier Ψ) ≠ ∞ :=
    ((measure_mono (sdiff_subset : frontier Ψ ⊆ closure Ψ)).trans_lt hcl_fin.lt_top).ne
  have hm := tendsto_measure_biInter_gt (μ := tailMeasureEuclidean μ)
    (s := fun ε : ℝ ↦ closure Ψ \ innerCthickening ε Ψ) (a := 0)
    (fun r _ ↦ (isClosed_closure.measurableSet.diff
      (isOpen_innerCthickening r Ψ).measurableSet).nullMeasurableSet)
    (fun _ _ _ hij ↦ sdiff_le_sdiff_left (innerCthickening_anti hij Ψ))
    ⟨1, zero_lt_one, ((measure_mono sdiff_subset).trans_lt hcl_fin.lt_top).ne⟩
  rw [hInter] at hm; exact (ENNReal.tendsto_toReal hfr_fin).comp hm

private lemma tendsto_tailMeasureEuclidean_innerCthickening
    (μ : LocallyFiniteMeasure (PuncturedERealSpace d))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    Tendsto (fun ε : ℝ ↦ (tailMeasureEuclidean μ).real (innerCthickening ε Ψ))
      (𝓝[>] 0) (𝓝 ((tailMeasureEuclidean μ).real (interior Ψ))) := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := hΨ_bdd
  have hcl_fin : tailMeasureEuclidean μ (closure Ψ) ≠ ∞ :=
    ((measure_mono (Metric.closure_subset_cthickening (δ₀ / 2) Ψ)).trans_lt
      (cthickening_half_lt_top μ hδ₀ hΨ)).ne
  have hsub := (tendsto_const_nhds (x := (tailMeasureEuclidean μ).real (closure Ψ))).sub
    (tendsto_tailMeasureEuclidean_closure_sdiff_innerCthickening μ ⟨δ₀, hδ₀, hΨ⟩)
  have hlim_eq : (tailMeasureEuclidean μ).real (closure Ψ) -
      (tailMeasureEuclidean μ).real (frontier Ψ) =
      (tailMeasureEuclidean μ).real (interior Ψ) := by
    have hadd := measureReal_inter_add_sdiff (μ := tailMeasureEuclidean μ) (s := closure Ψ)
      (isOpen_interior (s := Ψ)).measurableSet hcl_fin
    rw [inter_eq_right.mpr (interior_subset.trans subset_closure)] at hadd
    change (tailMeasureEuclidean μ).real (closure Ψ) -
      (tailMeasureEuclidean μ).real (closure Ψ \ interior Ψ) = _; linarith
  rw [hlim_eq] at hsub
  refine hsub.congr' (Eventually.of_forall fun ε ↦ ?_)
  have hadd := measureReal_inter_add_sdiff (μ := tailMeasureEuclidean μ) (s := closure Ψ)
    (isOpen_innerCthickening ε Ψ).measurableSet hcl_fin
  rw [inter_eq_right.mpr ((innerCthickening_subset_interior ε Ψ).trans
    (interior_subset.trans subset_closure))] at hadd
  linarith

private lemma tailMeasureEuclidean_interior_closure_eq
    (μ : LocallyFiniteMeasure (PuncturedERealSpace d))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΨ_front : tailMeasureEuclidean μ (frontier Ψ) = 0) :
    (tailMeasureEuclidean μ).real (interior Ψ) = (tailMeasureEuclidean μ).real Ψ ∧
      (tailMeasureEuclidean μ).real (closure Ψ) = (tailMeasureEuclidean μ).real Ψ := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := hΨ_bdd
  have hcl_fin : tailMeasureEuclidean μ (closure Ψ) ≠ ∞ :=
    ((measure_mono (Metric.closure_subset_cthickening (δ₀ / 2) Ψ)).trans_lt
      (cthickening_half_lt_top μ hδ₀ hΨ)).ne
  have hfr_real : (tailMeasureEuclidean μ).real (frontier Ψ) = 0 := by
    simp [measureReal_def, hΨ_front]
  have hadd := measureReal_inter_add_sdiff (μ := tailMeasureEuclidean μ) (s := closure Ψ)
    (isOpen_interior (s := Ψ)).measurableSet hcl_fin
  rw [inter_eq_right.mpr (interior_subset.trans subset_closure)] at hadd
  have hint_eq_cl : (tailMeasureEuclidean μ).real (interior Ψ) =
      (tailMeasureEuclidean μ).real (closure Ψ) := by
    change (tailMeasureEuclidean μ).real (closure Ψ \ interior Ψ) = 0 at hfr_real; linarith
  have hle1 : (tailMeasureEuclidean μ).real (interior Ψ) ≤ (tailMeasureEuclidean μ).real Ψ :=
    measureReal_mono interior_subset (((measure_mono subset_closure).trans_lt hcl_fin.lt_top).ne)
  have hle2 : (tailMeasureEuclidean μ).real Ψ ≤ (tailMeasureEuclidean μ).real (closure Ψ) :=
    measureReal_mono subset_closure hcl_fin
  exact ⟨le_antisymm hle1 (hle2.trans_eq hint_eq_cl.symm),
    le_antisymm (hint_eq_cl.symm.trans_le hle1) hle2⟩

private lemma ico_zero_nat_props :
    (∀ᶠ n : ℕ in atTop, (Finset.Ico (0 : ℤ) (n : ℤ)).Nonempty) ∧
    (∀ (n : ℕ), n ≥ 1 → ((Finset.Ico (0 : ℤ) (n : ℤ)).card : ℝ) ≤ 1 * (n : ℝ)) :=
  ⟨(eventually_ge_atTop 1).mono fun n hn ↦ ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hn⟩⟩,
    fun n _ ↦ by rw [Int.card_Ico, sub_zero, Int.toNat_natCast, one_mul]⟩

end TailContinuity

/-! ### 2. Single-big-jump Portmanteau bounds and finite-window catastrophe principle -/

section SingleBigJump

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {Y : ℤ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma identDistrib_add_of_indepFun {X₁ X₂ W₁ W₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IdentDistrib X₁ X₂ P P) (hW : IdentDistrib W₁ W₂ P P)
    (hi₁ : X₁ ⟂ᵢ[P] W₁) (hi₂ : X₂ ⟂ᵢ[P] W₂) :
    IdentDistrib (fun ω ↦ X₁ ω + W₁ ω) (fun ω ↦ X₂ ω + W₂ ω) P P :=
  (⟨hX.aemeasurable_fst.prodMk hW.aemeasurable_fst,
    hX.aemeasurable_snd.prodMk hW.aemeasurable_snd, by
      rw [hi₁.map_prod_eq_prod_map_map hX.aemeasurable_fst hW.aemeasurable_fst,
        hi₂.map_prod_eq_prod_map_map hX.aemeasurable_snd hW.aemeasurable_snd,
        hX.map_eq, hW.map_eq]⟩ :
    IdentDistrib (fun ω ↦ (X₁ ω, W₁ ω)) (fun ω ↦ (X₂ ω, W₂ ω)) P P).comp continuous_add.measurable

private lemma identDistrib_finset_sum_of_card_eq
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    {S T : Finset ℤ} (hcard : S.card = T.card) :
    IdentDistrib (fun ω ↦ ∑ i ∈ S, Y i ω) (fun ω ↦ ∑ i ∈ T, Y i ω) P P := by
  have hY_meas : ∀ i : ℤ, AEMeasurable (Y i) P := fun i ↦ (h_ident i).aemeasurable_fst
  induction S using Finset.induction_on generalizing T with
  | empty =>
    rw [Finset.card_empty, eq_comm, Finset.card_eq_zero] at hcard; subst hcard
    simp_rw [Finset.sum_empty]
    exact IdentDistrib.refl
      (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d))) P)
  | insert a S' ha IH =>
    obtain ⟨b, hb⟩ := Finset.card_pos.mp
      (by rw [← hcard, Finset.card_insert_of_notMem ha]; positivity)
    have hcard' : S'.card = (T.erase b).card := by
      rw [Finset.card_insert_of_notMem ha] at hcard
      have hb_card := Finset.card_erase_add_one hb; omega
    have hsum_eq : (fun ω ↦ ∑ i ∈ T, Y i ω) = fun ω ↦ Y b ω + ∑ i ∈ T.erase b, Y i ω := by
      ext1 ω; rw [← Finset.add_sum_erase _ _ hb]
    have hS_eq : (fun ω ↦ ∑ i ∈ insert a S', Y i ω) = fun ω ↦ Y a ω + ∑ i ∈ S', Y i ω := by
      ext1 ω; exact Finset.sum_insert ha
    have hind_a : Y a ⟂ᵢ[P] fun ω ↦ ∑ i ∈ S', Y i ω := by
      rw [show (fun ω ↦ ∑ i ∈ S', Y i ω) = ∑ i ∈ S', Y i by ext ω; simp]
      exact (h_indep.indepFun_finsetSum_of_notMem₀ hY_meas ha).symm
    have hind_b : Y b ⟂ᵢ[P] fun ω ↦ ∑ i ∈ T.erase b, Y i ω := by
      rw [show (fun ω ↦ ∑ i ∈ T.erase b, Y i ω) = ∑ i ∈ T.erase b, Y i by ext ω; simp]
      exact (h_indep.indepFun_finsetSum_of_notMem₀ hY_meas (Finset.notMem_erase b T)).symm
    rw [hS_eq, hsum_eq]
    exact identDistrib_add_of_indepFun ((h_ident a).trans (h_ident b).symm) (IH hcard')
      hind_a hind_b

omit [IsProbabilityMeasure P] in
private lemma measureReal_biUnion_mem_smul_le (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (s : Finset ℤ) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    P.real (⋃ i ∈ s, {ω | Y i ω ∈ S}) ≤ (s.card : ℝ) * P.real {ω | Y 0 ω ∈ S} := by
  refine (measureReal_biUnion_finset_le s _).trans_eq ?_
  have heq : ∀ i : ℤ, P.real {ω | Y i ω ∈ S} = P.real {ω | Y 0 ω ∈ S} := fun i ↦ by
    simp only [measureReal_def]; congr 1; exact (h_ident i).measure_mem_eq hS
  simp_rw [heq, Finset.sum_const, nsmul_eq_mul]

private lemma measureReal_biUnion_ge_sum_sub_pairs (s : Finset ℤ) {F : ℤ → Set Ω}
    (hF : ∀ i ∈ s, NullMeasurableSet (F i) P) :
    (∑ i ∈ s, P.real (F i)) - (∑ i ∈ s, ∑ j ∈ s.erase i, P.real (F i ∩ F j)) ≤
      P.real (⋃ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha IH =>
    have hFt : ∀ i ∈ t, NullMeasurableSet (F i) P :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    let U : Set Ω := ⋃ j ∈ t, F j
    have hU_null : NullMeasurableSet U P := by
      have haux : ∀ r : Finset ℤ, (∀ i ∈ r, NullMeasurableSet (F i) P) →
          NullMeasurableSet (⋃ j ∈ r, F j) P := fun r ↦ by
        induction r using Finset.induction_on with
        | empty => intro _; simp
        | insert b r' _ ih =>
          intro hr
          rw [show (⋃ j ∈ insert b r', F j) = F b ∪ ⋃ j ∈ r', F j by simp]
          exact (hr b (Finset.mem_insert_self b r')).union
            (ih fun i hi ↦ hr i (Finset.mem_insert_of_mem hi))
      exact haux t hFt
    have hIE := measureReal_union_add_inter₀ (μ := P) (s := F a) hU_null
      (measure_ne_top P _) (measure_ne_top P _)
    have hinter_le : P.real (F a ∩ U) ≤ ∑ j ∈ t, P.real (F a ∩ F j) := by
      have heq : F a ∩ U = ⋃ j ∈ t, (F a ∩ F j) := by dsimp only [U]; rw [Set.inter_iUnion₂]
      rw [heq]; exact measureReal_biUnion_finset_le t _
    have hpairs_eq : (∑ i ∈ insert a t, ∑ j ∈ (insert a t).erase i, P.real (F i ∩ F j)) =
        (∑ j ∈ t, P.real (F a ∩ F j)) +
          ∑ i ∈ t, (P.real (F i ∩ F a) + ∑ j ∈ t.erase i, P.real (F i ∩ F j)) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      have herase : (insert a t).erase i = insert a (t.erase i) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]; aesop
      rw [herase, Finset.sum_insert (fun hm ↦ ha ((Finset.mem_erase.mp hm).2))]
    have hnonneg : 0 ≤ ∑ i ∈ t, P.real (F i ∩ F a) :=
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    rw [Finset.sum_insert ha, hpairs_eq, Finset.sum_add_distrib,
      show (⋃ i ∈ insert a t, F i) = F a ∪ U by simp [U]]
    linarith [IH hFt]

omit [IsProbabilityMeasure P] in
private lemma measureReal_double_jump_le (h_indep : iIndepFun Y P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P) (s : Finset ℤ) (r : ℝ) :
    P.real (⋃ i ∈ s, ⋃ j ∈ s.erase i, {ω | r < ‖Y i ω‖ ∧ r < ‖Y j ω‖}) ≤
      (s.card : ℝ) ^ 2 * P.real {ω | r < ‖Y 0 ω‖} ^ 2 := by
  have hm : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | r < ‖v‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have h1 : ∀ k : ℤ, P.real {ω | r < ‖Y k ω‖} = P.real {ω | r < ‖Y 0 ω‖} := fun k ↦ by
    simp only [measureReal_def]; congr 1; exact (h_ident k).measure_mem_eq hm
  refine (measureReal_biUnion_finset_le s _).trans ?_
  calc ∑ i ∈ s, P.real (⋃ j ∈ s.erase i, {ω | r < ‖Y i ω‖ ∧ r < ‖Y j ω‖})
      ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, P.real {ω | r < ‖Y i ω‖ ∧ r < ‖Y j ω‖} :=
        Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le (s.erase i) _
    _ = ∑ i ∈ s, ∑ _j ∈ s.erase i, P.real {ω | r < ‖Y 0 ω‖} ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        have hind := (h_indep.indepFun
          (Finset.ne_of_mem_erase hj).symm).measure_inter_preimage_eq_mul
            {v | r < ‖v‖} {v | r < ‖v‖} hm hm
        change P.real (Y i ⁻¹' {v | r < ‖v‖} ∩ Y j ⁻¹' {v | r < ‖v‖}) = _
        rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
        change P.real {ω | r < ‖Y i ω‖} * P.real {ω | r < ‖Y j ω‖} = _; rw [h1 i, h1 j, sq]
    _ ≤ ∑ _i ∈ s, (s.card : ℝ) * P.real {ω | r < ‖Y 0 ω‖} ^ 2 :=
        Finset.sum_le_sum fun _ _ ↦ by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le) (sq_nonneg _)
    _ = (s.card : ℝ) ^ 2 * P.real {ω | r < ‖Y 0 ω‖} ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma measureReal_jump_and_remainder_le (h_indep : iIndepFun Y P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P) (s : Finset ℤ) (r t : ℝ) :
    P.real (⋃ i ∈ s, {ω | r < ‖Y i ω‖ ∧ t < ‖∑ l ∈ s.erase i, Y l ω‖}) ≤
      (s.card : ℝ) * P.real {ω | r < ‖Y 0 ω‖} *
        P.real {ω | t < ‖∑ l ∈ Finset.Ico (0 : ℤ) ((s.card - 1 : ℕ) : ℤ), Y l ω‖} := by
  have hm_r : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | r < ‖v‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hm_t : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | t < ‖v‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hY_meas : ∀ i : ℤ, AEMeasurable (Y i) P := fun i ↦ (h_ident i).aemeasurable_fst
  let K : Finset ℤ := Finset.Ico (0 : ℤ) ((s.card - 1 : ℕ) : ℤ)
  have hK_card : K.card = s.card - 1 := by simp [K]
  refine (measureReal_biUnion_finset_le s _).trans (le_of_eq ?_)
  calc ∑ i ∈ s, P.real {ω | r < ‖Y i ω‖ ∧ t < ‖∑ l ∈ s.erase i, Y l ω‖}
      = ∑ _i ∈ s, P.real {ω | r < ‖Y 0 ω‖} *
          P.real {ω | t < ‖∑ l ∈ Finset.Ico (0 : ℤ) ((s.card - 1 : ℕ) : ℤ), Y l ω‖} := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hind0 : Y i ⟂ᵢ[P] fun ω ↦ ∑ l ∈ s.erase i, Y l ω := by
          rw [show (fun ω ↦ ∑ l ∈ s.erase i, Y l ω) = ∑ l ∈ s.erase i, Y l by ext ω; simp]
          exact (h_indep.indepFun_finsetSum_of_notMem₀ hY_meas (Finset.notMem_erase i s)).symm
        have hind := hind0.measure_inter_preimage_eq_mul {v | r < ‖v‖} {v | t < ‖v‖} hm_r hm_t
        change P.real (Y i ⁻¹' {v | r < ‖v‖} ∩ (fun ω ↦ ∑ l ∈ s.erase i, Y l ω) ⁻¹'
          {v | t < ‖v‖}) = _
        rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
        have h1 : P.real (Y i ⁻¹' {v | r < ‖v‖}) = P.real {ω | r < ‖Y 0 ω‖} := by
          simp only [measureReal_def]; congr 1; exact (h_ident i).measure_mem_eq hm_r
        have h2 : P.real ((fun ω ↦ ∑ l ∈ s.erase i, Y l ω) ⁻¹' {v | t < ‖v‖}) =
            P.real {ω | t < ‖∑ l ∈ K, Y l ω‖} := by
          simp only [measureReal_def]; congr 1
          exact (identDistrib_finset_sum_of_card_eq h_indep h_ident
            (by rw [hK_card, Finset.card_erase_of_mem hi])).measure_mem_eq hm_t
        rw [h1, h2]
    _ = (s.card : ℝ) * P.real {ω | r < ‖Y 0 ω‖} *
          P.real {ω | t < ‖∑ l ∈ Finset.Ico (0 : ℤ) ((s.card - 1 : ℕ) : ℤ), Y l ω‖} := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma tendsto_jump_and_remainder_div_norm_tail (h_indep : iIndepFun Y P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P) (hmean0 : ∫ ω, Y 0 ω ∂P = 0)
    {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {C τ ε : ℝ} (hC : 0 < C) (hτ : 0 < τ) (hε : 0 < ε) {J : ℕ → Finset ℤ}
    (hJ : ∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * τ < ‖Y 0 ω‖} *
      P.real {ω | (n : ℝ) * ε < ‖∑ l ∈ Finset.Ico (0 : ℤ) (((J n).card - 1 : ℕ) : ℤ), Y l ω‖} /
        P.real {ω | (n : ℝ) < ‖Y 0 ω‖}) atTop (𝓝 0) := by
  let K : ℕ → Finset ℤ := fun n ↦ Finset.Ico (0 : ℤ) (((J n).card - 1 : ℕ) : ℤ)
  have hK : ∀ n ≥ 1, ((K n).card : ℝ) ≤ C * (n : ℝ) := fun n hn ↦
    (Nat.cast_le.mpr (by simp [K])).trans (hJ n hn)
  have hwlln := hRV.tendsto_finset_sum_norm_gt_zero h_indep h_ident hmean0 hα hC hε hK
  have hrat := ((isRegularlyVarying_norm_tail (h_ident 0).aemeasurable_snd
    hRV).tendsto_div_mul_right hτ).comp tendsto_natCast_atTop_atTop
  have hprod := hrat.mul hwlln; rw [mul_zero] at hprod
  exact hprod.congr fun n ↦ by dsimp only [Function.comp_apply, K]; ring

omit [MeasurableSpace Ω] in
private lemma sum_subset_three_bad_or_cthickening {s : Finset ℤ}
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} {δ₀ u τ ε : ℝ} (hu : 0 < u)
    (hΨ : Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    {ω | (∑ l ∈ s, Y l ω) ∈ u • Ψ} ⊆
      {ω | (∀ i ∈ s, ‖Y i ω‖ ≤ u * τ) ∧ u * (δ₀ / 2) < ‖∑ l ∈ s, Y l ω‖} ∪
      (⋃ i ∈ s, ⋃ j ∈ s.erase i, {ω | u * τ < ‖Y i ω‖ ∧ u * τ < ‖Y j ω‖}) ∪
      (⋃ i ∈ s, {ω | u * τ < ‖Y i ω‖ ∧ u * ε < ‖∑ l ∈ s.erase i, Y l ω‖}) ∪
      (⋃ i ∈ s, {ω | Y i ω ∈ u • Metric.cthickening ε Ψ}) := by
  rintro ω ⟨z, hzΨ, hsum_eq⟩
  have hδ_gt : δ₀ < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hΨ hzΨ
  by_cases hall : ∀ i ∈ s, ‖Y i ω‖ ≤ u * τ
  · refine Or.inl (Or.inl (Or.inl ⟨hall, ?_⟩))
    rw [← hsum_eq, norm_smul, Real.norm_of_nonneg hu.le]
    exact mul_lt_mul_of_pos_left (by linarith [norm_nonneg z]) hu
  · push Not at hall; obtain ⟨i, hi, hi_gt⟩ := hall
    by_cases htwo : ∃ j ∈ s.erase i, u * τ < ‖Y j ω‖
    · obtain ⟨j, hj, hj_gt⟩ := htwo
      exact Or.inl (Or.inl (Or.inr (Set.mem_biUnion hi (Set.mem_biUnion hj ⟨hi_gt, hj_gt⟩))))
    · push Not at htwo
      by_cases hrem : u * ε < ‖∑ l ∈ s.erase i, Y l ω‖
      · exact Or.inl (Or.inr (Set.mem_biUnion hi ⟨hi_gt, hrem⟩))
      · push Not at hrem; refine Or.inr (Set.mem_biUnion hi ?_)
        rw [smul_cthickening hu ε Ψ]
        have hsplit : Y i ω + ∑ l ∈ s.erase i, Y l ω ∈ u • Ψ := by
          rw [Finset.add_sum_erase s (fun l ↦ Y l ω) hi]; exact ⟨z, hzΨ, hsum_eq⟩
        exact mem_cthickening_of_add_mem hsplit hrem

omit [IsProbabilityMeasure P] in
private lemma measureReal_union4_le (A B C D : Set Ω) :
    P.real (A ∪ B ∪ C ∪ D) ≤ P.real A + P.real B + P.real C + P.real D := by
  linarith [measureReal_union_le (μ := P) (A ∪ B ∪ C) D,
    measureReal_union_le (μ := P) (A ∪ B) C, measureReal_union_le (μ := P) A B]

private lemma eventually_finset_sum_tail_ratio_le_closure_add (h_indep : iIndepFun Y P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P) (hmean0 : ∫ ω, Y 0 ω ∂P = 0)
    {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {C : ℝ} (hC : 0 < C) {J : ℕ → Finset ℤ} (hJ_ne : ∀ᶠ n : ℕ in atTop, (J n).Nonempty)
    (hJ : ∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
        (((J n).card : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖}) ≤
      (tailMeasureEuclidean μ).real (closure Ψ) + η := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := hΨ_bdd
  have hev_ε := (((tendsto_tailMeasureEuclidean_cthickening μ ⟨δ₀, hδ₀, hΨ⟩).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hη)))).and
    (eventually_nhdsWithin_iff.mpr ((gt_mem_nhds (half_pos hδ₀)).mono fun _ hx _ ↦ hx)))
  obtain ⟨ε, ⟨hε_meas, hε_lt⟩, hε_pos⟩ := (hev_ε.and self_mem_nhdsWithin).exists
  obtain ⟨τ, hτ_pos, htrunc_fn⟩ :=
    hRV.tendsto_trunc_finset_sum_norm_gt_div_single_norm_tail h_indep h_ident hmean0 hα hC
      (half_pos hδ₀)
  have hdouble := (hRV.tendsto_nat_mul_norm_tail_sq_div (h_ident 0).aemeasurable_snd hα
    hτ_pos).const_mul C
  rw [mul_zero] at hdouble
  have herr := ((htrunc_fn hτ_pos le_rfl hJ).add hdouble).add
    (tendsto_jump_and_remainder_div_norm_tail h_indep h_ident hmean0 hRV hα hC hτ_pos hε_pos hJ)
  rw [add_zero, add_zero] at herr
  have hct_bdd : ∃ δ₁ > 0, Metric.cthickening ε Ψ ⊆ (Metric.closedBall 0 δ₁)ᶜ :=
    ⟨(δ₀ - ε) / 2, by linarith,
      cthickening_subset_compl_closedBall hΨ hε_pos.le (hε_lt.trans (half_lt_self hδ₀))⟩
  have hsingle_ev : ∀ᶠ n : ℕ in atTop,
      P.real {ω | Y 0 ω ∈ (n : ℝ) • Metric.cthickening ε Ψ} / P.real {ω | (n : ℝ) < ‖Y 0 ω‖} ≤
        (tailMeasureEuclidean μ).real (Metric.cthickening ε Ψ) + η / 4 := by
    have h1 := tendsto_natCast_atTop_atTop.eventually
      (eventually_tail_ratio_le_closure_add (h_ident 0).aemeasurable_snd hRV hct_bdd
        (show 0 < η / 4 by positivity))
    have hcl : closure (Metric.cthickening ε Ψ) = Metric.cthickening ε Ψ :=
      Metric.isClosed_cthickening.closure_eq
    rwa [hcl] at h1
  filter_upwards [eventually_ge_atTop 1, hJ_ne,
    tendsto_natCast_atTop_atTop.eventually hRV.2.1,
    herr.eventually (gt_mem_nhds (show 0 < η / 4 by positivity)), hsingle_ev] with
    n hn hne hhn_pos herr_lt hsingle
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard_pos : (0 : ℝ) < (J n).card := Nat.cast_pos.mpr hne.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ (J n).card := by exact_mod_cast hne.card_pos
  let p0 := P.real {ω | (n : ℝ) < ‖Y 0 ω‖}
  let c := ((J n).card : ℝ)
  let p_tr := P.real {ω | (∀ i ∈ J n, ‖Y i ω‖ ≤ (n : ℝ) * τ) ∧
    (n : ℝ) * (δ₀ / 2) < ‖∑ i ∈ J n, Y i ω‖}
  let p_τ := P.real {ω | (n : ℝ) * τ < ‖Y 0 ω‖}
  let p_rem := P.real {ω | (n : ℝ) * ε <
    ‖∑ l ∈ Finset.Ico (0 : ℤ) (((J n).card - 1 : ℕ) : ℤ), Y l ω‖}
  let p_ct := P.real {ω | Y 0 ω ∈ (n : ℝ) • Metric.cthickening ε Ψ}
  have hP_le : P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} ≤
      p_tr + c * (C * (n : ℝ)) * p_τ ^ 2 + c * p_τ * p_rem + c * p_ct := by
    refine ((measureReal_mono
      (sum_subset_three_bad_or_cthickening (τ := τ) (ε := ε) hn_pos hΨ)).trans
      (measureReal_union4_le _ _ _ _)).trans ?_
    have h2 : P.real (⋃ i ∈ J n, ⋃ j ∈ (J n).erase i,
        {ω | (n : ℝ) * τ < ‖Y i ω‖ ∧ (n : ℝ) * τ < ‖Y j ω‖}) ≤ c * (C * (n : ℝ)) * p_τ ^ 2 := by
      refine (measureReal_double_jump_le h_indep h_ident (J n) ((n : ℝ) * τ)).trans ?_
      rw [sq c]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hJ n hn) hcard_pos.le) (sq_nonneg _)
    have h3 := measureReal_jump_and_remainder_le h_indep h_ident (J n) ((n : ℝ) * τ) ((n : ℝ) * ε)
    have h4 := measureReal_biUnion_mem_smul_le h_ident (J n)
      (measurableSet_pos_smul (S := Metric.cthickening ε Ψ) hn_pos
        Metric.isClosed_cthickening.measurableSet)
    dsimp only [c, p_tr, p_τ, p_rem, p_ct]; linarith
  have hdiv_le := div_le_div_of_nonneg_right hP_le (mul_pos hcard_pos hhn_pos).le
  have hterm1 : p_tr / (c * p0) ≤ p_tr / p0 :=
    div_le_div_of_nonneg_left measureReal_nonneg hhn_pos
      (le_mul_of_one_le_left hhn_pos.le hcard_ge1)
  have hc_ne : c ≠ 0 := hcard_pos.ne'
  have hp0_ne : p0 ≠ 0 := hhn_pos.ne'
  have hsplit_div :
      (p_tr + c * (C * (n : ℝ)) * p_τ ^ 2 + c * p_τ * p_rem + c * p_ct) / (c * p0) =
      p_tr / (c * p0) + C * ((n : ℝ) * p_τ ^ 2 / p0) + p_τ * p_rem / p0 + p_ct / p0 := by
    field_simp [hc_ne, hp0_ne]
  rw [hsplit_div] at hdiv_le
  dsimp only [c, p_tr, p_τ, p_rem, p_ct, p0] at hdiv_le hterm1; linarith

private lemma eventually_interior_sub_le_finset_sum_tail_ratio (h_indep : iIndepFun Y P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P) (hmean0 : ∫ ω, Y 0 ω ∂P = 0)
    {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {C : ℝ} (hC : 0 < C) {J : ℕ → Finset ℤ} (hJ_ne : ∀ᶠ n : ℕ in atTop, (J n).Nonempty)
    (hJ : ∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      (tailMeasureEuclidean μ).real (interior Ψ) - η ≤
        P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
          (((J n).card : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖}) := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := hΨ_bdd
  obtain ⟨ε, hε_meas, hε_pos⟩ :=
    (((tendsto_tailMeasureEuclidean_innerCthickening μ ⟨δ₀, hδ₀, hΨ⟩).eventually
      (lt_mem_nhds (sub_lt_self _ (show 0 < η / 3 by positivity)))).and self_mem_nhdsWithin).exists
  let Uε : Set (EuclideanSpace ℝ (Fin d)) := innerCthickening ε Ψ
  have hU_open : IsOpen Uε := isOpen_innerCthickening ε Ψ
  have hU_sub : Uε ⊆ Ψ := innerCthickening_subset ε Ψ
  have hU_bdd : ∃ δ₁ > 0, Uε ⊆ (Metric.closedBall 0 δ₁)ᶜ := ⟨δ₀, hδ₀, hU_sub.trans hΨ⟩
  have hliminf_U := hRV.le_liminf_tail_ratio (h_ident 0).aemeasurable_snd hU_bdd
  rw [hU_open.interior_eq] at hliminf_U
  have hU_ev_u := eventually_lt_of_lt_liminf
    ((sub_lt_self _ (show 0 < η / 3 by positivity)).trans_le hliminf_U)
    ⟨0, eventually_map.mpr (Eventually.of_forall fun u ↦
      show P.real {ω | Y 0 ω ∈ u • Uε} / P.real {ω | u < ‖Y 0 ω‖} ≥ 0 from
        div_nonneg measureReal_nonneg measureReal_nonneg)⟩
  let K : ℕ → Finset ℤ := fun n ↦ Finset.Ico (0 : ℤ) (((J n).card - 1 : ℕ) : ℤ)
  have hK : ∀ n ≥ 1, ((K n).card : ℝ) ≤ C * (n : ℝ) := fun n hn ↦
    (Nat.cast_le.mpr (by simp [K])).trans (hJ n hn)
  have hwlln := hRV.tendsto_finset_sum_norm_gt_zero h_indep h_ident hmean0 hα hC hε_pos hK
  have hdouble := (hRV.tendsto_nat_mul_norm_tail_sq_div (h_ident 0).aemeasurable_snd hα
    hδ₀).const_mul C
  rw [mul_zero] at hdouble
  let M : ℝ := (tailMeasureEuclidean μ).real (closure Uε) + 1
  have hU_up : ∀ᶠ n : ℕ in atTop,
      P.real {ω | Y 0 ω ∈ (n : ℝ) • Uε} / P.real {ω | (n : ℝ) < ‖Y 0 ω‖} ≤ M :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_tail_ratio_le_closure_add (h_ident 0).aemeasurable_snd hRV hU_bdd zero_lt_one)
  have herr := (hwlln.const_mul M).add hdouble; rw [mul_zero, add_zero] at herr
  filter_upwards [eventually_ge_atTop 1, hJ_ne,
    tendsto_natCast_atTop_atTop.eventually hRV.2.1,
    tendsto_natCast_atTop_atTop.eventually hU_ev_u, hU_up,
    herr.eventually (gt_mem_nhds (show 0 < η / 3 by positivity))] with
    n hn hne hhn_pos hU_low hU_le_M herr_lt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard_pos : (0 : ℝ) < (J n).card := Nat.cast_pos.mpr hne.card_pos
  have hY_meas : ∀ i : ℤ, AEMeasurable (Y i) P := fun i ↦ (h_ident i).aemeasurable_fst
  let F : ℤ → Set Ω := fun i ↦
    {ω | Y i ω ∈ (n : ℝ) • Uε} ∩ {ω | ‖∑ l ∈ (J n).erase i, Y l ω‖ ≤ (n : ℝ) * ε}
  have hm_nU : MeasurableSet ((n : ℝ) • Uε) := measurableSet_pos_smul hn_pos hU_open.measurableSet
  have hm_le : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ (n : ℝ) * ε} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hF_null : ∀ i ∈ J n, NullMeasurableSet (F i) P := fun i _ ↦
    ((hY_meas i).nullMeasurable hm_nU).inter
      ((Finset.aemeasurable_fun_sum ((J n).erase i) fun l _ ↦ hY_meas l).nullMeasurable hm_le)
  have hF_sub : (⋃ i ∈ J n, F i) ⊆ {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} := by
    rintro ω hω; obtain ⟨i, hi, hiU, hrem⟩ := Set.mem_iUnion₂.mp hω
    have hiU' : Y i ω ∈ innerCthickening ((n : ℝ) * ε) ((n : ℝ) • Ψ) := by
      rwa [← smul_innerCthickening hn_pos ε Ψ]
    simp only [Set.mem_ofPred_eq]
    rw [← Finset.add_sum_erase (J n) (fun l ↦ Y l ω) hi]
    exact add_mem_of_mem_innerCthickening hiU' hrem
  have hbonf :=
    (measureReal_biUnion_ge_sum_sub_pairs (J n) hF_null).trans (measureReal_mono hF_sub)
  let p0 := P.real {ω | (n : ℝ) < ‖Y 0 ω‖}
  let c := ((J n).card : ℝ)
  let pU := P.real {ω | Y 0 ω ∈ (n : ℝ) • Uε}
  let pK := P.real {ω | (n : ℝ) * ε < ‖∑ l ∈ K n, Y l ω‖}
  let pδ := P.real {ω | (n : ℝ) * δ₀ < ‖Y 0 ω‖}
  have hFi_eq : ∀ i ∈ J n, P.real (F i) = pU * (1 - pK) := fun i hi ↦ by
    have hind0 : Y i ⟂ᵢ[P] fun ω ↦ ∑ l ∈ (J n).erase i, Y l ω := by
      rw [show (fun ω ↦ ∑ l ∈ (J n).erase i, Y l ω) = ∑ l ∈ (J n).erase i, Y l by ext ω; simp]
      exact (h_indep.indepFun_finsetSum_of_notMem₀ hY_meas (Finset.notMem_erase i (J n))).symm
    have hind := hind0.measure_inter_preimage_eq_mul ((n : ℝ) • Uε)
      {v | ‖v‖ ≤ (n : ℝ) * ε} hm_nU hm_le
    change P.real (Y i ⁻¹' ((n : ℝ) • Uε) ∩
      (fun ω ↦ ∑ l ∈ (J n).erase i, Y l ω) ⁻¹' {v | ‖v‖ ≤ (n : ℝ) * ε}) = _
    rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have h1 : P.real (Y i ⁻¹' ((n : ℝ) • Uε)) = pU := by
      simp only [measureReal_def, pU]; congr 1; exact (h_ident i).measure_mem_eq hm_nU
    have h2 : P.real ((fun ω ↦ ∑ l ∈ (J n).erase i, Y l ω) ⁻¹' {v | ‖v‖ ≤ (n : ℝ) * ε}) =
        1 - pK := by
      have h2' : P.real ((fun ω ↦ ∑ l ∈ (J n).erase i, Y l ω) ⁻¹' {v | ‖v‖ ≤ (n : ℝ) * ε}) =
          P.real ((fun ω ↦ ∑ l ∈ K n, Y l ω) ⁻¹' {v | ‖v‖ ≤ (n : ℝ) * ε}) := by
        simp only [measureReal_def]; congr 1
        exact (identDistrib_finset_sum_of_card_eq h_indep h_ident
          (by simp [K, Finset.card_erase_of_mem hi])).measure_mem_eq hm_le
      have hK_null : NullMeasurableSet
          ((fun ω ↦ ∑ l ∈ K n, Y l ω) ⁻¹' {v | ‖v‖ ≤ (n : ℝ) * ε}) P :=
        (Finset.aemeasurable_fun_sum (K n) fun l _ ↦ hY_meas l).nullMeasurable hm_le
      have hsum1 := measureReal_add_measureReal_compl₀ (μ := P) hK_null
      rw [probReal_univ, show ((fun ω ↦ ∑ l ∈ K n, Y l ω) ⁻¹' {v | ‖v‖ ≤ (n : ℝ) * ε})ᶜ =
        {ω | (n : ℝ) * ε < ‖∑ l ∈ K n, Y l ω‖} by ext ω; simp] at hsum1
      dsimp only [pK]; linarith
    rw [h1, h2]
  have hpairs_le : (∑ i ∈ J n, ∑ j ∈ (J n).erase i, P.real (F i ∩ F j)) ≤
      c * (C * (n : ℝ)) * pδ ^ 2 := by
    have hm_δ : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | (n : ℝ) * δ₀ < ‖v‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have hsub_δ : (n : ℝ) • Uε ⊆ {v | (n : ℝ) * δ₀ < ‖v‖} := by
      rintro _ ⟨z, hz, rfl⟩
      have hnorm : δ₀ < ‖z‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hΨ (hU_sub hz)
      simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hn_pos.le]
      exact mul_lt_mul_of_pos_left hnorm hn_pos
    calc ∑ i ∈ J n, ∑ j ∈ (J n).erase i, P.real (F i ∩ F j)
        ≤ ∑ i ∈ J n, ∑ j ∈ (J n).erase i,
            P.real ({ω | (n : ℝ) * δ₀ < ‖Y i ω‖} ∩ {ω | (n : ℝ) * δ₀ < ‖Y j ω‖}) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            measureReal_mono fun ω ⟨⟨hiU, _⟩, ⟨hjU, _⟩⟩ ↦ ⟨hsub_δ hiU, hsub_δ hjU⟩
      _ = ∑ i ∈ J n, ∑ _j ∈ (J n).erase i, pδ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          have hind := (h_indep.indepFun
            (Finset.ne_of_mem_erase hj).symm).measure_inter_preimage_eq_mul
              {v | (n : ℝ) * δ₀ < ‖v‖} {v | (n : ℝ) * δ₀ < ‖v‖} hm_δ hm_δ
          change P.real (Y i ⁻¹' {v | (n : ℝ) * δ₀ < ‖v‖} ∩
            Y j ⁻¹' {v | (n : ℝ) * δ₀ < ‖v‖}) = _
          rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
          have h0 : ∀ k : ℤ, P.real (Y k ⁻¹' {v | (n : ℝ) * δ₀ < ‖v‖}) = pδ := fun k ↦ by
            simp only [measureReal_def, pδ]; congr 1; exact (h_ident k).measure_mem_eq hm_δ
          rw [h0 i, h0 j, sq]
      _ ≤ ∑ _i ∈ J n, (C * (n : ℝ)) * pδ ^ 2 := Finset.sum_le_sum fun _ _ ↦ by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            ((Nat.cast_le.mpr Finset.card_erase_le).trans (hJ n hn)) (sq_nonneg _)
      _ = c * (C * (n : ℝ)) * pδ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [c]; ring
  have hsum_F : ∑ i ∈ J n, P.real (F i) = c * pU * (1 - pK) := by
    rw [Finset.sum_congr rfl hFi_eq, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hdiv_ge := div_le_div_of_nonneg_right
    (show c * pU * (1 - pK) - c * (C * (n : ℝ)) * pδ ^ 2 ≤
      P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} by linarith)
    (mul_pos hcard_pos hhn_pos).le
  have hc_ne : c ≠ 0 := hcard_pos.ne'
  have hp0_ne : p0 ≠ 0 := hhn_pos.ne'
  have hsplit_div : (c * pU * (1 - pK) - c * (C * (n : ℝ)) * pδ ^ 2) / (c * p0) =
      (pU / p0) * (1 - pK) - C * ((n : ℝ) * pδ ^ 2 / p0) := by
    field_simp [hc_ne, hp0_ne]
  rw [hsplit_div] at hdiv_ge
  have hmul_M : (pU / p0) * pK ≤ M * pK := mul_le_mul_of_nonneg_right hU_le_M measureReal_nonneg
  dsimp only [c, pU, pK, pδ, p0] at hdiv_ge hmul_M; linarith

/-- **Finite-window single-big-jump Portmanteau lower bound**: for nonempty finite windows
$|J_n| \le C n$ and any $\Psi \subseteq \overline{B(0, \delta_0)}^{\mathrm{c}}$,
$\mu_{\mathbb{R}^d}(\mathrm{int}\,\Psi)$ lower-bounds the $\liminf$ of
$\mathbb{P}\bigl(\sum_{i \in J_n} Y_i \in n \Psi\bigr) /
\bigl(|J_n| \mathbb{P}(\|Y_0\| > n)\bigr)$. -/
theorem IsVaguelyRegularlyVarying.le_liminf_finset_sum_tail_ratio
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {C : ℝ} (hC : 0 < C) {J : ℕ → Finset ℤ} (hJ_ne : ∀ᶠ n : ℕ in atTop, (J n).Nonempty)
    (hJ : ∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    (tailMeasureEuclidean μ).real (interior Ψ) ≤
      Filter.liminf (fun n : ℕ ↦ P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
        (((J n).card : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖})) atTop := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
        (((J n).card : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖})) :=
    ⟨(tailMeasureEuclidean μ).real (closure Ψ) + 1,
      eventually_finset_sum_tail_ratio_le_closure_add h_indep h_ident hmean0 hRV hα hC hJ_ne hJ
        hΨ_bdd zero_lt_one⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  rw [← sub_le_iff_le_add]
  exact le_liminf_of_le hbdd.isCoboundedUnder_ge
    (eventually_interior_sub_le_finset_sum_tail_ratio h_indep h_ident hmean0 hRV hα hC hJ_ne hJ
      hΨ_bdd hη)

/-- **Finite-window single-big-jump Portmanteau upper bound**: for nonempty finite windows
$|J_n| \le C n$ and any $\Psi \subseteq \overline{B(0, \delta_0)}^{\mathrm{c}}$,
$\mu_{\mathbb{R}^d}(\overline{\Psi})$ upper-bounds the $\limsup$ of
$\mathbb{P}\bigl(\sum_{i \in J_n} Y_i \in n \Psi\bigr) /
\bigl(|J_n| \mathbb{P}(\|Y_0\| > n)\bigr)$. -/
theorem IsVaguelyRegularlyVarying.limsup_finset_sum_tail_ratio_le
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {C : ℝ} (hC : 0 < C) {J : ℕ → Finset ℤ} (hJ_ne : ∀ᶠ n : ℕ in atTop, (J n).Nonempty)
    (hJ : ∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    Filter.limsup (fun n : ℕ ↦ P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
        (((J n).card : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖})) atTop ≤
      (tailMeasureEuclidean μ).real (closure Ψ) :=
  le_of_forall_pos_le_add fun _ hη ↦ limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦
      div_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)))
    (eventually_finset_sum_tail_ratio_le_closure_add h_indep h_ident hmean0 hRV hα hC hJ_ne hJ
      hΨ_bdd hη)

/-- **Finite-window single-big-jump continuity-set limit**: when
$\mu_{\mathbb{R}^d}(\partial \Psi) = 0$,
$\mathbb{P}\bigl(\sum_{i \in J_n} Y_i \in n \Psi\bigr) /
\bigl(|J_n| \mathbb{P}(\|Y_0\| > n)\bigr) \to \mu_{\mathbb{R}^d}(\Psi)$. -/
theorem IsVaguelyRegularlyVarying.tendsto_finset_sum_tail_ratio
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {C : ℝ} (hC : 0 < C) {J : ℕ → Finset ℤ} (hJ_ne : ∀ᶠ n : ℕ in atTop, (J n).Nonempty)
    (hJ : ∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΨ_front : tailMeasureEuclidean μ (frontier Ψ) = 0) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
        (((J n).card : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖})) atTop
      (𝓝 ((tailMeasureEuclidean μ).real Ψ)) := by
  obtain ⟨hint_eq, hcl_eq⟩ := tailMeasureEuclidean_interior_closure_eq μ hΨ_bdd hΨ_front
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (eventually_interior_sub_le_finset_sum_tail_ratio h_indep h_ident hmean0 hRV hα hC hJ_ne hJ
      hΨ_bdd (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_finset_sum_tail_ratio_le_closure_add h_indep h_ident hmean0 hRV hα hC hJ_ne hJ
      hΨ_bdd (half_pos hε))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hlow := hN₁ n ((le_max_left _ _).trans hn)
  have hhigh := hN₂ n ((le_max_right _ _).trans hn)
  rw [hint_eq] at hlow; rw [hcl_eq] at hhigh; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Random-walk single-big-jump Portmanteau lower bound**
(Hult--Lindskog--Mikosch--Samorodnitsky): for $S_n = \sum_{i=0}^{n-1} Y_i$ and $\Psi$ bounded
away from $0$, $\mu_{\mathbb{R}^d}(\mathrm{int}\,\Psi) \le \liminf_{n \to \infty}
\mathbb{P}(S_n \in n \Psi) / (n \mathbb{P}(\|Y_0\| > n))$. -/
theorem IsVaguelyRegularlyVarying.le_liminf_partialSum_tail_ratio
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    (tailMeasureEuclidean μ).real (interior Ψ) ≤
      Filter.liminf (fun n : ℕ ↦
        P.real {ω | (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), Y i ω) ∈ (n : ℝ) • Ψ} /
          ((n : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖})) atTop := by
  refine (hRV.le_liminf_finset_sum_tail_ratio h_indep h_ident hmean0 hα zero_lt_one
    (J := fun n : ℕ ↦ Finset.Ico (0 : ℤ) (n : ℤ))
    ico_zero_nat_props.1 ico_zero_nat_props.2 hΨ_bdd).trans_eq (Filter.liminf_congr ?_)
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast]

/-- **Random-walk single-big-jump Portmanteau upper bound**
(Hult--Lindskog--Mikosch--Samorodnitsky): for $S_n = \sum_{i=0}^{n-1} Y_i$ and $\Psi$ bounded
away from $0$, $\limsup_{n \to \infty} \mathbb{P}(S_n \in n \Psi) /
(n \mathbb{P}(\|Y_0\| > n)) \le \mu_{\mathbb{R}^d}(\overline{\Psi})$. -/
theorem IsVaguelyRegularlyVarying.limsup_partialSum_tail_ratio_le
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    Filter.limsup (fun n : ℕ ↦
        P.real {ω | (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), Y i ω) ∈ (n : ℝ) • Ψ} /
          ((n : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖})) atTop ≤
      (tailMeasureEuclidean μ).real (closure Ψ) := by
  refine (Filter.limsup_congr ?_).trans_le
    (hRV.limsup_finset_sum_tail_ratio_le h_indep h_ident hmean0 hα zero_lt_one
      (J := fun n : ℕ ↦ Finset.Ico (0 : ℤ) (n : ℤ))
      ico_zero_nat_props.1 ico_zero_nat_props.2 hΨ_bdd)
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast]

/-- **Random-walk single-big-jump continuity-set limit**: when
$\mu_{\mathbb{R}^d}(\partial \Psi) = 0$,
$\mathbb{P}(S_n \in n \Psi) / (n \mathbb{P}(\|Y_0\| > n)) \to \mu_{\mathbb{R}^d}(\Psi)$. -/
theorem IsVaguelyRegularlyVarying.tendsto_partialSum_tail_ratio
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΨ_front : tailMeasureEuclidean μ (frontier Ψ) = 0) :
    Tendsto (fun n : ℕ ↦
        P.real {ω | (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), Y i ω) ∈ (n : ℝ) • Ψ} /
          ((n : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖})) atTop
      (𝓝 ((tailMeasureEuclidean μ).real Ψ)) := by
  refine (hRV.tendsto_finset_sum_tail_ratio h_indep h_ident hmean0 hα zero_lt_one
    (J := fun n : ℕ ↦ Finset.Ico (0 : ℤ) (n : ℤ))
    ico_zero_nat_props.1 ico_zero_nat_props.2 hΨ_bdd hΨ_front).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast]

private lemma eventually_div_single_tail_bounds (h_indep : iIndepFun Y P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P) (hmean0 : ∫ ω, Y 0 ω ∂P = 0)
    {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {C : ℝ} (hC : 0 < C) {J : ℕ → Finset ℤ} (hJ_ne : ∀ᶠ n : ℕ in atTop, (J n).Nonempty)
    (hJ : ∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ))
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_meas : MeasurableSet Γ) (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_pos : 0 < (tailMeasureEuclidean μ).real Γ)
    (hΓ_front : tailMeasureEuclidean μ (frontier Γ) = 0) {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ n : ℕ in atTop,
      (tailMeasureEuclidean μ).real (interior Ψ) / (tailMeasureEuclidean μ).real Γ - ε ≤
        P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
          (((J n).card : ℝ) * P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ})) ∧
    (∀ᶠ n : ℕ in atTop,
      P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
          (((J n).card : ℝ) * P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ}) ≤
        (tailMeasureEuclidean μ).real (closure Ψ) / (tailMeasureEuclidean μ).real Γ + ε) := by
  let cΓ : ℝ := (tailMeasureEuclidean μ).real Γ
  let aI : ℝ := (tailMeasureEuclidean μ).real (interior Ψ)
  let aC : ℝ := (tailMeasureEuclidean μ).real (closure Ψ)
  have hden := (hRV.tendsto_tail_ratio (h_ident 0).aemeasurable_snd hΓ_meas hΓ_bdd
    hΓ_front).comp tendsto_natCast_atTop_atTop
  have hlim_up : Tendsto (fun δ : ℝ ↦ (aC + δ) / (cΓ - δ)) (𝓝[>] 0) (𝓝 (aC / cΓ)) := by
    have h1 : Tendsto (fun δ : ℝ ↦ (aC + δ) / (cΓ - δ)) (𝓝 0) (𝓝 ((aC + 0) / (cΓ - 0))) :=
      (tendsto_const_nhds.add tendsto_id).div (tendsto_const_nhds.sub tendsto_id)
        (by simpa using hΓ_pos.ne')
    simpa using h1.mono_left nhdsWithin_le_nhds
  have hlim_low : Tendsto (fun δ : ℝ ↦ (aI - δ) / (cΓ + δ)) (𝓝[>] 0) (𝓝 (aI / cΓ)) := by
    have h1 : Tendsto (fun δ : ℝ ↦ (aI - δ) / (cΓ + δ)) (𝓝 0) (𝓝 ((aI - 0) / (cΓ + 0))) :=
      (tendsto_const_nhds.sub tendsto_id).div (tendsto_const_nhds.add tendsto_id)
        (by simpa using hΓ_pos.ne')
    simpa using h1.mono_left nhdsWithin_le_nhds
  have hev_δ := ((hlim_up.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).and
    (hlim_low.eventually (lt_mem_nhds (sub_lt_self _ hε)))).and
    (eventually_nhdsWithin_iff.mpr ((gt_mem_nhds hΓ_pos).mono fun _ hx _ ↦ hx))
  obtain ⟨δ, ⟨⟨hup_δ, hlow_δ⟩, hδ_lt_cΓ⟩, hδ_pos⟩ := (hev_δ.and self_mem_nhdsWithin).exists
  have hcΓ_sub : 0 < cΓ - δ := sub_pos.mpr hδ_lt_cΓ
  have hcΓ_add : 0 < cΓ + δ := by positivity
  have hden_low := hden.eventually (lt_mem_nhds (sub_lt_self cΓ hδ_pos))
  have hden_high := hden.eventually (gt_mem_nhds (lt_add_of_pos_right cΓ hδ_pos))
  have hnum_low := eventually_interior_sub_le_finset_sum_tail_ratio h_indep h_ident hmean0 hRV hα
    hC hJ_ne hJ hΨ_bdd hδ_pos
  have hnum_high := eventually_finset_sum_tail_ratio_le_closure_add h_indep h_ident hmean0 hRV hα
    hC hJ_ne hJ hΨ_bdd hδ_pos
  have hrew : ∀ n : ℕ, (J n).Nonempty → 0 < P.real {ω | (n : ℝ) < ‖Y 0 ω‖} →
      cΓ - δ < P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ} / P.real {ω | (n : ℝ) < ‖Y 0 ω‖} →
      0 < P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ} / P.real {ω | (n : ℝ) < ‖Y 0 ω‖} ∧
      P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
        (((J n).card : ℝ) * P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ}) =
      (P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
        (((J n).card : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖})) /
      (P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ} / P.real {ω | (n : ℝ) < ‖Y 0 ω‖}) :=
    fun n hne hhn_pos hd_low ↦ by
      have hcard_pos : (0 : ℝ) < (J n).card := Nat.cast_pos.mpr hne.card_pos
      have hd_pos := hcΓ_sub.trans hd_low
      have hΓn_pos := (div_pos_iff_of_pos_right hhn_pos).mp hd_pos
      exact ⟨hd_pos, by field_simp [hcard_pos.ne', hhn_pos.ne', hΓn_pos.ne']⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hJ_ne, tendsto_natCast_atTop_atTop.eventually hRV.2.1,
      hden_low, hden_high, hnum_low] with n hne hhn_pos hd_low hd_high hn_low
    dsimp only [Function.comp_apply] at hd_low hd_high
    obtain ⟨hd_pos, hident⟩ := hrew n hne hhn_pos hd_low
    rw [hident]
    rcases le_or_gt 0 (aI - δ) with ha_nn | ha_neg
    · have h1 := div_le_div₀ (div_nonneg measureReal_nonneg
        (mul_pos (Nat.cast_pos.mpr hne.card_pos) hhn_pos).le) hn_low hd_pos hd_high.le
      linarith
    · have h1 : (aI - δ) / (cΓ + δ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha_neg.le hcΓ_add.le
      have h2 : 0 ≤ (P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
            (((J n).card : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖})) /
          (P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ} / P.real {ω | (n : ℝ) < ‖Y 0 ω‖}) :=
        div_nonneg (div_nonneg measureReal_nonneg
          (mul_pos (Nat.cast_pos.mpr hne.card_pos) hhn_pos).le) hd_pos.le
      linarith
  · filter_upwards [hJ_ne, tendsto_natCast_atTop_atTop.eventually hRV.2.1,
      hden_low, hnum_high] with n hne hhn_pos hd_low hn_high
    dsimp only [Function.comp_apply] at hd_low
    obtain ⟨_, hident⟩ := hrew n hne hhn_pos hd_low
    rw [hident]
    have h1 := div_le_div₀ (add_nonneg measureReal_nonneg hδ_pos.le) hn_high hcΓ_sub hd_low.le
    linarith

/-- **Finite-window relative single-big-jump Portmanteau lower bound** normalized by
$|J_n| \mathbb{P}(Y_0 \in n \Gamma)$. -/
theorem IsVaguelyRegularlyVarying.le_liminf_finset_sum_div_single_tail
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {C : ℝ} (hC : 0 < C) {J : ℕ → Finset ℤ} (hJ_ne : ∀ᶠ n : ℕ in atTop, (J n).Nonempty)
    (hJ : ∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ))
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_meas : MeasurableSet Γ) (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_pos : 0 < (tailMeasureEuclidean μ).real Γ)
    (hΓ_front : tailMeasureEuclidean μ (frontier Γ) = 0) :
    (tailMeasureEuclidean μ).real (interior Ψ) / (tailMeasureEuclidean μ).real Γ ≤
      Filter.liminf (fun n : ℕ ↦ P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
        (((J n).card : ℝ) * P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ})) atTop := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
        (((J n).card : ℝ) * P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ})) :=
    ⟨(tailMeasureEuclidean μ).real (closure Ψ) / (tailMeasureEuclidean μ).real Γ + 1,
      (eventually_div_single_tail_bounds h_indep h_ident hmean0 hRV hα hC hJ_ne hJ hΨ_bdd
        hΓ_meas hΓ_bdd hΓ_pos hΓ_front zero_lt_one).2⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [← sub_le_iff_le_add]
  exact le_liminf_of_le hbdd.isCoboundedUnder_ge
    (eventually_div_single_tail_bounds h_indep h_ident hmean0 hRV hα hC hJ_ne hJ hΨ_bdd
      hΓ_meas hΓ_bdd hΓ_pos hΓ_front hε).1

/-- **Finite-window relative single-big-jump Portmanteau upper bound** normalized by
$|J_n| \mathbb{P}(Y_0 \in n \Gamma)$. -/
theorem IsVaguelyRegularlyVarying.limsup_finset_sum_div_single_tail_le
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {C : ℝ} (hC : 0 < C) {J : ℕ → Finset ℤ} (hJ_ne : ∀ᶠ n : ℕ in atTop, (J n).Nonempty)
    (hJ : ∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ))
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_meas : MeasurableSet Γ) (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_pos : 0 < (tailMeasureEuclidean μ).real Γ)
    (hΓ_front : tailMeasureEuclidean μ (frontier Γ) = 0) :
    Filter.limsup (fun n : ℕ ↦ P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
        (((J n).card : ℝ) * P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ})) atTop ≤
      (tailMeasureEuclidean μ).real (closure Ψ) / (tailMeasureEuclidean μ).real Γ :=
  le_of_forall_pos_le_add fun _ hε ↦ limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦
      div_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)))
    (eventually_div_single_tail_bounds h_indep h_ident hmean0 hRV hα hC hJ_ne hJ hΨ_bdd
      hΓ_meas hΓ_bdd hΓ_pos hΓ_front hε).2

/-- **Finite-window relative single-big-jump continuity-set limit** normalized by
$|J_n| \mathbb{P}(Y_0 \in n \Gamma)$. -/
theorem IsVaguelyRegularlyVarying.tendsto_finset_sum_div_single_tail
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {C : ℝ} (hC : 0 < C) {J : ℕ → Finset ℤ} (hJ_ne : ∀ᶠ n : ℕ in atTop, (J n).Nonempty)
    (hJ : ∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ))
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΨ_front : tailMeasureEuclidean μ (frontier Ψ) = 0)
    (hΓ_meas : MeasurableSet Γ) (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_pos : 0 < (tailMeasureEuclidean μ).real Γ)
    (hΓ_front : tailMeasureEuclidean μ (frontier Γ) = 0) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ} /
        (((J n).card : ℝ) * P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ})) atTop
      (𝓝 ((tailMeasureEuclidean μ).real Ψ / (tailMeasureEuclidean μ).real Γ)) := by
  obtain ⟨hint_eq, hcl_eq⟩ := tailMeasureEuclidean_interior_closure_eq μ hΨ_bdd hΨ_front
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨hev_low, hev_high⟩ := eventually_div_single_tail_bounds h_indep h_ident hmean0 hRV hα
    hC hJ_ne hJ hΨ_bdd hΓ_meas hΓ_bdd hΓ_pos hΓ_front (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_low
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev_high
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hlow := hN₁ n ((le_max_left _ _).trans hn)
  have hhigh := hN₂ n ((le_max_right _ _).trans hn)
  rw [hint_eq] at hlow; rw [hcl_eq] at hhigh; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Random-walk relative single-big-jump Portmanteau lower bound** normalized by
$n \mathbb{P}(Y_0 \in n \Gamma)$. -/
theorem IsVaguelyRegularlyVarying.le_liminf_partialSum_div_single_tail
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_meas : MeasurableSet Γ) (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_pos : 0 < (tailMeasureEuclidean μ).real Γ)
    (hΓ_front : tailMeasureEuclidean μ (frontier Γ) = 0) :
    (tailMeasureEuclidean μ).real (interior Ψ) / (tailMeasureEuclidean μ).real Γ ≤
      Filter.liminf (fun n : ℕ ↦
        P.real {ω | (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), Y i ω) ∈ (n : ℝ) • Ψ} /
          ((n : ℝ) * P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ})) atTop := by
  refine (hRV.le_liminf_finset_sum_div_single_tail h_indep h_ident hmean0 hα zero_lt_one
    (J := fun n : ℕ ↦ Finset.Ico (0 : ℤ) (n : ℤ))
    ico_zero_nat_props.1 ico_zero_nat_props.2 hΨ_bdd hΓ_meas hΓ_bdd hΓ_pos
    hΓ_front).trans_eq (Filter.liminf_congr ?_)
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast]

/-- **Random-walk relative single-big-jump Portmanteau upper bound** normalized by
$n \mathbb{P}(Y_0 \in n \Gamma)$. -/
theorem IsVaguelyRegularlyVarying.limsup_partialSum_div_single_tail_le
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_meas : MeasurableSet Γ) (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_pos : 0 < (tailMeasureEuclidean μ).real Γ)
    (hΓ_front : tailMeasureEuclidean μ (frontier Γ) = 0) :
    Filter.limsup (fun n : ℕ ↦
        P.real {ω | (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), Y i ω) ∈ (n : ℝ) • Ψ} /
          ((n : ℝ) * P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ})) atTop ≤
      (tailMeasureEuclidean μ).real (closure Ψ) / (tailMeasureEuclidean μ).real Γ := by
  refine (Filter.limsup_congr ?_).trans_le
    (hRV.limsup_finset_sum_div_single_tail_le h_indep h_ident hmean0 hα zero_lt_one
      (J := fun n : ℕ ↦ Finset.Ico (0 : ℤ) (n : ℤ))
      ico_zero_nat_props.1 ico_zero_nat_props.2 hΨ_bdd hΓ_meas hΓ_bdd hΓ_pos hΓ_front)
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast]

/-- **Random-walk relative single-big-jump continuity-set limit**: for Borel continuity sets
$\Psi, \Gamma$ bounded away from $0$ with $\mu_{\mathbb{R}^d}(\Gamma) > 0$,
$\mathbb{P}(S_n \in n \Psi) / (n \mathbb{P}(Y_0 \in n \Gamma)) \to
\mu_{\mathbb{R}^d}(\Psi) / \mu_{\mathbb{R}^d}(\Gamma)$. -/
theorem IsVaguelyRegularlyVarying.tendsto_partialSum_div_single_tail
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΨ_front : tailMeasureEuclidean μ (frontier Ψ) = 0)
    (hΓ_meas : MeasurableSet Γ) (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_pos : 0 < (tailMeasureEuclidean μ).real Γ)
    (hΓ_front : tailMeasureEuclidean μ (frontier Γ) = 0) :
    Tendsto (fun n : ℕ ↦
        P.real {ω | (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), Y i ω) ∈ (n : ℝ) • Ψ} /
          ((n : ℝ) * P.real {ω | Y 0 ω ∈ (n : ℝ) • Γ})) atTop
      (𝓝 ((tailMeasureEuclidean μ).real Ψ / (tailMeasureEuclidean μ).real Γ)) := by
  refine (hRV.tendsto_finset_sum_div_single_tail h_indep h_ident hmean0 hα zero_lt_one
    (J := fun n : ℕ ↦ Finset.Ico (0 : ℤ) (n : ℤ))
    ico_zero_nat_props.1 ico_zero_nat_props.2 hΨ_bdd hΨ_front hΓ_meas hΓ_bdd hΓ_pos
    hΓ_front).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast]

/-- **General finite-window catastrophe symmetric-difference theorem**: for i.i.d. zero-mean
random vectors $Y_i \in \mathrm{RV}(\mu, \alpha)$ ($\alpha > 1$), finite windows $|J_n| \le C n$,
and any Borel continuity set $\Psi$ bounded away from $0$,
$\mathbb{P}\bigl(\{\sum_{i \in J_n} Y_i \in n \Psi\} \mathbin{\triangle}
\bigcup_{i \in J_n} \{Y_i \in n \Psi\}\bigr) / (n \mathbb{P}(\|Y_0\| > n)) \to 0$. -/
theorem IsVaguelyRegularlyVarying.tendsto_symmDiff_finset_sum_mem_smul_div_norm_tail
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {C : ℝ} (hC : 0 < C) {J : ℕ → Finset ℤ}
    (hJ : ∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_meas : MeasurableSet Ψ)
    (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΨ_front : tailMeasureEuclidean μ (frontier Ψ) = 0) :
    Tendsto (fun n : ℕ ↦ P.real (symmDiff
        {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ}
        (⋃ i ∈ J n, {ω | Y i ω ∈ (n : ℝ) • Ψ})) /
      ((n : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖})) atTop (𝓝 0) := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := hΨ_bdd
  have hfr_real : (tailMeasureEuclidean μ).real (frontier Ψ) = 0 := by
    simp [measureReal_def, hΨ_front]
  rw [Metric.tendsto_atTop]; intro η hη
  have hlim_out := tendsto_tailMeasureEuclidean_cthickening_sdiff_interior μ ⟨δ₀, hδ₀, hΨ⟩
  have hlim_in := tendsto_tailMeasureEuclidean_closure_sdiff_innerCthickening μ ⟨δ₀, hδ₀, hΨ⟩
  rw [hfr_real] at hlim_out hlim_in
  have hev_ε := ((hlim_out.eventually (gt_mem_nhds (show 0 < η / (8 * C) by positivity))).and
    (hlim_in.eventually (gt_mem_nhds (show 0 < η / (8 * C) by positivity)))).and
    (eventually_nhdsWithin_iff.mpr ((gt_mem_nhds (half_pos hδ₀)).mono fun _ hx _ ↦ hx))
  obtain ⟨ε, ⟨⟨hε_out, hε_in⟩, hε_lt⟩, hε_pos⟩ := (hev_ε.and self_mem_nhdsWithin).exists
  obtain ⟨τ, hτ_pos, htrunc_fn⟩ :=
    hRV.tendsto_trunc_finset_sum_norm_gt_div_single_norm_tail h_indep h_ident hmean0 hα hC
      (half_pos hδ₀)
  have hdouble := (hRV.tendsto_nat_mul_norm_tail_sq_div (h_ident 0).aemeasurable_snd hα
    hτ_pos).const_mul (C ^ 2)
  rw [mul_zero] at hdouble
  have hrem_τ := (tendsto_jump_and_remainder_div_norm_tail h_indep h_ident hmean0 hRV hα hC
    hτ_pos hε_pos hJ).const_mul C
  have hrem_δ := (tendsto_jump_and_remainder_div_norm_tail h_indep h_ident hmean0 hRV hα hC
    hδ₀ hε_pos hJ).const_mul C
  rw [mul_zero] at hrem_τ hrem_δ
  let Sout : Set (EuclideanSpace ℝ (Fin d)) := Metric.cthickening ε Ψ \ Ψ
  let Sin : Set (EuclideanSpace ℝ (Fin d)) := Ψ \ innerCthickening ε Ψ
  have hSout_bdd : ∃ δ₁ > 0, Sout ⊆ (Metric.closedBall 0 δ₁)ᶜ :=
    ⟨(δ₀ - ε) / 2, by linarith, sdiff_subset.trans
      (cthickening_subset_compl_closedBall hΨ hε_pos.le (hε_lt.trans (half_lt_self hδ₀)))⟩
  have hSin_bdd : ∃ δ₁ > 0, Sin ⊆ (Metric.closedBall 0 δ₁)ᶜ := ⟨δ₀, hδ₀, sdiff_subset.trans hΨ⟩
  have hSout_cl : (tailMeasureEuclidean μ).real (closure Sout) ≤
      (tailMeasureEuclidean μ).real (Metric.cthickening ε Ψ \ interior Ψ) := by
    have hfin : tailMeasureEuclidean μ (Metric.cthickening ε Ψ \ interior Ψ) ≠ ∞ := by
      have hsub := cthickening_subset_compl_closedBall hΨ hε_pos.le
        (hε_lt.trans (half_lt_self hδ₀))
      refine ((measure_mono (sdiff_subset.trans (hsub.trans ?_))).trans_lt
        (tailMeasureEuclidean_compl_ball_lt_top μ (by linarith : 0 < (δ₀ - ε) / 2))).ne
      exact Set.compl_subset_compl.mpr Metric.ball_subset_closedBall
    exact measureReal_mono (closure_minimal (sdiff_le_sdiff_left interior_subset)
      (Metric.isClosed_cthickening.sdiff isOpen_interior)) hfin
  have hSin_cl : (tailMeasureEuclidean μ).real (closure Sin) ≤
      (tailMeasureEuclidean μ).real (closure Ψ \ innerCthickening ε Ψ) := by
    have hcl_fin : tailMeasureEuclidean μ (closure Ψ \ innerCthickening ε Ψ) ≠ ∞ :=
      ((measure_mono (sdiff_subset.trans
        (Metric.closure_subset_cthickening (δ₀ / 2) Ψ))).trans_lt
        (cthickening_half_lt_top μ hδ₀ hΨ)).ne
    exact measureReal_mono (closure_minimal (sdiff_le_sdiff_right subset_closure)
      (isClosed_closure.sdiff (isOpen_innerCthickening ε Ψ))) hcl_fin
  have hev_out_u := tendsto_natCast_atTop_atTop.eventually
    (eventually_tail_ratio_le_closure_add (h_ident 0).aemeasurable_snd hRV hSout_bdd
      (show 0 < η / (8 * C) by positivity))
  have hev_in_u := tendsto_natCast_atTop_atTop.eventually
    (eventually_tail_ratio_le_closure_add (h_ident 0).aemeasurable_snd hRV hSin_bdd
      (show 0 < η / (8 * C) by positivity))
  have herr_sum := (((htrunc_fn hτ_pos le_rfl hJ).add hdouble).add hrem_τ).add hrem_δ
  rw [add_zero, add_zero, add_zero] at herr_sum
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((((eventually_ge_atTop 1).and
    (tendsto_natCast_atTop_atTop.eventually hRV.2.1)).and
    (hev_out_u.and hev_in_u)).and
    (herr_sum.eventually (gt_mem_nhds (show 0 < η / 2 by positivity))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨⟨hn1, hhn_pos⟩, ⟨hout_n, hin_n⟩⟩, herr_n⟩ := hN n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  let An : Set Ω := {ω | (∑ i ∈ J n, Y i ω) ∈ (n : ℝ) • Ψ}
  let Bn : Set Ω := ⋃ i ∈ J n, {ω | Y i ω ∈ (n : ℝ) • Ψ}
  have hAB_sub : An \ Bn ⊆
      {ω | (∀ i ∈ J n, ‖Y i ω‖ ≤ (n : ℝ) * τ) ∧ (n : ℝ) * (δ₀ / 2) < ‖∑ i ∈ J n, Y i ω‖} ∪
      (⋃ i ∈ J n, ⋃ j ∈ (J n).erase i, {ω | (n : ℝ) * τ < ‖Y i ω‖ ∧ (n : ℝ) * τ < ‖Y j ω‖}) ∪
      (⋃ i ∈ J n, {ω | (n : ℝ) * τ < ‖Y i ω‖ ∧ (n : ℝ) * ε < ‖∑ l ∈ (J n).erase i, Y l ω‖}) ∪
      (⋃ i ∈ J n, {ω | Y i ω ∈ (n : ℝ) • Sout}) := fun ω ⟨hA, hnotB⟩ ↦ by
    rcases sum_subset_three_bad_or_cthickening (Y := Y) (s := J n) (τ := τ) (ε := ε)
        hn_pos hΨ hA with h3 | hct
    · exact Or.inl h3
    · obtain ⟨i, hi, hict⟩ := Set.mem_iUnion₂.mp hct
      refine Or.inr (Set.mem_biUnion hi ?_)
      rw [smul_sdiff_set hn_pos]; exact ⟨hict, fun hiΨ ↦ hnotB (Set.mem_biUnion hi hiΨ)⟩
  have hBA_sub : Bn \ An ⊆
      (⋃ i ∈ J n, {ω | Y i ω ∈ (n : ℝ) • Sin}) ∪
      (⋃ i ∈ J n, {ω | (n : ℝ) * δ₀ < ‖Y i ω‖ ∧
        (n : ℝ) * ε < ‖∑ l ∈ (J n).erase i, Y l ω‖}) := fun ω ⟨hB, hnotA⟩ ↦ by
    obtain ⟨i, hi, hiΨ⟩ := Set.mem_iUnion₂.mp hB
    by_cases hi_in : Y i ω ∈ (n : ℝ) • innerCthickening ε Ψ
    · refine Or.inr (Set.mem_biUnion hi ⟨?_, ?_⟩)
      · obtain ⟨z, hz, hzy⟩ := hiΨ
        have hz_gt : δ₀ < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hΨ hz
        rw [← hzy, norm_smul, Real.norm_of_nonneg hn_pos.le]
        exact mul_lt_mul_of_pos_left hz_gt hn_pos
      · by_contra hle; push Not at hle
        rw [smul_innerCthickening hn_pos ε Ψ] at hi_in
        have hmem := add_mem_of_mem_innerCthickening hi_in hle
        rw [Finset.add_sum_erase (J n) (fun l ↦ Y l ω) hi] at hmem
        exact hnotA (show ω ∈ An from hmem)
    · refine Or.inl (Set.mem_biUnion hi ?_)
      rw [smul_sdiff_set hn_pos]; exact ⟨hiΨ, hi_in⟩
  have hP_Sout := (measureReal_biUnion_mem_smul_le h_ident (J n)
    (measurableSet_pos_smul (S := Sout) hn_pos
      ((Metric.isClosed_cthickening (δ := ε) (E := Ψ)).measurableSet.diff hΨ_meas))).trans
    (mul_le_mul_of_nonneg_right (hJ n hn1) measureReal_nonneg)
  have hP_Sin := (measureReal_biUnion_mem_smul_le h_ident (J n)
    (measurableSet_pos_smul (S := Sin) hn_pos
      (hΨ_meas.diff (isOpen_innerCthickening ε Ψ).measurableSet))).trans
    (mul_le_mul_of_nonneg_right (hJ n hn1) measureReal_nonneg)
  let p0 := P.real {ω | (n : ℝ) < ‖Y 0 ω‖}
  let p_tr := P.real {ω | (∀ i ∈ J n, ‖Y i ω‖ ≤ (n : ℝ) * τ) ∧
    (n : ℝ) * (δ₀ / 2) < ‖∑ i ∈ J n, Y i ω‖}
  let p_τ := P.real {ω | (n : ℝ) * τ < ‖Y 0 ω‖}
  let p_δ := P.real {ω | (n : ℝ) * δ₀ < ‖Y 0 ω‖}
  let p_rem := P.real {ω | (n : ℝ) * ε <
    ‖∑ l ∈ Finset.Ico (0 : ℤ) (((J n).card - 1 : ℕ) : ℤ), Y l ω‖}
  let p_out := P.real {ω | Y 0 ω ∈ (n : ℝ) • Sout}
  let p_in := P.real {ω | Y 0 ω ∈ (n : ℝ) • Sin}
  have hP_AB : P.real (An \ Bn) ≤
      p_tr + (C * (n : ℝ)) ^ 2 * p_τ ^ 2 + (C * (n : ℝ)) * p_τ * p_rem + C * (n : ℝ) * p_out := by
    refine ((measureReal_mono hAB_sub).trans (measureReal_union4_le _ _ _ _)).trans ?_
    have hcard_sq : (((J n).card : ℝ) ^ 2) ≤ (C * (n : ℝ)) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul (hJ n hn1) (hJ n hn1) (Nat.cast_nonneg _) (by positivity)
    have h2 := (measureReal_double_jump_le h_indep h_ident (J n) ((n : ℝ) * τ)).trans
      (mul_le_mul_of_nonneg_right hcard_sq (sq_nonneg _))
    have h3 := (measureReal_jump_and_remainder_le h_indep h_ident (J n) ((n : ℝ) * τ)
      ((n : ℝ) * ε)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hJ n hn1) measureReal_nonneg) measureReal_nonneg)
    dsimp only [p_tr, p_τ, p_rem, p_out]; linarith
  have hP_BA : P.real (Bn \ An) ≤ C * (n : ℝ) * p_in + (C * (n : ℝ)) * p_δ * p_rem := by
    refine ((measureReal_mono hBA_sub).trans (measureReal_union_le _ _)).trans ?_
    have h2 := (measureReal_jump_and_remainder_le h_indep h_ident (J n) ((n : ℝ) * δ₀)
      ((n : ℝ) * ε)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hJ n hn1) measureReal_nonneg) measureReal_nonneg)
    dsimp only [p_in, p_δ, p_rem]; linarith
  have htot : P.real (symmDiff An Bn) ≤
      (p_tr + (C * (n : ℝ)) ^ 2 * p_τ ^ 2 + (C * (n : ℝ)) * p_τ * p_rem +
        C * (n : ℝ) * p_out) +
      (C * (n : ℝ) * p_in + (C * (n : ℝ)) * p_δ * p_rem) :=
    (by rw [symmDiff_def]; exact measureReal_union_le (An \ Bn) (Bn \ An) :
      P.real (symmDiff An Bn) ≤ P.real (An \ Bn) + P.real (Bn \ An)).trans
      (add_le_add hP_AB hP_BA)
  have hdiv_tot := div_le_div_of_nonneg_right htot (mul_pos hn_pos hhn_pos).le
  have hterm1 : p_tr / ((n : ℝ) * p0) ≤ p_tr / p0 :=
    div_le_div_of_nonneg_left measureReal_nonneg hhn_pos (le_mul_of_one_le_left hhn_pos.le hn_ge1)
  have hp0_ne : p0 ≠ 0 := hhn_pos.ne'
  have halg : ((p_tr + (C * (n : ℝ)) ^ 2 * p_τ ^ 2 + (C * (n : ℝ)) * p_τ * p_rem +
        C * (n : ℝ) * p_out) + (C * (n : ℝ) * p_in + (C * (n : ℝ)) * p_δ * p_rem)) /
      ((n : ℝ) * p0) =
      p_tr / ((n : ℝ) * p0) + C ^ 2 * ((n : ℝ) * p_τ ^ 2 / p0) +
      C * (p_τ * p_rem / p0) + C * (p_δ * p_rem / p0) +
      C * (p_out / p0) + C * (p_in / p0) := by
    field_simp [hn_pos.ne', hp0_ne]; ring
  rw [halg] at hdiv_tot
  have hC_out : C * (p_out / p0) < η / 4 := by
    have hlt : p_out / p0 < η / (8 * C) + η / (8 * C) := by
      dsimp only [p_out, p0]; linarith [hout_n, hSout_cl, hε_out]
    calc C * (p_out / p0) < C * (η / (8 * C) + η / (8 * C)) := mul_lt_mul_of_pos_left hlt hC
      _ = η / 4 := by field_simp [hC.ne']; ring
  have hC_in : C * (p_in / p0) < η / 4 := by
    have hlt : p_in / p0 < η / (8 * C) + η / (8 * C) := by
      dsimp only [p_in, p0]; linarith [hin_n, hSin_cl, hε_in]
    calc C * (p_in / p0) < C * (η / (8 * C) + η / (8 * C)) := mul_lt_mul_of_pos_left hlt hC
      _ = η / 4 := by field_simp [hC.ne']; ring
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg measureReal_nonneg (mul_pos hn_pos hhn_pos).le)]
  change P.real (symmDiff An Bn) / ((n : ℝ) * p0) < η
  dsimp only [p_tr, p_τ, p_δ, p_rem, p0] at hdiv_tot hterm1; linarith

end SingleBigJump

/-! ### 3. Concrete non-degenerate symmetric Pareto product-measure witness -/

section Witness

/-- Concrete non-degenerate witness: on the infinite product probability space
`Measure.infinitePi (fun _ : ℤ ↦ symmetricParetoProbMeasure)`, the coordinatewise symmetric
Pareto random vectors `fun i ω ↦ symmetricParetoVec d α (ω i)` ($\alpha > 1$, $d \ge 1$) are
i.i.d., centered, and multivariate regularly varying of index $\alpha$, and satisfy both the
single-big-jump random-walk limit and the catastrophe symmetric-difference limit on
$\Gamma = \{y \in \mathbb{R}^d : \|y\| > 1\}$. -/
theorem exists_singleBigJump_pareto_witness (d : ℕ) [NeZero d] {α : ℝ} (hα : 1 < α) :
    let P : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ symmetricParetoProbMeasure)
    let Y : ℤ → (ℤ → ℝ) → EuclideanSpace ℝ (Fin d) :=
      fun i ω ↦ symmetricParetoVec d α (ω i)
    let Γ : Set (EuclideanSpace ℝ (Fin d)) := {y | 1 < ‖y‖}
    IsProbabilityMeasure P ∧ iIndepFun Y P ∧ (∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P) ∧
      ∫ ω, Y 0 ω ∂P = 0 ∧
      IsVaguelyRegularlyVarying (Y 0) P (symmetricParetoTailMeasure d α) α ∧
      Tendsto (fun n : ℕ ↦
        P.real {ω | (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), Y i ω) ∈ (n : ℝ) • Γ} /
          ((n : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖})) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ P.real (symmDiff
          {ω | (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), Y i ω) ∈ (n : ℝ) • Γ}
          (⋃ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), {ω | Y i ω ∈ (n : ℝ) • Γ})) /
        ((n : ℝ) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖})) atTop (𝓝 0) := by
  let P : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ symmetricParetoProbMeasure)
  let Y : ℤ → (ℤ → ℝ) → EuclideanSpace ℝ (Fin d) := fun i ω ↦ symmetricParetoVec d α (ω i)
  let Γ : Set (EuclideanSpace ℝ (Fin d)) := {y | 1 < ‖y‖}
  have hZ_aem : AEMeasurable (symmetricParetoVec d α) symmetricParetoProbMeasure :=
    (integral_symmetricParetoVec_eq_zero (d := d) hα).1.aemeasurable
  have hmap_eval : ∀ i : ℤ, Measure.map (fun ω : ℤ → ℝ ↦ ω i) P = symmetricParetoProbMeasure :=
    fun i ↦ Measure.infinitePi_map_eval (fun _ : ℤ ↦ symmetricParetoProbMeasure) i
  have hind0 : iIndepFun (fun (i : ℤ) (ω : ℤ → ℝ) ↦ ω i) P :=
    iIndepFun_infinitePi fun _ : ℤ ↦ measurable_id
  have hind : iIndepFun Y P := hind0.comp₀ (fun _ ↦ symmetricParetoVec d α)
    (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (fun i ↦ by rw [hmap_eval i]; exact hZ_aem)
  have hid_base : ∀ i : ℤ,
      IdentDistrib (Y i) (symmetricParetoVec d α) P symmetricParetoProbMeasure := fun i ↦ by
    have heval : IdentDistrib (fun ω : ℤ → ℝ ↦ ω i) id P symmetricParetoProbMeasure :=
      ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, by
        rw [hmap_eval i, Measure.map_id]⟩
    exact heval.comp_of_aemeasurable (by rw [hmap_eval i]; exact hZ_aem)
  have h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P :=
    fun i ↦ (hid_base i).trans (hid_base 0).symm
  have hmean0 : ∫ ω, Y 0 ω ∂P = 0 :=
    (hid_base 0).integral_eq.trans (integral_symmetricParetoVec_eq_zero (d := d) hα).2
  have hRV : IsVaguelyRegularlyVarying (Y 0) P (symmetricParetoTailMeasure d α) α :=
    (hid_base 0).symm.isVaguelyRegularlyVarying
      (isVaguelyRegularlyVarying_symmetricParetoVec (zero_lt_one.trans hα))
  have hΓ_meas : MeasurableSet Γ := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ :=
    ⟨1 / 2, by positivity, fun y (hy : 1 < ‖y‖) hyb ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right] at hyb; linarith⟩
  have hΓ_front : tailMeasureEuclidean (symmetricParetoTailMeasure d α) (frontier Γ) = 0 := by
    refine measure_mono_null (fun y ⟨hy_cl, hy_int⟩ ↦ ?_)
      (hRV.1.tailMeasureEuclidean_sphere_eq_zero zero_lt_one)
    have hge : 1 ≤ ‖y‖ := closure_minimal (fun _ (hz : _ ∈ Γ) ↦ by
      simp only [Γ, Set.mem_ofPred_eq] at hz; exact hz.le)
      (isClosed_le continuous_const continuous_norm) hy_cl
    have hle : ‖y‖ ≤ 1 := not_lt.mp fun hgt ↦ hy_int <| by
      have ho : IsOpen Γ := isOpen_lt continuous_const continuous_norm; rwa [ho.interior_eq]
    exact le_antisymm hle hge
  have hΓ_val : (tailMeasureEuclidean (symmetricParetoTailMeasure d α)).real Γ = 1 := by
    simpa using hRV.tailMeasureEuclidean_real_norm_gt (h_ident 0).aemeasurable_snd zero_lt_one
  have hlim1 := hRV.tendsto_partialSum_tail_ratio hind h_ident hmean0 hα hΓ_bdd hΓ_front
  rw [hΓ_val] at hlim1
  have hlim2 := hRV.tendsto_symmDiff_finset_sum_mem_smul_div_norm_tail hind h_ident hmean0 hα
    zero_lt_one (J := fun n : ℕ ↦ Finset.Ico (0 : ℤ) (n : ℤ)) ico_zero_nat_props.2
    hΓ_meas hΓ_bdd hΓ_front
  exact ⟨inferInstance, hind, h_ident, hmean0, hRV, hlim1, hlim2⟩

end Witness

end ProbabilityTheory
