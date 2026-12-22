module

public import PaperLib.Combinatorics.Hypergraph.HypergraphonSymmetricBits

import PaperLib.Combinatorics.HypergraphRegularity.DistributionalCoding
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration

/-!
# Symmetric Coordinate Quantile Representation on Loeb Spaces

This module proves the symmetric conditional quantile coupling step
`exists_symm_quantile_step` on the Loeb ultraproduct space `LoebSpace n s` (`1 ≤ s`,
`n m → ∞`), coupling an `Equiv.Perm (Fin s)`-invariant top-level random variable `Y_s` with a
`SymmBitFamily n s` uniform variable independent of `loebLower n s (FullIdx s)` via a jointly
Borel-measurable conditional quantile map `q_s : (subIdx (FullIdx s) → ℝ) → ℝ → ℝ`.

## Main declarations

* `UniformHypergraphon.exists_symm_quantile_step`

## References

* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.UniformHypergraph
open scoped Topology ENNReal NNReal

namespace UniformHypergraphon

open PaperLib.UniformHypergraphon

section SymmQuantileStep

private def permSetoid (n : ℕ → ℕ) (s : ℕ) : Setoid (LoebSpace n s) where
  r x y := ∃ σ : Equiv.Perm (Fin s), permLoeb σ x = y
  iseqv :=
    { refl := fun _ ↦ ⟨Equiv.refl (Fin s), permLoeb_refl _⟩
      symm := fun ⟨σ, h⟩ ↦ ⟨σ⁻¹, by
        rw [← h, ← permLoeb_mul, mul_inv_cancel]; exact permLoeb_refl _⟩
      trans := fun ⟨σ, h1⟩ ⟨τ, h2⟩ ↦ ⟨σ * τ, by
        rw [permLoeb_mul, h1, h2]⟩ }

private def permQOrb (n : ℕ → ℕ) (s : ℕ) : Type := Quotient (permSetoid n s)

@[instance_reducible]
private noncomputable def permQOrbSubSpace (n : ℕ → ℕ) (s : ℕ) :
    MeasurableSpace (permQOrb n s) :=
  MeasurableSpace.map (Quotient.mk (permSetoid n s)) (loebSub n s (FullIdx s))

attribute [local instance] permQOrbSubSpace

@[instance_reducible]
private noncomputable def permQOrbLowerSpace (n : ℕ → ℕ) (s : ℕ) :
    MeasurableSpace (permQOrb n s) :=
  MeasurableSpace.map (Quotient.mk (permSetoid n s)) (loebLower n s (FullIdx s))

@[instance_reducible]
private noncomputable def permQOrbFBarSpace {n : ℕ → ℕ} {s : ℕ}
    (F_bar_q : ℚ → permQOrb n s → ℝ) : MeasurableSpace (permQOrb n s) :=
  ⨆ q : ℚ, MeasurableSpace.comap (F_bar_q q) inferInstance

private def permQOrbLift {n : ℕ → ℕ} {s : ℕ} (f : LoebSpace n s → ℝ)
    (hf : ∀ (σ : Equiv.Perm (Fin s)) (x : LoebSpace n s), f (permLoeb σ x) = f x) :
    permQOrb n s → ℝ :=
  Quotient.lift f fun x _y ⟨σ, hσ⟩ ↦ (hf σ x).symm.trans (congrArg f hσ)

private def actSubFull {s : ℕ} (σ : Equiv.Perm (Fin s))
    (c : subIdx (r := s) (FullIdx s)) : subIdx (r := s) (FullIdx s) :=
  let T' : Finset (Fin s) := mapEmb σ.toEmbedding c.val.val
  have hT'_ne : T'.Nonempty := (Finset.map_nonempty).mpr c.val.property.1
  have hT'_lt : #T' < s := by
    rw [card_mapEmb]
    have hlt := Finset.card_lt_card (Finset.mem_filter.mp c.property).2
    rw [card_fullIdx] at hlt
    exact hlt
  have hT'_ssub : T' ⊂ FullIdx s :=
    (Finset.ssubset_iff_subset_ne).mpr ⟨Finset.subset_univ _, fun heq ↦ by
      rw [heq, card_fullIdx s] at hT'_lt; exact lt_irrefl _ hT'_lt⟩
  ⟨⟨T', hT'_ne, hT'_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'_ssub⟩⟩

private lemma exists_quotient_quantile_coupling {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {s : ℕ}
    (Y_s W_s : LoebSpace n s → ℝ) (F_q : ℚ → LoebSpace n s → ℝ)
    (hY_meas : Measurable[loebSub n s (FullIdx s)] Y_s)
    (hY_bdd : ∀ x, Y_s x ∈ Set.Icc (0 : ℝ) 1)
    (hY_perm : ∀ (σ : Equiv.Perm (Fin s)) (x : LoebSpace n s), Y_s (permLoeb σ x) = Y_s x)
    (hWs_meas : Measurable[loebSub n s (FullIdx s)] W_s)
    (hWs_perm : ∀ (σ : Equiv.Perm (Fin s)) (x : LoebSpace n s), W_s (permLoeb σ x) = W_s x)
    (hWs_dist : (loebMeasure n hn s).map W_s = unitIntervalMeasure)
    (hWs_indep : Indep (MeasurableSpace.comap W_s inferInstance)
      (loebLower n s (FullIdx s) ⊔ MeasurableSpace.comap Y_s inferInstance)
      (loebMeasure n hn s))
    (hFq_Icc : ∀ (q : ℚ) (x : LoebSpace n s), F_q q x ∈ Set.Icc (0 : ℝ) 1)
    (hFq_lower : ∀ q : ℚ, Measurable[loebLower n s (FullIdx s)] (F_q q))
    (hFq_perm : ∀ (q : ℚ) (σ : Equiv.Perm (Fin s)) (x : LoebSpace n s),
      F_q q (permLoeb σ x) = F_q q x)
    (hFq_ce : ∀ q : ℚ,
      F_q q =ᵐ[loebMeasure n hn s]
        (loebMeasure n hn s)[(Y_s ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n s → ℝ) |
          loebLower n s (FullIdx s)]) :
    ∃ (U_s : LoebSpace n s → ℝ) (Q_bar : permQOrb n s → ℝ → ℝ),
      Measurable[loebSub n s (FullIdx s)] U_s ∧
      (∀ x, U_s x ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ (σ : Equiv.Perm (Fin s)) (x : LoebSpace n s), U_s (permLoeb σ x) = U_s x) ∧
      (loebMeasure n hn s).map U_s = unitIntervalMeasure ∧
      Indep (MeasurableSpace.comap U_s inferInstance)
        (loebLower n s (FullIdx s)) (loebMeasure n hn s) ∧
      @Measurable _ _
        (@MeasurableSpace.prod _ _
          (permQOrbFBarSpace (fun q ↦ permQOrbLift (F_q q) (hFq_perm q)))
          inferInstance) _ (Function.uncurry Q_bar) ∧
      Y_s =ᵐ[loebMeasure n hn s] fun x ↦ Q_bar (Quotient.mk (permSetoid n s) x) (U_s x) := by
  classical
  let μs := loebMeasure n hn s
  let P := Equiv.Perm (Fin s)
  have hY_amb : Measurable Y_s := hY_meas.mono (loebSub_le n s _) le_rfl
  let π : LoebSpace n s → permQOrb n s := Quotient.mk (permSetoid n s)
  let μQ : @Measure (permQOrb n s) (permQOrbSubSpace n s) := μs.map π
  have hπ_meas_sub : Measurable[loebSub n s (FullIdx s), permQOrbSubSpace n s] π :=
    Measurable.of_le_map le_rfl
  have hπ_meas : Measurable π := hπ_meas_sub.mono (loebSub_le n s _) le_rfl
  have : IsProbabilityMeasure μQ := by
    constructor
    dsimp only [μQ]
    rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  let Y_bar : permQOrb n s → ℝ := permQOrbLift Y_s hY_perm
  let W_bar : permQOrb n s → ℝ := permQOrbLift W_s hWs_perm
  let F_bar_q : ℚ → permQOrb n s → ℝ := fun q ↦ permQOrbLift (F_q q) (hFq_perm q)
  have hY_bar_meas : Measurable[permQOrbSubSpace n s] Y_bar := by
    change Measurable[MeasurableSpace.map π (loebSub n s (FullIdx s))] Y_bar
    rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp]
    exact MeasurableSpace.comap_le_iff_le_map.mp hY_meas.comap_le
  have hY_bar_bdd : ∀ z, Y_bar z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z; exact hY_bdd x
  have hW_bar_meas : Measurable[permQOrbSubSpace n s] W_bar := by
    change Measurable[MeasurableSpace.map π (loebSub n s (FullIdx s))] W_bar
    rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp]
    exact MeasurableSpace.comap_le_iff_le_map.mp hWs_meas.comap_le
  have hℳℬ : permQOrbFBarSpace F_bar_q ≤ permQOrbLowerSpace n s := by
    refine iSup_le fun q ↦ ?_
    change MeasurableSpace.comap (F_bar_q q) inferInstance ≤
      MeasurableSpace.map π (loebLower n s (FullIdx s))
    rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp]
    exact MeasurableSpace.comap_le_iff_le_map.mp (hFq_lower q).comap_le
  have hℬℒ : permQOrbLowerSpace n s ≤ permQOrbSubSpace n s :=
    MeasurableSpace.map_mono (loebLower_le_loebSub n s _)
  have hFq_bar_lower : ∀ q : ℚ, Measurable[permQOrbLowerSpace n s] (F_bar_q q) := fun q ↦
    Measurable.of_comap_le
      ((le_iSup (fun r : ℚ ↦ MeasurableSpace.comap (F_bar_q r) inferInstance) q).trans hℳℬ)
  have hW_bar_amb : Measurable W_bar := hW_bar_meas
  have hW_bar_dist : μQ.map W_bar = unitIntervalMeasure := by
    dsimp only [μQ]
    rw [Measure.map_map hW_bar_amb hπ_meas]; exact hWs_dist
  have hW_bar_indep : Indep (MeasurableSpace.comap W_bar inferInstance)
      (permQOrbLowerSpace n s ⊔ MeasurableSpace.comap Y_bar inferInstance) μQ := by
    refine IndepSets.indep
      (m1 := MeasurableSpace.comap W_bar inferInstance)
      (m2 := permQOrbLowerSpace n s ⊔ MeasurableSpace.comap Y_bar inferInstance)
      hW_bar_meas.comap_le (sup_le hℬℒ hY_bar_meas.comap_le)
      (@MeasurableSpace.isPiSystem_measurableSet (permQOrb n s)
        (MeasurableSpace.comap W_bar inferInstance))
      (@MeasurableSpace.isPiSystem_measurableSet (permQOrb n s)
        (permQOrbLowerSpace n s ⊔ MeasurableSpace.comap Y_bar inferInstance))
      (@MeasurableSpace.generateFrom_measurableSet _
        (MeasurableSpace.comap W_bar inferInstance)).symm
      (@MeasurableSpace.generateFrom_measurableSet _
        (permQOrbLowerSpace n s ⊔ MeasurableSpace.comap Y_bar inferInstance)).symm ?_
    rw [IndepSets_iff]
    rintro _ A ⟨B, hB, rfl⟩ hA
    have hpre_A : MeasurableSet[loebLower n s (FullIdx s) ⊔ MeasurableSpace.comap Y_s inferInstance]
        (π ⁻¹' A) := by
      have hm_π : Measurable[loebLower n s (FullIdx s) ⊔ MeasurableSpace.comap Y_s inferInstance,
          permQOrbLowerSpace n s ⊔ MeasurableSpace.comap Y_bar inferInstance] π := by
        rw [measurable_iff_comap_le, MeasurableSpace.comap_sup]
        unfold permQOrbLowerSpace
        refine sup_le ((MeasurableSpace.comap_le_iff_le_map.mpr le_rfl).trans le_sup_left) ?_
        have hcompY : Y_bar ∘ π = Y_s := rfl
        rw [MeasurableSpace.comap_comp, hcompY]
        exact le_sup_right
      exact hm_π hA
    have hWB_mQ : MeasurableSet (W_bar ⁻¹' B) := hW_bar_meas hB
    have hA_mQ : MeasurableSet A := (sup_le hℬℒ hY_bar_meas.comap_le) _ hA
    rw [Measure.map_apply hπ_meas (hWB_mQ.inter hA_mQ),
      Measure.map_apply hπ_meas hA_mQ,
      Measure.map_apply hπ_meas hWB_mQ, Set.preimage_inter]
    have hcomm : μs (π ⁻¹' (W_bar ⁻¹' B) ∩ π ⁻¹' A) = μs (W_s ⁻¹' B ∩ π ⁻¹' A) := rfl
    rw [hcomm, (Indep_iff _ _ μs).mp hWs_indep (W_s ⁻¹' B) (π ⁻¹' A) ⟨B, hB, rfl⟩ hpre_A]
    rfl
  have hCDF_Q : ∀ q : ℚ, ∃ F₀ : permQOrb n s → ℝ, Measurable[permQOrbFBarSpace F_bar_q] F₀ ∧
      F₀ =ᵐ[μQ] μQ[(Y_bar ⁻¹' Set.Iic (q : ℝ)).indicator (1 : permQOrb n s → ℝ) |
        permQOrbLowerSpace n s] := by
    intro q
    refine ⟨F_bar_q q, ?_, ?_⟩
    · unfold permQOrbFBarSpace
      exact Measurable.of_comap_le
        (le_iSup (fun r : ℚ ↦ MeasurableSpace.comap (F_bar_q r) inferInstance) q)
    refine ae_eq_condExp_of_forall_setIntegral_eq hℬℒ
      ((integrable_const (1 : ℝ)).indicator (hY_bar_meas measurableSet_Iic))
      (fun A _ _ ↦ (Integrable.of_bound
        ((hFq_bar_lower q).mono hℬℒ le_rfl).aestronglyMeasurable
        1 (Eventually.of_forall fun z ↦ by
          obtain ⟨x, rfl⟩ := Quotient.exists_rep z
          have h1 : F_bar_q q (π x) = F_q q x := rfl
          rw [h1, Real.norm_eq_abs, abs_of_nonneg (hFq_Icc q x).1]
          exact (hFq_Icc q x).2)).integrableOn)
      (fun A hA_B _ ↦ ?_) (hFq_bar_lower q).aestronglyMeasurable
    have hA_mQ : MeasurableSet[permQOrbSubSpace n s] A := hℬℒ A hA_B
    have hpre_low : MeasurableSet[loebLower n s (FullIdx s)] (π ⁻¹' A) := hA_B
    have hpre_amb : MeasurableSet (π ⁻¹' A) := loebLower_le n s _ _ hpre_low
    have hint1 : ∫ z in A,
          (Y_bar ⁻¹' Set.Iic (q : ℝ)).indicator (1 : permQOrb n s → ℝ) z ∂μQ =
        ∫ x in π ⁻¹' A, (Y_s ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n s → ℝ) x ∂μs := by
      have hY_bar_aesm : AEStronglyMeasurable
          (A.indicator ((Y_bar ⁻¹' Set.Iic (q : ℝ)).indicator (1 : permQOrb n s → ℝ))) μQ :=
        ((measurable_const.indicator
          (hY_bar_meas measurableSet_Iic)).indicator hA_mQ).aestronglyMeasurable
      rw [← integral_indicator hA_mQ, ← integral_indicator hpre_amb]
      conv_lhs => dsimp only [μQ]
      rw [integral_map hπ_meas.aemeasurable hY_bar_aesm]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hY_eq : Y_bar (π x) = Y_s x := rfl
      by_cases hx : π x ∈ A <;> by_cases hy : Y_s x ≤ (q : ℝ) <;> simp [hx, hy, hY_eq]
    have hint2 : ∫ z in A, F_bar_q q z ∂μQ = ∫ x in π ⁻¹' A, F_q q x ∂μs := by
      rw [← integral_indicator hA_mQ, ← integral_indicator hpre_amb]
      conv_lhs => dsimp only [μQ]
      rw [integral_map hπ_meas.aemeasurable
        (((hFq_bar_lower q).mono hℬℒ le_rfl).indicator hA_mQ).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hF_eq : F_bar_q q (π x) = F_q q x := rfl
      by_cases hx : π x ∈ A <;> simp [hx, hF_eq]
    have hce_eq : ∫ x in π ⁻¹' A,
          μs[(Y_s ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n s → ℝ) |
            loebLower n s (FullIdx s)] x ∂μs =
        ∫ x in π ⁻¹' A, (Y_s ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n s → ℝ) x ∂μs :=
      setIntegral_condExp (loebLower_le n s _)
        ((integrable_const (1 : ℝ)).indicator (hY_amb measurableSet_Iic)) hpre_low
    rw [hint1, hint2, ← hce_eq]
    exact setIntegral_congr_ae hpre_amb ((hFq_ce q).mono fun x hx _ ↦ hx)
  obtain ⟨U_bar, Q_bar, hU_bar_meas, hU_bar_dist, hU_bar_indep, hQ_bar_meas, hY_bar_eq⟩ :=
    exists_distributional_transform hℳℬ hℬℒ le_rfl hY_bar_meas hY_bar_bdd hW_bar_meas
      hW_bar_dist hW_bar_indep hCDF_Q
  let U_raw : LoebSpace n s → ℝ := U_bar ∘ π
  have hUraw_meas : Measurable[loebSub n s (FullIdx s)] U_raw := hU_bar_meas.comp hπ_meas_sub
  have hUraw_amb : Measurable U_raw := hUraw_meas.mono (loebSub_le n s _) le_rfl
  have hUraw_dist : μs.map U_raw = unitIntervalMeasure := by
    dsimp only [U_raw]; rw [← Measure.map_map hU_bar_meas hπ_meas]; exact hU_bar_dist
  have hUraw_ico : ∀ᵐ x ∂μs, U_raw x ∈ Set.Ico (0 : ℝ) 1 := by
    rw [ae_iff]
    have hpre : {x | ¬ U_raw x ∈ Set.Ico (0 : ℝ) 1} = U_raw ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply hUraw_amb measurableSet_Ico.compl, hUraw_dist,
      unitIntervalMeasure_Ico_compl]
  let U_s : LoebSpace n s → ℝ := fun x ↦ if U_raw x ∈ Set.Ico (0 : ℝ) 1 then U_raw x else 0
  have hUs_meas : Measurable[loebSub n s (FullIdx s)] U_s :=
    hUraw_meas.ite (hUraw_meas measurableSet_Ico) measurable_const
  have hUs_amb : Measurable U_s := hUs_meas.mono (loebSub_le n s _) le_rfl
  have hUs_ico : ∀ x, U_s x ∈ Set.Ico (0 : ℝ) 1 := fun x ↦ by
    dsimp only [U_s]; split_ifs with h
    · exact h
    · simp
  have hUs_perm : ∀ (σ : P) (x : LoebSpace n s), U_s (permLoeb σ x) = U_s x := fun σ x ↦ by
    have hπ_eq : π (permLoeb σ x) = π x :=
      Quotient.sound ⟨σ⁻¹, by rw [← permLoeb_mul, mul_inv_cancel]; exact permLoeb_refl x⟩
    simp [U_s, U_raw, hπ_eq]
  have hUs_ae_raw : U_s =ᵐ[μs] U_raw := by
    filter_upwards [hUraw_ico] with x hx
    dsimp only [U_s]; split_ifs; rfl
  have hUs_dist : μs.map U_s = unitIntervalMeasure := by
    dsimp only [μs]; rw [Measure.map_congr hUs_ae_raw]; exact hUraw_dist
  have hUs_indep : Indep (MeasurableSpace.comap U_s inferInstance)
      (loebLower n s (FullIdx s)) μs := by
    refine IndepSets.indep
      (m1 := MeasurableSpace.comap U_s inferInstance) (m2 := loebLower n s (FullIdx s))
      hUs_amb.comap_le (loebLower_le n s _)
      (@MeasurableSpace.isPiSystem_measurableSet (LoebSpace n s)
        (MeasurableSpace.comap U_s inferInstance))
      (@MeasurableSpace.isPiSystem_measurableSet (LoebSpace n s) (loebLower n s (FullIdx s)))
      (@MeasurableSpace.generateFrom_measurableSet _ (MeasurableSpace.comap U_s inferInstance)).symm
      (@MeasurableSpace.generateFrom_measurableSet _ (loebLower n s (FullIdx s))).symm ?_
    rw [IndepSets_iff]
    rintro _ E ⟨B, hB, rfl⟩ hE_low
    have hE_amb : MeasurableSet E := loebLower_le n s _ E hE_low
    let φ_E : LoebSpace n s → ℝ := fun x ↦
      (∑ σ : P, (permLoeb σ ⁻¹' E).indicator (1 : LoebSpace n s → ℝ) x) / (Fintype.card P : ℝ)
    have hφE_lower : Measurable[loebLower n s (FullIdx s)] φ_E := by
      refine (Finset.measurable_sum Finset.univ fun σ _ ↦ ?_).div_const _
      exact measurable_const.indicator
        ((Measurable.of_comap_le (loebLower_comap_permLoeb σ).le) hE_low)
    have hφE_perm : ∀ (τ : P) (x : LoebSpace n s), φ_E (permLoeb τ x) = φ_E x := by
      intro τ x; dsimp only [φ_E]; congr 1
      have hterm : ∀ σ : P,
          (permLoeb σ ⁻¹' E).indicator (1 : LoebSpace n s → ℝ) (permLoeb τ x) =
            (permLoeb (τ * σ) ⁻¹' E).indicator (1 : LoebSpace n s → ℝ) x := fun σ ↦ by
        by_cases hx : permLoeb (τ * σ) x ∈ E
        · have hx' : permLoeb τ x ∈ permLoeb σ ⁻¹' E := by
            rw [Set.mem_preimage, ← permLoeb_mul]; exact hx
          simp [hx, hx']
        · have hx' : permLoeb τ x ∉ permLoeb σ ⁻¹' E := by
            rw [Set.mem_preimage, ← permLoeb_mul]; exact hx
          simp [hx, hx']
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.mulLeft τ)
        (fun ρ : P ↦ (permLoeb ρ ⁻¹' E).indicator (1 : LoebSpace n s → ℝ) x)
    let phi_bar_E : permQOrb n s → ℝ := permQOrbLift φ_E hφE_perm
    have hphi_bar_BQ : Measurable[permQOrbLowerSpace n s] phi_bar_E := by
      change Measurable[MeasurableSpace.map π (loebLower n s (FullIdx s))] phi_bar_E
      rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map,
        MeasurableSpace.map_comp]
      exact MeasurableSpace.comap_le_iff_le_map.mp hφE_lower.comap_le
    have hphi_bar_bdd : ∀ z, |phi_bar_E z| ≤ 1 := fun z ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      have hcard_pos : (0 : ℝ) < (Fintype.card P : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := P)
      have h0 : 0 ≤ φ_E x := div_nonneg (Finset.sum_nonneg fun σ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) hcard_pos.le
      have h1 : φ_E x ≤ 1 := by
        rw [div_le_one hcard_pos]
        calc ∑ σ : P, (permLoeb σ ⁻¹' E).indicator (1 : LoebSpace n s → ℝ) x
            ≤ ∑ _ : P, (1 : ℝ) := Finset.sum_le_sum fun σ _ ↦
              Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
          _ = (Fintype.card P : ℝ) := by simp
      have heq : phi_bar_E (π x) = φ_E x := rfl
      rw [heq, abs_of_nonneg h0]; exact h1
    have hind_Q : ∫ z in U_bar ⁻¹' B, phi_bar_E z ∂μQ =
        μQ.real (U_bar ⁻¹' B) * ∫ z, phi_bar_E z ∂μQ := by
      have hU_ind_meas : Measurable[MeasurableSpace.comap U_bar inferInstance]
          (fun z ↦ (U_bar ⁻¹' B).indicator (1 : permQOrb n s → ℝ) z) :=
        measurable_const.indicator (Measurable.of_comap_le le_rfl hB)
      have hind_fn :
          IndepFun (fun z ↦ (U_bar ⁻¹' B).indicator (1 : permQOrb n s → ℝ) z) phi_bar_E μQ :=
        (Indep_iff _ _ μQ).mpr fun t1 t2 ht1 ht2 ↦
          (Indep_iff _ _ μQ).mp hU_bar_indep t1 t2
            (hU_ind_meas.comap_le _ ht1) (hphi_bar_BQ.comap_le _ ht2)
      have hInt_ind : Integrable ((U_bar ⁻¹' B).indicator (1 : permQOrb n s → ℝ)) μQ :=
        (integrable_const (1 : ℝ)).indicator (hU_bar_meas hB)
      have hInt_φ : Integrable phi_bar_E μQ :=
        Integrable.of_bound (hphi_bar_BQ.mono hℬℒ le_rfl).aestronglyMeasurable 1
          (Eventually.of_forall hphi_bar_bdd)
      have hmul_int := hind_fn.integral_fun_mul_eq_mul_integral
        hInt_ind.aestronglyMeasurable hInt_φ.aestronglyMeasurable
      have h1 : ∫ z, (U_bar ⁻¹' B).indicator (1 : permQOrb n s → ℝ) z * phi_bar_E z ∂μQ =
          ∫ z in U_bar ⁻¹' B, phi_bar_E z ∂μQ := by
        rw [← integral_indicator (hU_bar_meas hB)]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ U_bar ⁻¹' B <;> simp [hz]
      have h2 : ∫ z, (U_bar ⁻¹' B).indicator (1 : permQOrb n s → ℝ) z ∂μQ =
          μQ.real (U_bar ⁻¹' B) := by
        rw [integral_indicator (hU_bar_meas hB)]
        simp only [Pi.one_apply]
        rw [setIntegral_const, smul_eq_mul, mul_one]
      rw [h1, h2] at hmul_int; exact hmul_int
    have hpull_lhs : ∫ z in U_bar ⁻¹' B, phi_bar_E z ∂μQ = ∫ x in U_raw ⁻¹' B, φ_E x ∂μs := by
      have hB_pre : MeasurableSet (U_bar ⁻¹' B) := hU_bar_meas hB
      rw [← integral_indicator hB_pre, ← integral_indicator (hUraw_amb hB)]
      conv_lhs => dsimp only [μQ]
      rw [integral_map hπ_meas.aemeasurable
        ((hphi_bar_BQ.mono hℬℒ le_rfl).indicator hB_pre).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hphi_eq : phi_bar_E (π x) = φ_E x := rfl
      by_cases hx : U_bar (π x) ∈ B <;> simp [hx, U_raw, hphi_eq]
    have hpull_rhs : μQ.real (U_bar ⁻¹' B) * ∫ z, phi_bar_E z ∂μQ =
        μs.real (U_raw ⁻¹' B) * ∫ x, φ_E x ∂μs := by
      have hB_pre : MeasurableSet (U_bar ⁻¹' B) := hU_bar_meas hB
      have hμQ_B : μQ.real (U_bar ⁻¹' B) = μs.real (U_raw ⁻¹' B) := by
        dsimp only [μQ]; rw [Measure.real_def, Measure.map_apply hπ_meas hB_pre]; rfl
      have hμQ_φ : ∫ z, phi_bar_E z ∂μQ = ∫ x, φ_E x ∂μs := by
        dsimp only [μQ]
        rw [integral_map hπ_meas.aemeasurable ((hphi_bar_BQ.mono hℬℒ le_rfl).aestronglyMeasurable)]
        rfl
      rw [hμQ_B, hμQ_φ]
    have havg_lhs : ∫ x in U_raw ⁻¹' B, φ_E x ∂μs = μs.real (U_raw ⁻¹' B ∩ E) := by
      dsimp only [φ_E]
      rw [integral_div, integral_finsetSum Finset.univ
        (f := fun σ x ↦ (permLoeb σ ⁻¹' E).indicator (1 : LoebSpace n s → ℝ) x) fun σ _ ↦
          ((integrable_const (1 : ℝ)).indicator
            ((measurable_permLoeb σ) hE_amb)).integrableOn]
      have hterm : ∀ σ : P,
          ∫ x in U_raw ⁻¹' B, (permLoeb σ ⁻¹' E).indicator (1 : LoebSpace n s → ℝ) x ∂μs =
            μs.real (U_raw ⁻¹' B ∩ E) := fun σ ↦ by
        rw [← integral_indicator (hUraw_amb hB)]
        have hmp : MeasurePreserving (permLoeb σ) μs μs := measurePreserving_permLoeb hn σ
        have hcomp : ∫ x, (U_raw ⁻¹' B ∩ E).indicator (1 : LoebSpace n s → ℝ) x ∂μs =
            ∫ x, (U_raw ⁻¹' B ∩ E).indicator (1 : LoebSpace n s → ℝ) (permLoeb σ x) ∂μs := by
          conv_lhs => rw [← hmp.map_eq]
          exact integral_map hmp.measurable.aemeasurable
            ((measurable_const.indicator ((hUraw_amb hB).inter hE_amb)).aestronglyMeasurable)
        have hfn_eq : (fun x ↦ (U_raw ⁻¹' B).indicator
            ((permLoeb σ ⁻¹' E).indicator (1 : LoebSpace n s → ℝ)) x) =
            fun x ↦ (U_raw ⁻¹' B ∩ E).indicator (1 : LoebSpace n s → ℝ) (permLoeb σ x) := by
          funext x
          have hU_eq : U_raw (permLoeb σ x) = U_raw x := by
            have : π (permLoeb σ x) = π x :=
              Quotient.sound ⟨σ⁻¹, by rw [← permLoeb_mul, mul_inv_cancel]; exact permLoeb_refl x⟩
            simp [U_raw, this]
          by_cases hxU : U_raw x ∈ B <;> by_cases hxE : permLoeb σ x ∈ E <;>
            simp [hxU, hxE, hU_eq]
        rw [hfn_eq, ← hcomp, integral_indicator ((hUraw_amb hB).inter hE_amb)]
        simp only [Pi.one_apply]
        rw [setIntegral_const, smul_eq_mul, mul_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpos : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := P)).ne'
      exact mul_div_cancel_left₀ _ hpos
    have havg_rhs : ∫ x, φ_E x ∂μs = μs.real E := by
      dsimp only [φ_E]
      rw [integral_div, integral_finsetSum Finset.univ
        (f := fun σ x ↦ (permLoeb σ ⁻¹' E).indicator (1 : LoebSpace n s → ℝ) x) fun σ _ ↦
          (integrable_const (1 : ℝ)).indicator ((measurable_permLoeb σ) hE_amb)]
      have hterm : ∀ σ : P,
          ∫ x, (permLoeb σ ⁻¹' E).indicator (1 : LoebSpace n s → ℝ) x ∂μs = μs.real E := fun σ ↦ by
        have hmp : MeasurePreserving (permLoeb σ) μs μs := measurePreserving_permLoeb hn σ
        rw [integral_indicator ((measurable_permLoeb σ) hE_amb)]
        simp only [Pi.one_apply]
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
          ← Measure.map_apply hmp.measurable hE_amb, hmp.map_eq, ← Measure.real_def]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpos : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := P)).ne'
      exact mul_div_cancel_left₀ _ hpos
    rw [hpull_lhs, hpull_rhs, havg_lhs, havg_rhs] at hind_Q
    have hsymm_u : U_s ⁻¹' B ∩ E =ᵐ[μs] U_raw ⁻¹' B ∩ E := by
      filter_upwards [hUs_ae_raw] with x hx; simp [hx]
    have hsymm_u0 : U_s ⁻¹' B =ᵐ[μs] U_raw ⁻¹' B := by
      filter_upwards [hUs_ae_raw] with x hx; simp [hx]
    have hreal_final : (μs (U_s ⁻¹' B ∩ E)).toReal = (μs (U_s ⁻¹' B) * μs E).toReal := by
      have hreal : μs.real (U_s ⁻¹' B ∩ E) = μs.real (U_s ⁻¹' B) * μs.real E := by
        rw [measureReal_congr hsymm_u, hind_Q, measureReal_congr hsymm_u0]
      simpa only [Measure.real_def, ENNReal.toReal_mul] using hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μs _)
      (ENNReal.mul_ne_top (measure_ne_top μs _) (measure_ne_top μs _))).mp hreal_final
  refine ⟨U_s, Q_bar, hUs_meas, hUs_ico, hUs_perm, hUs_dist, hUs_indep, hQ_bar_meas, ?_⟩
  have hY_pull : Y_s =ᵐ[μs] fun x ↦ Q_bar (π x) (U_raw x) :=
    (ae_map_iff hπ_meas.aemeasurable
      (measurableSet_eq_fun hY_bar_meas
        (hQ_bar_meas.comp (Measurable.prodMk
          (measurable_id.mono (hℳℬ.trans hℬℒ) le_rfl) hU_bar_meas)))).mp hY_bar_eq
  filter_upwards [hY_pull, hUs_ae_raw] with x hxY hxU
  rw [hxY, ← hxU]

/-- **Symmetric Conditional Quantile Coupling**: given symmetric code families `𝒞_top` at level
`s` and `𝒞_low` below `s`, together with Borel versions of the conditional CDF of `Y_s` given
`loebLower n s (FullIdx s)`, produces a symmetric bit family `β : SymmBitFamily n s` whose uniform
variable is independent of `loebLower n s (FullIdx s)` and a Borel quantile map `q_s` recovering
`Y_s` almost surely from the sub-coordinates and `β`. -/
lemma exists_symm_quantile_step {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {s : ℕ} (hs : 1 ≤ s)
    (𝒞_top : ℕ → ∀ m, Finset (FullTuple (n m) s))
    (h𝒞_top_symm : ∀ j, IsSymmTupleSet (𝒞_top j))
    (𝒞_low : ∀ r : ℕ, 1 ≤ r → r ≤ s - 1 → ℕ → ∀ m, Finset (FullTuple (n m) r))
    (h𝒞_low_symm : ∀ r hr1 hr2 j, IsSymmTupleSet (𝒞_low r hr1 hr2 j))
    (hCDF : ∀ q : ℚ, ∃ h_sq : (subIdx (r := s) (FullIdx s) → ℝ) → ℝ,
      Measurable h_sq ∧
      (loebMeasure n hn s)[(symmCodeRV 𝒞_top (FullIdx s) (card_fullIdx s) ⁻¹'
        Set.Iic (q : ℝ)).indicator (1 : LoebSpace n s → ℝ) | loebLower n s (FullIdx s)] =ᵐ[
        loebMeasure n hn s]
        fun x ↦ h_sq (fun c : subIdx (r := s) (FullIdx s) ↦
          symmCodeRV (𝒞_low #c.val.val (Finset.card_pos.mpr c.val.property.1)
            (by have := c.val.property.2; omega)) c.val.val rfl x)) :
    ∃ (β : SymmBitFamily n s) (q_s : (subIdx (r := s) (FullIdx s) → ℝ) → ℝ → ℝ),
      Measurable (Function.uncurry q_s) ∧
      (loebMeasure n hn s).map (β.toRV (card_fullIdx s)) = unitIntervalMeasure ∧
      Indep (MeasurableSpace.comap (β.toRV (card_fullIdx s)) inferInstance)
        (loebLower n s (FullIdx s)) (loebMeasure n hn s) ∧
      symmCodeRV 𝒞_top (FullIdx s) (card_fullIdx s) =ᵐ[loebMeasure n hn s]
        fun x ↦ q_s (fun c : subIdx (r := s) (FullIdx s) ↦
          symmCodeRV (𝒞_low #c.val.val (Finset.card_pos.mpr c.val.property.1)
            (by have := c.val.property.2; omega)) c.val.val rfl x) (β.toRV (card_fullIdx s) x) := by
  classical
  let μs := loebMeasure n hn s
  let P := Equiv.Perm (Fin s)
  let Y_s : LoebSpace n s → ℝ := symmCodeRV 𝒞_top (FullIdx s) (card_fullIdx s)
  let X_s : LoebSpace n s → (subIdx (r := s) (FullIdx s) → ℝ) := fun x c ↦
    symmCodeRV (𝒞_low #c.val.val (Finset.card_pos.mpr c.val.property.1)
      (by have := c.val.property.2; omega)) c.val.val rfl x
  have hY_meas : Measurable[loebSub n s (FullIdx s)] Y_s :=
    measurable_symmCodeRV 𝒞_top (FullIdx s) (card_fullIdx s)
  have hY_amb : Measurable Y_s := hY_meas.mono (loebSub_le n s _) le_rfl
  have hY_bdd : ∀ x, Y_s x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ bitSeries_mem_Icc _
  have hY_perm : ∀ (σ : P) (x : LoebSpace n s), Y_s (permLoeb σ x) = Y_s x :=
    symmCodeRV_permLoeb 𝒞_top h𝒞_top_symm
  have hX_meas : Measurable[loebLower n s (FullIdx s)] X_s :=
    @Measurable.of_eval _ _ _ (loebLower n s (FullIdx s)) _ _ fun c ↦
      (measurable_symmCodeRV _ _ _).mono (loebSub_le_loebLower
          (Finset.mem_filter.mp c.property).2) le_rfl
  have hX_perm : ∀ (σ : P) (x : LoebSpace n s) (c : subIdx (r := s) (FullIdx s)),
      X_s (permLoeb σ x) c = X_s x (actSubFull σ c) := fun σ x c ↦
    symmCodeRV_sub_permLoeb h𝒞_low_symm σ c x
  let 𝒞_Y : ℕ → Set (LoebSpace n s) := fun j ↦
    internalSet (FullIdx s) (fun m ↦ pullFinset (card_fullIdx s) (𝒞_top j m))
  have h𝒞_Y_mem : ∀ j, 𝒞_Y j ∈ internalAlgebra n s (FullIdx s) := fun j ↦
    mem_internalAlgebra_iff.mpr ⟨_, rfl⟩
  have h𝒞_Y_perm : ∀ j (σ : P), permLoeb σ ⁻¹' 𝒞_Y j = 𝒞_Y j := fun j σ ↦ by
    ext x
    have h1 := congrArg (fun r : ℝ ↦ (1 / 4 : ℝ) < Int.fract ((3 : ℝ) ^ j * r)) (hY_perm σ x)
    dsimp only [Y_s] at h1; rw [symmCodeRV_apply, symmCodeRV_apply] at h1
    rw [← mem_iff_fract_bitSeries, ← mem_iff_fract_bitSeries] at h1
    exact iff_of_eq h1
  obtain ⟨W_s, hWs_meas, hWs_perm, hWs_dist, hWs_indep⟩ :=
    exists_perm_inv_indep_uniform hn hgrow hs 𝒞_Y h𝒞_Y_mem h𝒞_Y_perm
  rw [← comap_symmCodeRV_eq_generateFrom] at hWs_indep
  choose h_sq hh_sq_meas hh_sq_ae using hCDF
  let h_sq_clamp : ℚ → (subIdx (r := s) (FullIdx s) → ℝ) → ℝ := fun q v ↦ max 0 (min 1 (h_sq q v))
  have hh_clamp_meas : ∀ q : ℚ, Measurable (h_sq_clamp q) := fun q ↦
    measurable_const.max (measurable_const.min (hh_sq_meas q))
  have hh_clamp_Icc : ∀ (q : ℚ) v, h_sq_clamp q v ∈ Set.Icc (0 : ℝ) 1 := fun q v ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hh_clamp_ae : ∀ q : ℚ,
      (fun x ↦ h_sq_clamp q (X_s x)) =ᵐ[μs]
        μs[(Y_s ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n s → ℝ) |
          loebLower n s (FullIdx s)] := by
    intro q
    let g_ce := μs[(Y_s ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n s → ℝ) |
      loebLower n s (FullIdx s)]
    have h0 : (0 : LoebSpace n s → ℝ) ≤ᵐ[μs] g_ce :=
      condExp_nonneg (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    have h1 : g_ce ≤ᵐ[μs] (1 : LoebSpace n s → ℝ) :=
      (condExp_mono (integrable_const (1 : ℝ) |>.indicator (hY_amb measurableSet_Iic))
        (integrable_const (1 : ℝ))
        (Eventually.of_forall fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)).trans
        (Eventually.of_forall fun z ↦ by
          change μs[(fun _ : LoebSpace n s ↦ (1 : ℝ)) | loebLower n s (FullIdx s)] z ≤ 1
          rw [condExp_const (loebLower_le n s _) (1 : ℝ)])
    filter_upwards [hh_sq_ae q, h0, h1] with x hq hx0 hx1
    have hx0' : 0 ≤ g_ce x := hx0
    have hx1' : g_ce x ≤ 1 := hx1
    have hq' : g_ce x = h_sq q (X_s x) := hq
    change max 0 (min 1 (h_sq q (X_s x))) = g_ce x
    rw [← hq', min_eq_right hx1', max_eq_right hx0']
  let h_sq_symm : ℚ → (subIdx (r := s) (FullIdx s) → ℝ) → ℝ := fun q v ↦
    (∑ σ : P, h_sq_clamp q (fun c ↦ v (actSubFull σ c))) / (Fintype.card P : ℝ)
  have hh_symm_meas : ∀ q : ℚ, Measurable (h_sq_symm q) := fun q ↦
    (Finset.measurable_sum Finset.univ fun σ _ ↦
      (hh_clamp_meas q).comp
        (Measurable.of_eval fun c ↦ measurable_pi_apply (actSubFull σ c))).div_const _
  let F_q : ℚ → LoebSpace n s → ℝ := fun q x ↦ h_sq_symm q (X_s x)
  have hFq_Icc : ∀ (q : ℚ) (x : LoebSpace n s), F_q q x ∈ Set.Icc (0 : ℝ) 1 := by
    intro q x
    have hcard_pos : (0 : ℝ) < (Fintype.card P : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := P)
    refine ⟨div_nonneg (Finset.sum_nonneg fun σ _ ↦ (hh_clamp_Icc q _).1) hcard_pos.le, ?_⟩
    rw [div_le_one hcard_pos]
    calc ∑ σ : P, h_sq_clamp q (fun c ↦ X_s x (actSubFull σ c))
        ≤ ∑ _ : P, (1 : ℝ) := Finset.sum_le_sum fun σ _ ↦ (hh_clamp_Icc q _).2
      _ = (Fintype.card P : ℝ) := by simp
  have hFq_lower : ∀ q : ℚ, Measurable[loebLower n s (FullIdx s)] (F_q q) := fun q ↦
    (hh_symm_meas q).comp hX_meas
  have hFq_perm : ∀ (q : ℚ) (σ : P) (x : LoebSpace n s), F_q q (permLoeb σ x) = F_q q x := by
    intro q σ x
    dsimp only [F_q, h_sq_symm]
    congr 1
    have hterm : ∀ τ : P,
        h_sq_clamp q (fun c ↦ X_s (permLoeb σ x) (actSubFull τ c)) =
          h_sq_clamp q (fun c ↦ X_s x (actSubFull (σ * τ) c)) := fun τ ↦ by
      congr 1; funext c
      rw [hX_perm σ x (actSubFull τ c)]
      congr 1; apply Subtype.ext; apply Subtype.ext
      ext i
      simp only [actSubFull, mapEmb_def, Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨fun ⟨j, ⟨k, hk, hkj⟩, hji⟩ ↦ ⟨k, hk, ?_⟩,
        fun ⟨k, hk, hki⟩ ↦ ⟨τ k, ⟨k, hk, rfl⟩, ?_⟩⟩
      · change σ (τ k) = i; rw [hkj]; exact hji
      · exact hki
    simp_rw [hterm]
    exact Equiv.sum_comp (Equiv.mulLeft σ)
      (fun ρ : P ↦ h_sq_clamp q (fun c ↦ X_s x (actSubFull ρ c)))
  have hFq_ce : ∀ q : ℚ,
      F_q q =ᵐ[μs] μs[(Y_s ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n s → ℝ) |
        loebLower n s (FullIdx s)] := by
    intro q
    let ind_q : LoebSpace n s → ℝ := (Y_s ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n s → ℝ)
    let g_ce : LoebSpace n s → ℝ := μs[ind_q | loebLower n s (FullIdx s)]
    have hg_01 : ∀ᵐ z ∂μs, |g_ce z| ≤ 1 := by
      filter_upwards [condExp_nonneg (m := loebLower n s (FullIdx s))
          (Eventually.of_forall fun x ↦
            Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) x),
        (condExp_mono (integrable_const (1 : ℝ) |>.indicator (hY_amb measurableSet_Iic))
          (integrable_const (1 : ℝ))
          (Eventually.of_forall fun x ↦
            Set.indicator_le_self' (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) x)).trans
          (Eventually.of_forall fun z ↦ by
            change μs[(fun _ : LoebSpace n s ↦ (1 : ℝ)) | loebLower n s (FullIdx s)] z ≤ 1
            rw [condExp_const (loebLower_le n s _) (1 : ℝ)])] with z hz0 hz1
      have hz0' : 0 ≤ g_ce z := hz0
      have hz1' : g_ce z ≤ 1 := hz1
      rw [abs_of_nonneg hz0']; exact hz1'
    have hshift : ∀ σ : P, (fun x ↦ h_sq_clamp q (X_s (permLoeb σ x))) =ᵐ[μs] g_ce := by
      intro σ
      have hmp := measurePreserving_permLoeb hn σ
      have h1 : (fun x ↦ h_sq_clamp q (X_s (permLoeb σ x))) =ᵐ[μs] fun x ↦ g_ce (permLoeb σ x) :=
        hmp.quasiMeasurePreserving.ae_eq_comp (hh_clamp_ae q)
      have hm_shift : Measurable (fun x ↦ g_ce (permLoeb σ x)) :=
        (stronglyMeasurable_condExp.measurable.mono (loebLower_le n s _) le_rfl).comp
          (measurable_permLoeb σ)
      have hg_shift_int : Integrable (fun x ↦ g_ce (permLoeb σ x)) μs :=
        Integrable.of_bound hm_shift.aestronglyMeasurable 1 (hmp.quasiMeasurePreserving.ae hg_01)
      have hce_shift : (fun x ↦ g_ce (permLoeb σ x)) =ᵐ[μs] g_ce := by
        refine ae_eq_condExp_of_forall_setIntegral_eq (loebLower_le n s _)
          ((integrable_const (1 : ℝ)).indicator (hY_amb measurableSet_Iic))
          (fun A _ _ ↦ hg_shift_int.integrableOn)
          (fun A hA_low _ ↦ ?_)
          (@Measurable.comp _ _ _ (loebLower n s (FullIdx s)) (loebLower n s (FullIdx s))
            inferInstance _ _ stronglyMeasurable_condExp.measurable
            (Measurable.of_comap_le (loebLower_comap_permLoeb σ).le)).aestronglyMeasurable
        have hA_amb : MeasurableSet A := loebLower_le n s _ A hA_low
        have hpre_low : MeasurableSet[loebLower n s (FullIdx s)] (permLoeb σ⁻¹ ⁻¹' A) :=
          (Measurable.of_comap_le (loebLower_comap_permLoeb σ⁻¹).le) hA_low
        have hpre_amb : MeasurableSet (permLoeb σ⁻¹ ⁻¹' A) := loebLower_le n s _ _ hpre_low
        have hmp_inv := measurePreserving_permLoeb hn σ⁻¹
        have hint_eq : ∫ x in A, g_ce (permLoeb σ x) ∂μs =
            ∫ z in permLoeb σ⁻¹ ⁻¹' A, g_ce z ∂μs := by
          have h1_int : ∫ z in permLoeb σ⁻¹ ⁻¹' A, g_ce z ∂μs =
              ∫ x, ((permLoeb σ⁻¹ ⁻¹' A).indicator g_ce) (permLoeb σ x) ∂μs := by
            rw [← integral_indicator hpre_amb]
            conv_lhs => dsimp only [μs]; rw [← hmp.map_eq]
            have hg_ind_meas : Measurable ((permLoeb σ⁻¹ ⁻¹' A).indicator g_ce) :=
              ((stronglyMeasurable_condExp (μ := μs) (m := loebLower n s (FullIdx s))
                (f := ind_q)).measurable.mono (loebLower_le n s _) le_rfl).indicator hpre_amb
            exact integral_map (μ := μs) hmp.measurable.aemeasurable
              hg_ind_meas.aestronglyMeasurable
          rw [← integral_indicator hA_amb, h1_int]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          have hback : permLoeb σ⁻¹ (permLoeb σ x) = x := by
            rw [← permLoeb_mul, mul_inv_cancel]; exact permLoeb_refl x
          by_cases hx : x ∈ A
          · have hx' : permLoeb σ x ∈ permLoeb σ⁻¹ ⁻¹' A := by
              rw [Set.mem_preimage, hback]; exact hx
            simp [hx, hx']
          · have hx' : permLoeb σ x ∉ permLoeb σ⁻¹ ⁻¹' A := by
              rw [Set.mem_preimage, hback]; exact hx
            simp [hx, hx']
        have hind_int : Integrable ind_q μs :=
          (integrable_const (1 : ℝ)).indicator (hY_amb measurableSet_Iic)
        have h2_int : ∫ x in A, ind_q x ∂μs = ∫ x, (A.indicator ind_q) (permLoeb σ⁻¹ x) ∂μs := by
          rw [← integral_indicator hA_amb]
          conv_lhs => dsimp only [μs]; rw [← hmp_inv.map_eq]
          exact integral_map (μ := μs) hmp_inv.measurable.aemeasurable
            (((measurable_const.indicator
              (hY_amb measurableSet_Iic)).indicator hA_amb).aestronglyMeasurable)
        rw [hint_eq]
        change ∫ z in permLoeb σ⁻¹ ⁻¹' A, μs[ind_q | loebLower n s (FullIdx s)] z ∂μs =
          ∫ x in A, ind_q x ∂μs
        rw [setIntegral_condExp (loebLower_le n s _) hind_int hpre_low,
          ← integral_indicator hpre_amb, h2_int]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [ind_q]
        by_cases hx : permLoeb σ⁻¹ x ∈ A
        · have hx' : x ∈ permLoeb σ⁻¹ ⁻¹' A := hx
          by_cases hy : Y_s x ≤ (q : ℝ) <;> simp [hx, hx', hy, hY_perm σ⁻¹ x]
        · have hx' : x ∉ permLoeb σ⁻¹ ⁻¹' A := hx
          simp [hx, hx']
      exact h1.trans hce_shift
    filter_upwards [ae_all_iff.mpr hshift] with x hall
    dsimp only [F_q, h_sq_symm]
    have hsum : (∑ σ : P, h_sq_clamp q (fun c ↦ X_s x (actSubFull σ c))) =
        ∑ σ : P, g_ce x := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hxσ : h_sq_clamp q (fun c ↦ X_s x (actSubFull σ c)) =
          h_sq_clamp q (X_s (permLoeb σ x)) := by
        congr 1; funext c; exact (hX_perm σ x c).symm
      rw [hxσ, hall σ]
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card P : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := P)).ne'
    exact mul_div_cancel_left₀ _ hpos
  obtain ⟨U_s, Q_bar, hUs_meas, hUs_ico, hUs_perm, hUs_dist, hUs_indep, hQ_bar_meas, hY_U_eq⟩ :=
    exists_quotient_quantile_coupling hn Y_s W_s F_q hY_meas hY_bdd hY_perm
      hWs_meas hWs_perm hWs_dist hWs_indep hFq_Icc hFq_lower hFq_perm hFq_ce
  let π : LoebSpace n s → permQOrb n s := Quotient.mk (permSetoid n s)
  let F_bar_q : ℚ → permQOrb n s → ℝ := fun q ↦ permQOrbLift (F_q q) (hFq_perm q)
  obtain ⟨β, hβ_ae⟩ := exists_symmBitFamily_of_perm_inv hn hgrow U_s hUs_meas
    (Eventually.of_forall hUs_ico) hUs_perm
  have hβ_dist : μs.map (β.toRV (card_fullIdx s)) = unitIntervalMeasure := by
    dsimp only [μs]; rw [Measure.map_congr hβ_ae]; exact hUs_dist
  have hβ_indep : Indep (MeasurableSpace.comap (β.toRV (card_fullIdx s)) inferInstance)
      (loebLower n s (FullIdx s)) μs := by
    rw [Indep_iff]
    rintro _ E ⟨B, hB, rfl⟩ hE
    have hae1 : (β.toRV (card_fullIdx s)) ⁻¹' B ∩ E =ᵐ[μs] U_s ⁻¹' B ∩ E := by
      filter_upwards [hβ_ae] with x hx
      rw [Set.mem_inter_iff, Set.mem_preimage, hx]
      rfl
    have hae2 : (β.toRV (card_fullIdx s)) ⁻¹' B =ᵐ[μs] U_s ⁻¹' B := by
      filter_upwards [hβ_ae] with x hx
      rw [Set.mem_preimage, hx]
      rfl
    rw [measure_congr hae1, measure_congr hae2]
    exact (Indep_iff _ _ μs).mp hUs_indep (U_s ⁻¹' B) E ⟨B, hB, rfl⟩ hE
  let g_pair : LoebSpace n s × ℝ → (subIdx (r := s) (FullIdx s) → ℝ) × ℝ :=
    fun p ↦ (X_s p.1, p.2)
  have hm_Q_pair : Measurable[MeasurableSpace.comap g_pair inferInstance]
      (fun p : LoebSpace n s × ℝ ↦ Q_bar (π p.1) p.2) := by
    have hcomp_eq : (fun p : LoebSpace n s × ℝ ↦ Q_bar (π p.1) p.2) =
        (Function.uncurry Q_bar) ∘ (fun p ↦ (π p.1, p.2)) := rfl
    rw [hcomp_eq]
    have h_fst : Measurable[MeasurableSpace.comap g_pair inferInstance,
        permQOrbFBarSpace F_bar_q] (fun p : LoebSpace n s × ℝ ↦ π p.1) := by
      rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
      unfold permQOrbFBarSpace
      refine iSup_le fun q ↦ ?_
      rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
      change MeasurableSpace.comap ((F_bar_q q ∘ π) ∘ Prod.fst) inferInstance ≤
        MeasurableSpace.comap g_pair inferInstance
      have hFq_eq : (F_bar_q q ∘ π) ∘ Prod.fst =
          (fun p : (subIdx (r := s) (FullIdx s) → ℝ) × ℝ ↦ h_sq_symm q p.1) ∘ g_pair := rfl
      rw [hFq_eq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono ((hh_symm_meas q).comp measurable_fst).comap_le
    have h_snd : Measurable[MeasurableSpace.comap g_pair inferInstance, inferInstance]
        (fun p : LoebSpace n s × ℝ ↦ p.2) := by
      rw [measurable_iff_comap_le]
      change MeasurableSpace.comap (Prod.snd ∘ g_pair) inferInstance ≤
        MeasurableSpace.comap g_pair inferInstance
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
    exact hQ_bar_meas.comp (h_fst.prodMk h_snd)
  obtain ⟨q_uncurry, hq_meas, hq_eq⟩ := exists_measurable_comp_of_comap g_pair hm_Q_pair
  refine ⟨β, Function.curry q_uncurry, by simpa using hq_meas, hβ_dist, hβ_indep, ?_⟩
  filter_upwards [hY_U_eq, hβ_ae] with x hxY hxβ
  change Y_s x = Function.curry q_uncurry (X_s x) (β.toRV (card_fullIdx s) x)
  rw [hxY, ← hxβ]
  exact congrFun hq_eq (x, β.toRV (card_fullIdx s) x)

end SymmQuantileStep

end UniformHypergraphon
