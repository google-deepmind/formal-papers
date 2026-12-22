module

public import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import PaperLib.Topology.Hyperspace.Polish
public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Compact Random Sets, Vietoris–Effros Measurability, Tightness, and Essential Suprema

This module develops the measure-theoretic foundations of compact and closed random sets in Polish
metric spaces:

1. **Compact unions and Vietoris–Effros equivalence**: compact unions of compact families in
   `TopologicalSpace.Compacts E` (`PaperLib.TopologicalSpace.Compacts.isCompact_biUnion_coe`,
   `PaperLib.TopologicalSpace.Compacts.isCompact_sUnion_coe`), and equivalence between Borel
   measurability into `Compacts E` and Effros measurability
   (`PaperLib.TopologicalSpace.Compacts.measurable_borel_iff_isEffrosMeasurable`).
2. **Tightness and measurable modifications of compact random sets**: tightness of
   Effros-measurable compact random sets
   (`PaperLib.MeasureTheory.exists_isCompact_measure_subset_ge_of_isEffrosMeasurable`), extension to
   $\overline{\mathcal{F}}$-Effros-measurable $P$-a.s. compact closed random sets
   (`PaperLib.MeasureTheory.exists_isCompact_measure_subset_ge_of_ae_isCompact`), existence of
   $\mathcal{F}$-measurable compact modifications
   (`PaperLib.MeasureTheory.exists_isEffrosMeasurable_compacts_ae_eq`), and joint measurability of
   the extended distance to a closed Effros-measurable set
   (`PaperLib.MeasureTheory.measurable_infEDist_of_isEffrosMeasurable`).
3. **Essential smallest closed random sets (Crauel–Scheutzow)**: existence and countable-union
   representation of the essential supremum of an arbitrary family of closed
   $\overline{\mathcal{F}}$-Effros-measurable random sets
   (`PaperLib.MeasureTheory.exists_essSup_closed_randomSet`), together with $P$-a.s. compactness
   under directedness and uniform tightness
   (`PaperLib.MeasureTheory.ae_isCompact_of_essSup_tight`).
4. **Nontrivial witnesses**: positive and sharpness witnesses on $\mathbb{R}$.

## Main declarations

- `PaperLib.TopologicalSpace.Compacts.isCompact_biUnion_coe`,
  `PaperLib.TopologicalSpace.Compacts.isCompact_sUnion_coe`,
  `PaperLib.TopologicalSpace.Compacts.measurable_borel_iff_isEffrosMeasurable`.
- `PaperLib.MeasureTheory.exists_isCompact_measure_subset_ge_of_isEffrosMeasurable`,
  `PaperLib.MeasureTheory.exists_isCompact_measure_subset_ge_of_ae_isCompact`,
  `PaperLib.MeasureTheory.exists_isEffrosMeasurable_compacts_ae_eq`,
  `PaperLib.MeasureTheory.measurable_infEDist_of_isEffrosMeasurable`.
- `PaperLib.MeasureTheory.exists_essSup_closed_randomSet`,
  `PaperLib.MeasureTheory.ae_isCompact_of_essSup_tight`.

## References

* Hans Crauel, Sarah Geiss, Michael Scheutzow, *Correction to: Criteria for Strong and Weak
  Random Attractors*, arXiv:2309.00571 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal

/-! ### Part 1: Compact Unions and Vietoris–Effros Measurability Equivalence -/

namespace PaperLib.TopologicalSpace.Compacts

/-- The union of a compact family $\mathfrak{K} \subseteq \mathcal{K}(E)$ in the Vietoris
topology is a compact subset of $E$. -/
theorem isCompact_biUnion_coe {E : Type*} [TopologicalSpace E] {𝒦 : Set (Compacts E)}
    (h𝒦 : IsCompact 𝒦) : IsCompact (⋃ K ∈ 𝒦, (K : Set E)) :=
  _root_.TopologicalSpace.Compacts.isCompact_biUnion_coe_of_isCompact h𝒦

/-- The `sUnion` of the underlying sets of a compact family $\mathfrak{K} \subseteq \mathcal{K}(E)$
is a compact subset of $E$. -/
theorem isCompact_sUnion_coe {E : Type*} [TopologicalSpace E] {𝒦 : Set (Compacts E)}
    (h𝒦 : IsCompact 𝒦) :
    IsCompact (⋃₀ ((SetLike.coe : Compacts E → Set E) '' 𝒦)) := by
  rw [Set.sUnion_image]
  exact isCompact_biUnion_coe h𝒦

private lemma preimage_vietorisUpper_compl_eq_iInter {Ω E : Type*} [MetricSpace E]
    (K : Ω → Compacts E) (U₀ : Set E) (hU₀ : IsOpen U₀) :
    (K ⁻¹' _root_.TopologicalSpace.Compacts.vietorisUpper U₀)ᶜ =
      ⋂ n : ℕ, SetValuedMap.preimage (fun ω ↦ (K ω : Set E))
        (Metric.thickening (1 / ((n : ℝ) + 1)) U₀ᶜ) := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_preimage,
    _root_.TopologicalSpace.Compacts.mem_vietorisUpper_iff,
    Set.mem_iInter, SetValuedMap.mem_preimage_iff]
  constructor
  · intro h_not n
    rw [Set.not_subset] at h_not
    obtain ⟨x, hxK, hxU⟩ := h_not
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨x, hxK, Metric.self_subset_thickening hpos U₀ᶜ hxU⟩
  · intro h_all
    by_contra h_sub
    obtain ⟨δ, hδ, hthick⟩ := (K ω).isCompact.exists_thickening_subset_open hU₀ h_sub
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨y, hyK, hyT⟩ := h_all n
    obtain ⟨z, hzU, hyz⟩ := (Metric.mem_thickening_iff_exists_edist_lt _ _).mp hyT
    have hzy : edist z y < ENNReal.ofReal δ := by
      rw [edist_comm]
      exact hyz.trans_le (ENNReal.ofReal_le_ofReal hn.le)
    have hzT : z ∈ Metric.thickening δ (K ω : Set E) :=
      (Metric.mem_thickening_iff_exists_edist_lt _ _).mpr ⟨y, hyK, hzy⟩
    exact hzU (hthick hzT)

/-- **Vietoris–Effros measurability equivalence**: for a map $K : \Omega \to \mathcal{K}(E)$ into
the Vietoris compact hyperspace of a separable metric space $E$, Borel measurability into
$\mathcal{K}(E)$ is equivalent to Effros measurability of
$\omega \mapsto (K(\omega) : \mathcal{P}(E))$. -/
theorem measurable_borel_iff_isEffrosMeasurable {Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [SeparableSpace E] {K : Ω → Compacts E} :
    @Measurable Ω (Compacts E) _ (borel (Compacts E)) K ↔
      MeasureTheory.IsEffrosMeasurable (fun ω ↦ (K ω : Set E)) := by
  constructor
  · intro hK U hU
    change MeasurableSet (K ⁻¹' _root_.TopologicalSpace.Compacts.vietorisLower U)
    exact hK (MeasurableSpace.measurableSet_generateFrom
      (_root_.TopologicalSpace.Compacts.isOpen_vietorisLower hU))
  · intro hK
    have h_upper : ∀ U₀ : Set E, IsOpen U₀ →
        MeasurableSet (K ⁻¹' _root_.TopologicalSpace.Compacts.vietorisUpper U₀) := by
      intro U₀ hU₀
      refine MeasurableSet.of_compl ?_
      rw [preimage_vietorisUpper_compl_eq_iInter K U₀ hU₀]
      exact MeasurableSet.iInter fun n ↦ hK _ Metric.isOpen_thickening
    obtain ⟨ℬ, hℬ_sub, _, hℬ_basis⟩ :=
      (_root_.TopologicalSpace.Compacts.isTopologicalBasis_vietorisSplitBasis
        (X := E)).exists_countable
    have hborel : borel (Compacts E) = MeasurableSpace.generateFrom ℬ :=
      hℬ_basis.borel_eq_generateFrom
    rw [hborel]
    refine measurable_generateFrom fun B hB ↦ ?_
    obtain ⟨k, U₀, U, hU₀, hU, rfl⟩ := hℬ_sub hB
    rw [_root_.TopologicalSpace.Compacts.vietorisBasicOpen_def, Set.preimage_inter,
      Set.preimage_iInter]
    refine (h_upper U₀ hU₀).inter (MeasurableSet.iInter fun i ↦ ?_)
    exact hK (U i) (hU i)

end PaperLib.TopologicalSpace.Compacts

/-! ### Part 2: Tightness, Modifications, and Distance Measurability -/

namespace PaperLib.MeasureTheory

/-- **Tightness of compact random sets**: every Effros-measurable compact-valued map
$K : \Omega \to \mathcal{P}(E)$ over a finite measure space $(\Omega, \mathcal{F}, P)$ into a
Polish metric space $(E, d)$ concentrates on a deterministic compact set $C \subseteq E$ up to
arbitrarily small mass $\varepsilon > 0$. -/
theorem exists_isCompact_measure_subset_ge_of_isEffrosMeasurable
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    {K : Ω → Set E} (hK_cpt : ∀ ω, IsCompact (K ω)) (hK_meas : IsEffrosMeasurable K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Set E, IsCompact C ∧ MeasurableSet {ω | K ω ⊆ C} ∧
      P Set.univ - ENNReal.ofReal ε ≤ P {ω | K ω ⊆ C} := by
  let mK : MeasurableSpace (Compacts E) := borel (Compacts E)
  have : BorelSpace (Compacts E) := ⟨rfl⟩
  let K' : Ω → Compacts E := fun ω ↦ ⟨K ω, hK_cpt ω⟩
  have hK'_meas : @Measurable Ω (Compacts E) _ mK K' :=
    PaperLib.TopologicalSpace.Compacts.measurable_borel_iff_isEffrosMeasurable.mpr hK_meas
  let μ : @Measure (Compacts E) mK := @Measure.map Ω (Compacts E) _ mK K' P
  have : @IsFiniteMeasure (Compacts E) mK μ := by
    refine ⟨?_⟩
    rw [Measure.map_apply hK'_meas MeasurableSet.univ]
    exact measure_lt_top P _
  have htight := isTightMeasureSet_singleton (μ := μ)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  obtain ⟨𝒦, h𝒦_cpt, h𝒦_le⟩ := htight (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  simp only [Set.mem_singleton_iff, forall_eq] at h𝒦_le
  let C : Set E := ⋃ L ∈ 𝒦, (L : Set E)
  have hC_cpt : IsCompact C := PaperLib.TopologicalSpace.Compacts.isCompact_biUnion_coe h𝒦_cpt
  have h_eq : {ω | K ω ⊆ C} = K' ⁻¹' Compacts.vietorisUpper C := rfl
  have h_meas : MeasurableSet {ω | K ω ⊆ C} := by
    rw [h_eq]
    exact hK'_meas (Compacts.isClosed_vietorisUpper hC_cpt.isClosed).measurableSet
  refine ⟨C, hC_cpt, h_meas, ?_⟩
  have h𝒦_sub : 𝒦 ⊆ Compacts.vietorisUpper C := fun L hL ↦ by
    rw [Compacts.mem_vietorisUpper_iff]
    exact Set.subset_biUnion_of_mem hL
  have h𝒦_meas : MeasurableSet 𝒦 := h𝒦_cpt.isClosed.measurableSet
  have hμ_compl : μ 𝒦ᶜ = P Set.univ - P (K' ⁻¹' 𝒦) := by
    rw [Measure.map_apply hK'_meas h𝒦_meas.compl, Set.preimage_compl,
      measure_compl (hK'_meas h𝒦_meas) (measure_ne_top P _)]
  rw [hμ_compl] at h𝒦_le
  have h_ge : P Set.univ - ENNReal.ofReal ε ≤ P (K' ⁻¹' 𝒦) :=
    tsub_le_iff_right.mpr ((tsub_le_iff_right.mp h𝒦_le).trans_eq (add_comm _ _))
  exact h_ge.trans (measure_mono (Set.preimage_mono h𝒦_sub))

/-- Tightness extension for $\overline{\mathcal{F}}$-Effros-measurable, $P$-almost-surely compact
random sets over a finite measure space $(\Omega, \mathcal{F}, P)$ via the measure completion
$P.\mathrm{completion}$. -/
theorem exists_isCompact_measure_subset_ge_of_ae_isCompact
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    {K : Ω → Set E} (hK_meas : @IsEffrosMeasurable (NullMeasurableSpace Ω P) E _ _ K)
    (hK_cpt : ∀ᵐ ω ∂P, IsCompact (K ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Set E, IsCompact C ∧ NullMeasurableSet {ω | K ω ⊆ C} P ∧
      P Set.univ - ENNReal.ofReal ε ≤ P {ω | K ω ⊆ C} := by
  classical
  let K₁ : Ω → Set E := fun ω ↦ if IsCompact (K ω) then K ω else ∅
  have hK₁_cpt : ∀ ω, IsCompact (K₁ ω) := fun ω ↦ by
    dsimp only [K₁]
    split_ifs with h
    · exact h
    · exact isCompact_empty
  have hK₁_ae : K₁ =ᵐ[P] K := hK_cpt.mono fun ω hω ↦ by
    dsimp only [K₁]
    rw [ite_eq_left_iff]
    exact fun hc ↦ absurd hω hc
  have hK₁_meas : @IsEffrosMeasurable (NullMeasurableSpace Ω P) E _ _ K₁ := by
    intro U hU
    have h_ae : SetValuedMap.preimage K₁ U =ᵐ[P] SetValuedMap.preimage K U :=
      hK₁_ae.mono fun ω hω ↦ by
        simp only [SetValuedMap.mem_preimage_iff, hω]
    exact NullMeasurableSet.congr (hK_meas U hU) h_ae.symm
  have : IsFiniteMeasure P.completion := ⟨by
    change P Set.univ < ∞
    exact measure_lt_top P Set.univ⟩
  obtain ⟨C, hC_cpt, hC_meas₁, hC_ge₁⟩ :=
    exists_isCompact_measure_subset_ge_of_isEffrosMeasurable P.completion hK₁_cpt hK₁_meas hε
  have h_ae_sub : {ω | K₁ ω ⊆ C} =ᵐ[P] {ω | K ω ⊆ C} :=
    hK₁_ae.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω]
  refine ⟨C, hC_cpt, NullMeasurableSet.congr hC_meas₁ h_ae_sub, ?_⟩
  change P Set.univ - ENNReal.ofReal ε ≤ P {ω | K₁ ω ⊆ C} at hC_ge₁
  exact hC_ge₁.trans_eq (measure_congr h_ae_sub)

/-- **Measurable modification of $P$-a.s. compact random sets**: every
$\overline{\mathcal{F}}$-Effros-measurable, $P$-a.s. compact map $K : \Omega \to \mathcal{P}(E)$
into a Polish metric space admits an $\mathcal{F}$-Effros-measurable compact-valued modification
$K' : \Omega \to \mathcal{P}(E)$ agreeing with $K$ $P$-almost surely. -/
theorem exists_isEffrosMeasurable_compacts_ae_eq
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    {K : Ω → Set E} (hK_meas : @IsEffrosMeasurable (NullMeasurableSpace Ω P) E _ _ K)
    (hK_cpt : ∀ᵐ ω ∂P, IsCompact (K ω)) :
    ∃ K' : Ω → Set E, (∀ ω, IsCompact (K' ω)) ∧ IsEffrosMeasurable K' ∧
      (∀ᵐ ω ∂P, K' ω = K ω) := by
  classical
  borelize (Compacts E)
  let K₁ : Ω → Compacts E := fun ω ↦ if h : IsCompact (K ω) then ⟨K ω, h⟩ else ⊥
  have hK₁_ae : ∀ᵐ ω ∂P, (K₁ ω : Set E) = K ω := hK_cpt.mono fun ω hω ↦ by
    dsimp only [K₁]
    split_ifs
    rfl
  have hK₁_eff : @IsEffrosMeasurable (NullMeasurableSpace Ω P) E _ _ (fun ω ↦ (K₁ ω : Set E)) := by
    intro U hU
    have h_ae : SetValuedMap.preimage (fun ω ↦ (K₁ ω : Set E)) U =ᵐ[P]
        SetValuedMap.preimage K U :=
      hK₁_ae.mono fun ω hω ↦ by simp only [SetValuedMap.mem_preimage_iff, hω]
    exact NullMeasurableSet.congr (hK_meas U hU) h_ae.symm
  have hK₁_null : NullMeasurable K₁ P :=
    PaperLib.TopologicalSpace.Compacts.measurable_borel_iff_isEffrosMeasurable.mpr hK₁_eff
  have hK₁_ae_meas : AEMeasurable K₁ P := hK₁_null.aemeasurable
  let K₂ : Ω → Compacts E := hK₁_ae_meas.mk K₁
  have hK₂_meas : Measurable K₂ := hK₁_ae_meas.measurable_mk
  have hK₂_ae : K₂ =ᵐ[P] K₁ := hK₁_ae_meas.ae_eq_mk.symm
  refine ⟨fun ω ↦ (K₂ ω : Set E), fun ω ↦ (K₂ ω).isCompact,
    PaperLib.TopologicalSpace.Compacts.measurable_borel_iff_isEffrosMeasurable.mp hK₂_meas, ?_⟩
  filter_upwards [hK₂_ae, hK₁_ae] with ω hω₂ hω₁
  rw [hω₂, hω₁]

/-- **Joint measurability of extended distance to a closed Effros-measurable set**: if
$A : \Omega \to \mathcal{P}(E)$ is closed-valued and Effros measurable into a Polish Borel metric
space $(E, d)$, then $(\omega, x) \mapsto \mathrm{infEDist}(x, A(\omega))$ is
$(\mathcal{F} \otimes \mathcal{B}(E))$-measurable. -/
theorem measurable_infEDist_of_isEffrosMeasurable
    {Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {A : Ω → Set E} (hA_closed : ∀ ω, IsClosed (A ω)) (hA_meas : IsEffrosMeasurable A) :
    Measurable (fun p : Ω × E ↦ Metric.infEDist p.2 (A p.1)) := by
  let D : Set Ω := {ω | (A ω).Nonempty}
  have hD_meas : MeasurableSet D := by
    change MeasurableSet (SetValuedMap.dom A)
    rw [← SetValuedMap.preimage_univ]
    exact hA_meas Set.univ isOpen_univ
  let A_D : D → Set E := fun ω ↦ A ω.val
  have hA_D_ne : ∀ ω : D, (A_D ω).Nonempty := fun ω ↦ ω.property
  have hA_D_closed : ∀ ω : D, IsClosed (A_D ω) := fun ω ↦ hA_closed ω.val
  have hA_D_eff : IsEffrosMeasurable A_D := fun U hU ↦ by
    have h_pre : SetValuedMap.preimage A_D U = ((↑) : D → Ω) ⁻¹' SetValuedMap.preimage A U := rfl
    rw [h_pre]
    exact measurable_subtypeVal (hA_meas U hU)
  obtain ⟨σ, hσ_meas, -, hσ_dense⟩ := exists_castaing_seq hA_D_ne hA_D_closed hA_D_eff
  let S : Set (Ω × E) := Prod.fst ⁻¹' D
  have hS_meas : MeasurableSet S := measurable_fst hD_meas
  refine measurable_of_restrict_of_restrict_compl hS_meas ?_ ?_
  · have h_eq : S.domRestrict (fun p : Ω × E ↦ Metric.infEDist p.2 (A p.1)) =
        fun p : S ↦ ⨅ k : ℕ, edist p.val.2 (σ k ⟨p.val.1, p.property⟩) := by
      ext p
      change Metric.infEDist p.val.2 (A_D ⟨p.val.1, p.property⟩) = _
      rw [hσ_dense ⟨p.val.1, p.property⟩, Metric.infEDist_closure, ← Set.iUnion_singleton_eq_range,
        Metric.infEDist_iUnion]
      simp_rw [Metric.infEDist_singleton]
    rw [h_eq]
    refine Measurable.iInf fun k ↦ Measurable.edist (measurable_snd.comp measurable_subtypeVal) ?_
    exact (hσ_meas k).comp (measurable_fst.comp measurable_subtypeVal).subtype_mk
  · have h_eq : Sᶜ.domRestrict (fun p : Ω × E ↦ Metric.infEDist p.2 (A p.1)) = fun _ ↦ ⊤ := by
      ext p
      change Metric.infEDist p.val.2 (A p.val.1) = ⊤
      have h_empty : A p.val.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp p.property
      rw [h_empty, Metric.infEDist_empty]
    rw [h_eq]
    exact measurable_const

/-! ### Part 3: Essential Smallest Closed Random Sets and Tightness Compactness Criterion -/

/-- **Essential smallest closed random set (Crauel–Scheutzow)**: given an arbitrary family
$(F_i)_{i \in \iota}$ of $\overline{\mathcal{F}}$-Effros-measurable random sets over a finite
measure space $(\Omega, \mathcal{F}, P)$ in a Polish metric space $(E, d)$, there exists a
closed-valued $\overline{\mathcal{F}}$-Effros-measurable essential supremum
$A : \Omega \to \mathcal{P}(E)$, realized as $A(\omega) = \overline{\bigcup_{j \in J} F_j(\omega)}$
for a countable index set $J \subseteq \iota$, which is $P$-a.s. minimal among all $P$-a.s.
closed families $G$ dominating every $F_i$ $P$-a.s. -/
theorem exists_essSup_closed_randomSet
    {ι Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    (F : ι → Ω → Set E)
    (hF_meas : ∀ i, @IsEffrosMeasurable (NullMeasurableSpace Ω P) E _ _ (F i)) :
    ∃ A : Ω → Set E, (∀ ω, IsClosed (A ω)) ∧
      (@IsEffrosMeasurable (NullMeasurableSpace Ω P) E _ _ A) ∧
      (∀ i, ∀ᵐ ω ∂P, F i ω ⊆ A ω) ∧
      (∀ G : Ω → Set E, (∀ᵐ ω ∂P, IsClosed (G ω)) →
        (∀ i, ∀ᵐ ω ∂P, F i ω ⊆ G ω) → ∀ᵐ ω ∂P, A ω ⊆ G ω) ∧
      ∃ J : Set ι, J.Countable ∧ ∀ ω, A ω = closure (⋃ j ∈ J, F j ω) := by
  obtain ⟨b, hb⟩ := _root_.TopologicalSpace.exists_seq_basis E
  have hb_open : ∀ n, IsOpen (b n) := fun n ↦ hb.isOpen (Set.mem_range_self n)
  let E_set : ℕ → Set ι → Set Ω := fun n K ↦ ⋃ i ∈ K, SetValuedMap.preimage (F i) (b n)
  let s : ℕ → ℝ≥0∞ := fun n ↦ ⨆ K : {K : Set ι // K.Countable}, P (E_set n K.val)
  have hs_ne_top : ∀ n, s n ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top (measure_ne_top P Set.univ)
      (iSup_le fun _ ↦ measure_mono (Set.subset_univ _))
  have hex_approx : ∀ n m : ℕ, ∃ K : {K : Set ι // K.Countable},
      s n - ((m : ℝ≥0∞) + 1)⁻¹ ≤ P (E_set n K.val) := by
    intro n m
    by_cases h0 : s n = 0
    · exact ⟨⟨∅, Set.countable_empty⟩, by simp [h0]⟩
    · have hlt : s n - ((m : ℝ≥0∞) + 1)⁻¹ < s n :=
        ENNReal.sub_lt_self (hs_ne_top n) h0 (by simp)
      obtain ⟨K, hK⟩ := lt_iSup_iff.mp hlt
      exact ⟨K, hK.le⟩
  choose K_seq hK_seq using hex_approx
  let J : Set ι := ⋃ n : ℕ, ⋃ m : ℕ, (K_seq n m).val
  have hJ_cnt : J.Countable :=
    Set.countable_iUnion fun n ↦ Set.countable_iUnion fun m ↦ (K_seq n m).property
  let A : Ω → Set E := fun ω ↦ closure (⋃ j ∈ J, F j ω)
  have hA_closed : ∀ ω, IsClosed (A ω) := fun _ ↦ isClosed_closure
  have hA_eff : @IsEffrosMeasurable (NullMeasurableSpace Ω P) E _ _ A := by
    intro U hU
    change NullMeasurableSet (SetValuedMap.preimage A U) P
    have h_eq : SetValuedMap.preimage A U = ⋃ j ∈ J, SetValuedMap.preimage (F j) U := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, A, closure_inter_open_nonempty_iff hU,
        Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨x, hx, hxU⟩ ↦ let ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx; ⟨j, hj, x, hxj, hxU⟩,
        fun ⟨j, hj, x, hxj, hxU⟩ ↦ ⟨x, Set.mem_iUnion₂.mpr ⟨j, hj, hxj⟩, hxU⟩⟩
    rw [h_eq]
    exact NullMeasurableSet.biUnion hJ_cnt fun j _ ↦ hF_meas j U hU
  have hEJ_eq : ∀ n : ℕ, P (E_set n J) = s n := by
    intro n
    refine le_antisymm (le_iSup (fun K : {K : Set ι // K.Countable} ↦ P (E_set n K.val))
      ⟨J, hJ_cnt⟩) ?_
    have hinv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have htend : Tendsto (fun m : ℕ ↦ s n - ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (s n)) := by
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds hinv (Or.inl (hs_ne_top n))
    refine le_of_tendsto' htend fun m ↦ (hK_seq n m).trans (measure_mono ?_)
    exact Set.biUnion_subset_biUnion_left fun i hi ↦
      Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨m, hi⟩⟩
  have hFA_ae : ∀ i : ι, ∀ᵐ ω ∂P, F i ω ⊆ A ω := by
    intro i
    let B : ℕ → Set Ω := fun n ↦ SetValuedMap.preimage (F i) (b n)
    have h_null : ∀ n : ℕ, P (B n \ E_set n J) = 0 := by
      intro n
      have h_sub : E_set n J ∪ B n = E_set n (insert i J) := by
        ext ω
        simp [E_set, B, or_comm]
      have h_le : P (E_set n J ∪ B n) ≤ P (E_set n J) := by
        rw [h_sub, hEJ_eq n]
        exact le_iSup (fun K : {K : Set ι // K.Countable} ↦ P (E_set n K.val))
          ⟨insert i J, hJ_cnt.insert i⟩
      have hB_null : NullMeasurableSet (B n) P := hF_meas i (b n) (hb_open n)
      have hE_null : NullMeasurableSet (E_set n J) P :=
        NullMeasurableSet.biUnion hJ_cnt fun j _ ↦ hF_meas j (b n) (hb_open n)
      have h_union : E_set n J ∪ B n = E_set n J ∪ (B n \ E_set n J) :=
        Set.union_sdiff_self.symm
      rw [h_union, measure_union₀ (hB_null.diff hE_null) disjoint_sdiff_self_right.aedisjoint]
        at h_le
      have hle0 : P (B n \ E_set n J) ≤ 0 := by
        have hfin : P (E_set n J) ≠ ⊤ := measure_ne_top P _
        exact (ENNReal.add_le_add_iff_left hfin).mp (by simpa using h_le)
      exact nonpos_iff_eq_zero.mp hle0
    have h_ae : ∀ᵐ ω ∂P, ω ∉ ⋃ n : ℕ, (B n \ E_set n J) := by
      rw [ae_iff]
      have hset : {ω | ¬ ω ∉ ⋃ n : ℕ, (B n \ E_set n J)} = ⋃ n : ℕ, (B n \ E_set n J) := by
        ext ω
        simp
      rw [hset]
      exact measure_iUnion_null h_null
    filter_upwards [h_ae] with ω hω x hxF
    rw [← (hA_closed ω).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hy⟩ := hb.exists_subset_of_mem_open (Metric.mem_ball_self hε) Metric.isOpen_ball
    obtain ⟨⟨n, rfl⟩, hxn, hn_sub⟩ := hy
    have hωB : ω ∈ B n := ⟨x, hxF, hxn⟩
    have hωE : ω ∈ E_set n J := by
      by_contra hnot
      exact hω (Set.mem_iUnion.mpr ⟨n, hωB, hnot⟩)
    obtain ⟨j, hj, z, hzF, hzb⟩ := Set.mem_iUnion₂.mp hωE
    refine ⟨z, subset_closure (Set.mem_biUnion hj hzF), ?_⟩
    exact Metric.mem_ball'.mp (hn_sub hzb)
  refine ⟨A, hA_closed, hA_eff, hFA_ae, ?_, ⟨J, hJ_cnt, fun _ ↦ rfl⟩⟩
  intro G hG_closed hFG
  have : Countable J := hJ_cnt.to_subtype
  have hJ_ae : ∀ᵐ ω ∂P, ∀ j : J, F j.val ω ⊆ G ω := ae_all_iff.mpr fun j ↦ hFG j.val
  filter_upwards [hG_closed, hJ_ae] with ω hGω hω
  exact hGω.closure_subset_iff.mpr (Set.iUnion₂_subset fun j hj ↦ hω ⟨j, hj⟩)

/-- **Almost-sure compactness of directed tight essential suprema**: if $A(\omega) =
\overline{\bigcup_{j \in J} F_j(\omega)}$ for a countable index set $J \subseteq \iota$, every
finite subset $s \subseteq \iota$ is dominated by a single index $k \in \iota$, and the family
$(F_i)_{i \in \iota}$ is uniformly tight in the sense that every $\varepsilon > 0$ admits a compact
$C \subseteq E$ with $P\{F_i \subseteq C\} \ge P(\Omega) - \varepsilon$ for all $i \in \iota$, then
$A$ satisfies the same uniform tightness bound and is $P$-almost surely compact. -/
theorem ae_isCompact_of_essSup_tight
    {ι Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [TopologicalSpace E] [T2Space E]
    {F : ι → Ω → Set E} {A : Ω → Set E} {J : Set ι} (hJ : J.Countable)
    (hA : ∀ ω, A ω = closure (⋃ j ∈ J, F j ω))
    (h_dir : ∀ s : Finset ι, ∃ k : ι, ∀ ω, (⋃ j ∈ s, F j ω) ⊆ F k ω)
    (h_tight : ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧
      ∀ i, NullMeasurableSet {ω | F i ω ⊆ C} P ∧
        P Set.univ - ENNReal.ofReal ε ≤ P {ω | F i ω ⊆ C}) :
    (∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧
      NullMeasurableSet {ω | A ω ⊆ C} P ∧
        P Set.univ - ENNReal.ofReal ε ≤ P {ω | A ω ⊆ C}) ∧
      ∀ᵐ ω ∂P, IsCompact (A ω) := by
  classical
  have h_tight_A : ∀ ε : ℝ, 0 < ε → ∃ C : Set E, IsCompact C ∧
      NullMeasurableSet {ω | A ω ⊆ C} P ∧
        P Set.univ - ENNReal.ofReal ε ≤ P {ω | A ω ⊆ C} := by
    intro ε hε
    rcases J.eq_empty_or_nonempty with rfl | hJ_ne
    · refine ⟨∅, isCompact_empty, ?_, ?_⟩
      · have h_univ : {ω | A ω ⊆ ∅} = Set.univ := Set.eq_univ_of_forall fun ω ↦ by simp [hA ω]
        rw [h_univ]
        exact nullMeasurableSet_univ
      · have h_univ : {ω | A ω ⊆ ∅} = Set.univ := Set.eq_univ_of_forall fun ω ↦ by simp [hA ω]
        rw [h_univ]
        exact tsub_le_self
    · obtain ⟨C, hC_cpt, hC_F⟩ := h_tight ε hε
      have : Nonempty J := hJ_ne.to_subtype
      have : Countable J := hJ.to_subtype
      obtain ⟨f, hf_surj⟩ := exists_surjective_nat J
      let j : ℕ → ι := fun n ↦ (f n).val
      have hj_range : Set.range j = J := by
        ext i
        simp only [j, Set.mem_range]
        exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ (f n).property,
          fun hi ↦ let ⟨n, hn⟩ := hf_surj ⟨i, hi⟩; ⟨n, congrArg Subtype.val hn⟩⟩
      let G : ℕ → Set Ω := fun N ↦ ⋂ r ∈ Finset.range (N + 1), {ω | F (j r) ω ⊆ C}
      have hG_anti : Antitone G := fun M N hMN ↦
        Set.iInter₂_mono' fun r hr ↦ ⟨r, Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans_le
          (Nat.add_le_add_right hMN 1)), Subset.rfl⟩
      have hG_null : ∀ N, NullMeasurableSet (G N) P := fun N ↦
        (Finset.range (N + 1)).nullMeasurableSet_biInter fun r _ ↦ (hC_F (j r)).1
      have hG_ge : ∀ N, P Set.univ - ENNReal.ofReal ε ≤ P (G N) := by
        intro N
        obtain ⟨k, hk⟩ := h_dir ((Finset.range (N + 1)).image j)
        refine (hC_F k).2.trans (measure_mono fun ω hω ↦ ?_)
        simp only [G, Set.mem_iInter, Set.mem_ofPred_eq]
        intro r hr
        exact (Set.subset_biUnion_of_mem (Finset.mem_image_of_mem j hr)).trans (hk ω) |>.trans hω
      have hG_eq : (⋂ N : ℕ, G N) = {ω | A ω ⊆ C} := by
        ext ω
        simp only [G, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq, hA ω,
          hC_cpt.isClosed.closure_subset_iff, Set.iUnion₂_subset_iff]
        constructor
        · intro h i hi
          rw [← hj_range] at hi
          obtain ⟨r, rfl⟩ := hi
          exact h r r (Nat.lt_succ_self r)
        · intro h N r _
          exact h (j r) (hj_range ▸ Set.mem_range_self r)
      refine ⟨C, hC_cpt, hG_eq ▸ NullMeasurableSet.iInter hG_null, ?_⟩
      rw [← hG_eq, hG_anti.measure_iInter hG_null ⟨0, measure_ne_top P _⟩]
      exact le_iInf hG_ge
  refine ⟨h_tight_A, ?_⟩
  choose C hC_cpt hC_null hC_ge using fun m : ℕ ↦
    h_tight_A (1 / ((m : ℝ) + 1)) (by positivity)
  let S : ℕ → Set Ω := fun m ↦ {ω | A ω ⊆ C m}
  have hS_compl_le : ∀ m : ℕ, P (S m)ᶜ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := fun m ↦ by
    rw [measure_compl₀ (hC_null m) (measure_ne_top P _)]
    exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp (hC_ge m)).trans_eq (add_comm _ _))
  have h_inter_null : P (⋂ m : ℕ, (S m)ᶜ) = 0 := by
    have htend_real : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp htend_real
    have hle : P (⋂ m : ℕ, (S m)ᶜ) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun m ↦
        (measure_mono (Set.iInter_subset _ m)).trans (hS_compl_le m)
    exact nonpos_iff_eq_zero.mp hle
  have h_ae : ∀ᵐ ω ∂P, ω ∉ ⋂ m : ℕ, (S m)ᶜ := by
    rw [ae_iff]
    have hset : {ω | ¬ ω ∉ ⋂ m : ℕ, (S m)ᶜ} = ⋂ m : ℕ, (S m)ᶜ := by
      ext ω
      simp
    rw [hset]
    exact h_inter_null
  filter_upwards [h_ae] with ω hω
  simp only [Set.mem_iInter, Set.mem_compl_iff, not_forall, not_not] at hω
  obtain ⟨m, hm⟩ := hω
  have hA_closed : IsClosed (A ω) := by
    rw [hA ω]
    exact isClosed_closure
  exact (hC_cpt m).of_isClosed_subset hA_closed hm

/-! ### Part 4: Domain-Authentic `[Nontrivial]` Positive and Sharpness Witnesses -/

section RandomSetWitnesses

/-- Positive non-vacuity witness on $\mathbb{R}$: the random compact set
$\omega \mapsto \{0, \lvert \omega \rvert\}$ is Borel measurable into `Compacts ℝ` and Effros
measurable. -/
theorem measurable_borel_zero_abs_compacts :
    @Measurable ℝ (Compacts ℝ) _ (borel (Compacts ℝ))
      (fun x : ℝ ↦ ({0} : Compacts ℝ) ⊔ {|x|}) := by
  refine PaperLib.TopologicalSpace.Compacts.measurable_borel_iff_isEffrosMeasurable.mpr ?_
  intro U hU
  by_cases h0 : (0 : ℝ) ∈ U
  · have h_eq : SetValuedMap.preimage
        (fun x : ℝ ↦ ((({0} : Compacts ℝ) ⊔ {|x|} : Compacts ℝ) : Set ℝ)) U = Set.univ := by
      ext x
      simp only [SetValuedMap.mem_preimage_iff, Compacts.coe_sup, Compacts.coe_singleton,
        Set.mem_univ, iff_true]
      exact ⟨0, by simp, h0⟩
    rw [h_eq]
    exact MeasurableSet.univ
  · have h_eq : SetValuedMap.preimage
        (fun x : ℝ ↦ ((({0} : Compacts ℝ) ⊔ {|x|} : Compacts ℝ) : Set ℝ)) U =
        (fun x : ℝ ↦ |x|) ⁻¹' U := by
      ext x
      simp only [SetValuedMap.mem_preimage_iff, Compacts.coe_sup, Compacts.coe_singleton,
        Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, hyU⟩
        simp only [Set.mem_union, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact absurd hyU h0
        · exact hyU
      · intro hxU
        exact ⟨|x|, by simp, hxU⟩
    rw [h_eq]
    exact continuous_abs.measurable hU.measurableSet

/-- Sharpness witness on $\mathbb{R}$: when $\mathbb{R}$ carries the pullback $\sigma$-field of
$x \mapsto x^2$, the singleton map $x \mapsto \{x\}$ is not Borel measurable into `Compacts ℝ`. -/
theorem not_measurable_borel_singleton_comap_sq :
    ¬ @Measurable ℝ (Compacts ℝ)
      (MeasurableSpace.comap (fun x : ℝ ↦ x ^ 2) inferInstance) (borel (Compacts ℝ))
      (fun x : ℝ ↦ ({x} : Compacts ℝ)) := by
  intro h
  exact not_isEffrosMeasurable_singleton_comap_sq
    ((@PaperLib.TopologicalSpace.Compacts.measurable_borel_iff_isEffrosMeasurable ℝ ℝ
      (MeasurableSpace.comap (fun x : ℝ ↦ x ^ 2) inferInstance) _ _
      (fun x : ℝ ↦ ({x} : Compacts ℝ))).mp h)

/-- Positive non-vacuity witness for `exists_essSup_closed_randomSet` and
`ae_isCompact_of_essSup_tight` on $\mathbb{R}$ equipped with the finite measure
$\mathrm{volume}|_{[0, 1]}$ and the countable family $F_0(x) = \{0\}$, $F_n(x) = \{0, |x|\}$
($n \ge 1$). -/
theorem exists_nontrivial_essSup_compact_real :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let F : ℕ → ℝ → Set ℝ := fun n x ↦ if n = 0 then {0} else {0, |x|}
    ∃ A : ℝ → Set ℝ, (∀ x, IsClosed (A x)) ∧
      (@IsEffrosMeasurable (NullMeasurableSpace ℝ P) ℝ _ _ A) ∧
      (∀ n, ∀ᵐ x ∂P, F n x ⊆ A x) ∧
      (∀ G : ℝ → Set ℝ, (∀ᵐ x ∂P, IsClosed (G x)) →
        (∀ n, ∀ᵐ x ∂P, F n x ⊆ G x) → ∀ᵐ x ∂P, A x ⊆ G x) ∧
      (∀ᵐ x ∂P, IsCompact (A x)) := by
  intro P F
  have hF_meas : ∀ n, @IsEffrosMeasurable (NullMeasurableSpace ℝ P) ℝ _ _ (F n) := by
    intro n U hU
    change NullMeasurableSet (SetValuedMap.preimage (F n) U) P
    dsimp only [F]
    split_ifs
    · exact (isEffrosMeasurable_const {(0 : ℝ)} U hU).nullMeasurableSet
    · by_cases h0 : (0 : ℝ) ∈ U
      · have h_eq : SetValuedMap.preimage (fun x : ℝ ↦ ({0, |x|} : Set ℝ)) U = Set.univ := by
          ext x
          simp only [SetValuedMap.mem_preimage_iff, Set.mem_univ, iff_true]
          exact ⟨0, by simp, h0⟩
        rw [h_eq]
        exact nullMeasurableSet_univ
      · have h_eq : SetValuedMap.preimage (fun x : ℝ ↦ ({0, |x|} : Set ℝ)) U =
            (fun x : ℝ ↦ |x|) ⁻¹' U := by
          ext x
          simp only [SetValuedMap.mem_preimage_iff, Set.mem_preimage]
          constructor
          · rintro ⟨y, hy, hyU⟩
            rcases hy with rfl | rfl
            · exact absurd hyU h0
            · exact hyU
          · intro hxU
            exact ⟨|x|, by simp, hxU⟩
        rw [h_eq]
        exact (continuous_abs.measurable hU.measurableSet).nullMeasurableSet
  obtain ⟨A, hA_closed, hA_eff, hFA_ae, hA_min, J, hJ_cnt, hJ_eq⟩ :=
    exists_essSup_closed_randomSet P F hF_meas
  have h_dir : ∀ s : Finset ℕ, ∃ k : ℕ, ∀ x, (⋃ j ∈ s, F j x) ⊆ F k x := fun _ ↦ ⟨1, by
    intro x y hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨j, -, hjy⟩ := hy
    dsimp only [F] at hjy ⊢
    split_ifs at hjy with h
    · simp only [Set.mem_singleton_iff] at hjy
      simp [hjy]
    · simpa using hjy⟩
  have h_tight : ∀ ε : ℝ, 0 < ε → ∃ C : Set ℝ, IsCompact C ∧
      ∀ n, NullMeasurableSet {x | F n x ⊆ C} P ∧
        P Set.univ - ENNReal.ofReal ε ≤ P {x | F n x ⊆ C} := by
    intro ε _
    refine ⟨Set.Icc (0 : ℝ) 1, isCompact_Icc, fun n ↦ ?_⟩
    have h_sub : Set.Icc (0 : ℝ) 1 ⊆ {x | F n x ⊆ Set.Icc (0 : ℝ) 1} := by
      intro x hx y hy
      dsimp only [F] at hy
      split_ifs at hy
      · simp only [Set.mem_singleton_iff] at hy
        rw [hy]
        exact ⟨le_rfl, zero_le_one⟩
      · rcases hy with rfl | rfl
        · exact ⟨le_rfl, zero_le_one⟩
        · simpa [abs_of_nonneg hx.1] using hx
    have h_compl_null : P {x | F n x ⊆ Set.Icc (0 : ℝ) 1}ᶜ = 0 := by
      have h_sub_compl : {x | F n x ⊆ Set.Icc (0 : ℝ) 1}ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ :=
        Set.compl_subset_compl.mpr h_sub
      refine measure_mono_null h_sub_compl ?_
      simp [P]
    refine ⟨NullMeasurableSet.of_compl (NullMeasurableSet.of_null h_compl_null), ?_⟩
    rw [measure_of_measure_compl_eq_zero h_compl_null]
    exact tsub_le_self
  have hA_cpt : ∀ᵐ x ∂P, IsCompact (A x) :=
    (ae_isCompact_of_essSup_tight P hJ_cnt hJ_eq h_dir h_tight).2
  exact ⟨A, hA_closed, hA_eff, hFA_ae, hA_min, hA_cpt⟩

end RandomSetWitnesses

end PaperLib.MeasureTheory
