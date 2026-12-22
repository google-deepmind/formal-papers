module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.SetTheory.Descriptive.BorelUniformization

import PaperLib.SetTheory.Descriptive.UniversalProjective

/-!
# Proper Closed-Graph Borel Selection, Uniformization, and Baire Sharpness

Foundations under standard Lean axioms for Borel uniformizations and closed-graph measurable
selection on metrizable and Polish Borel spaces, together with a Baire-space sharpness
counterexample showing that closedness of a relation without fiberwise $\sigma$-compactness fails
both Borel projection and Borel uniformization:

1. **Projection injectivity and Lusin–Souslin selector extraction**: for any uniformization
   $S \subseteq U \times V$ of $E \subseteq U \times V$, `Prod.fst` is injective on $S$
   (`Descriptive.IsUniformization.injOn_fst`). When $U$ and $V$ are Polish Borel spaces and $S$ is
   Borel measurable, `Prod.fst '' E` is Borel measurable
   (`Descriptive.IsUniformization.measurableSet_fst_image`) and $S$ induces a unique Borel
   measurable selector $\rho : \mathrm{proj}_U(E) \to V$
   (`Descriptive.IsUniformization.exists_borel_selector`).
2. **Sequential-compactness / proper closed-graph Borel selection**: for a metrizable Borel space
   $U$, a Polish Borel space $V$, and a closed relation $E \subseteq U \times V$ whose fibers along
   convergent base sequences admit convergent subsequences, sliced projections
   $\mathrm{proj}_U(E \cap (U \times F))$ are closed for all closed $F \subseteq V$
   (`Descriptive.isClosed_fst_image_inter_prod_of_isClosed`), vertical sections are compact
   (`Descriptive.isCompact_verticalSection_of_isClosed_of_seqCompact`), the fiber correspondence is
   Effros measurable (`Descriptive.isEffrosMeasurable_verticalSection_of_isClosed_of_seqCompact`),
   and Kuratowski–Ryll-Nardzewski selection yields a Borel measurable selector and Borel
   uniformization (`Descriptive.exists_borel_selector_of_isClosed_of_seqCompact`,
   `Descriptive.exists_isUniformization_of_isClosed_of_seqCompact`), specializing automatically when
   `CompactSpace V` (`Descriptive.exists_borel_selector_of_isClosed_compactSpace`) and on the closed
   unit disk in $\mathbb{R} \times \mathbb{R}$
   (`Descriptive.exists_borel_selector_closedUnitDisk_real`).
3. **Sharpness counterexample on Baire space**: via Cantor diagonalization on the universal closed
   set, there exists a closed subset $E \subseteq (\mathbb{N} \to \mathbb{N}) \times
   (\mathbb{N} \to \mathbb{N})$ (hence Borel with closed vertical sections) whose first-coordinate
   projection is not Borel measurable and which admits no Borel uniformization
   (`Descriptive.exists_isClosed_not_measurableSet_fst_image_baire`).

## Main declarations

- `Descriptive.IsUniformization.injOn_fst`,
  `Descriptive.IsUniformization.measurableSet_fst_image`,
  `Descriptive.IsUniformization.exists_borel_selector`
- `Descriptive.isClosed_fst_image_inter_prod_of_isClosed`,
  `Descriptive.isClosed_fst_image_of_isClosed_of_seqCompact`,
  `Descriptive.measurableSet_fst_image_of_isClosed_of_seqCompact`,
  `Descriptive.isCompact_verticalSection_of_isClosed_of_seqCompact`,
  `Descriptive.isEffrosMeasurable_verticalSection_of_isClosed_of_seqCompact`
- `Descriptive.exists_borel_selector_of_isClosed_of_seqCompact`,
  `Descriptive.exists_isUniformization_of_isClosed_of_seqCompact`,
  `Descriptive.exists_borel_selector_of_isClosed_compactSpace`,
  `Descriptive.exists_isUniformization_of_isClosed_compactSpace`,
  `Descriptive.exists_borel_selector_closedUnitDisk_real`
- `Descriptive.exists_isClosed_not_measurableSet_fst_image_baire`

## References

* Julius Lohmann, Bernhard Schmitzer, Benedikt Wirth, *Formulation of branched transport as
  geometry optimization*, arXiv:2109.07820 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace Topology

namespace Descriptive

/-! ### Projection injectivity and Lusin–Souslin selector extraction -/

section UniformizationSelector

/-- First-coordinate projection `Prod.fst` is injective on any uniformization `S` of `E`. -/
theorem IsUniformization.injOn_fst {U V : Type*} {S E : Set (U × V)} (h : IsUniformization S E) :
    InjOn Prod.fst S := by
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (rfl : u₁ = u₂)
  exact Prod.ext rfl (h.eq_of_mem h₁ h₂)

section PolishUniformization

variable {U V : Type*} [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
  [TopologicalSpace V] [PolishSpace V] [MeasurableSpace V] [BorelSpace V]

/-- By the Lusin–Souslin injective image theorem, if a relation `E ⊆ U × V` between Polish Borel
spaces admits a Borel measurable uniformization `S`, then `Prod.fst '' E` is Borel measurable. -/
theorem IsUniformization.measurableSet_fst_image {S E : Set (U × V)} (h : IsUniformization S E)
    (hS : MeasurableSet S) : MeasurableSet (Prod.fst '' E) := by
  rw [← h.image_fst_eq]
  exact hS.image_of_measurable_injOn measurable_fst h.injOn_fst

/-- Every Borel measurable uniformization `S` of a relation `E ⊆ U × V` between Polish Borel spaces
induces a unique Borel measurable selector `ρ : ↥(Prod.fst '' E) → V` whose graph in `U × V` is
`S`. -/
theorem IsUniformization.exists_borel_selector {S E : Set (U × V)} (h : IsUniformization S E)
    (hS : MeasurableSet S) :
    ∃ ρ : ↥(Prod.fst '' E) → V,
      Prod.fst '' E = Prod.fst '' S ∧
        Measurable ρ ∧
        (∀ u : ↥(Prod.fst '' E), (u.val, ρ u) ∈ S ∧ (u.val, ρ u) ∈ E) ∧
        (∀ (u : ↥(Prod.fst '' E)) (v : V), (u.val, v) ∈ S ↔ v = ρ u) ∧
        ∀ ρ' : ↥(Prod.fst '' E) → V, (∀ u : ↥(Prod.fst '' E), (u.val, ρ' u) ∈ S) → ρ' = ρ := by
  have hex : ∀ u : ↥(Prod.fst '' E), ∃ v : V, (u.val, v) ∈ S := by
    rintro ⟨u, ⟨⟨_, v⟩, hpE, rfl⟩⟩
    exact h.exists_mem ⟨v, hpE⟩
  choose ρ hρS using hex
  have hchar : ∀ (u : ↥(Prod.fst '' E)) (v : V), (u.val, v) ∈ S ↔ v = ρ u := fun u v ↦
    ⟨fun hv ↦ h.eq_of_mem hv (hρS u), fun hv ↦ hv ▸ hρS u⟩
  have hρ_meas : Measurable ρ := by
    intro B hB
    have hpre : ρ ⁻¹' B = Subtype.val ⁻¹' (Prod.fst '' (S ∩ (univ ×ˢ B))) := by
      ext u
      simp only [mem_preimage, mem_image, Prod.exists, mem_inter_iff, mem_prod, mem_univ, true_and,
        exists_and_right, exists_eq_right]
      exact ⟨fun huB ↦ ⟨ρ u, hρS u, huB⟩, fun ⟨v, hvS, hvB⟩ ↦ (hchar u v).mp hvS ▸ hvB⟩
    rw [hpre]
    have himg : MeasurableSet (Prod.fst '' (S ∩ (univ ×ˢ B))) :=
      (hS.inter (MeasurableSet.univ.prod hB)).image_of_measurable_injOn measurable_fst
        (h.injOn_fst.mono inter_subset_left)
    exact measurable_subtypeVal himg
  refine ⟨ρ, h.image_fst_eq.symm, hρ_meas, fun u ↦ ⟨hρS u, h.subset (hρS u)⟩, hchar,
    fun ρ' hρ' ↦ funext fun u ↦ (hchar u (ρ' u)).mp (hρ' u)⟩

end PolishUniformization

end UniformizationSelector

/-! ### Sequential-compactness / proper closed-graph Borel selection -/

section ProperClosedSelection

/-- For a closed subset `E ⊆ U × V` over a metrizable space `U` satisfying sequential fiberwise
compactness along convergent base sequences, `Prod.fst '' (E ∩ (Set.univ ×ˢ F))` is closed in `U`
for every closed subset `F ⊆ V`. -/
theorem isClosed_fst_image_inter_prod_of_isClosed
    {U V : Type*} [TopologicalSpace U] [MetrizableSpace U] [TopologicalSpace V]
    {E : Set (U × V)} (hE : IsClosed E)
    (hseq : ∀ (u : ℕ → U) (v : ℕ → V) (u₀ : U),
      (∀ n, (u n, v n) ∈ E) → Tendsto u atTop (𝓝 u₀) →
        ∃ (v₀ : V) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 v₀))
    {F : Set V} (hF : IsClosed F) :
    IsClosed (Prod.fst '' (E ∩ (univ ×ˢ F))) := by
  refine IsSeqClosed.isClosed fun u u₀ hu_mem hu_lim ↦ ?_
  have hex : ∀ n : ℕ, ∃ v : V, (u n, v) ∈ E ∧ v ∈ F := by
    intro n
    obtain ⟨⟨_, v⟩, ⟨hvE, _, hvF⟩, rfl⟩ := hu_mem n
    exact ⟨v, hvE, hvF⟩
  choose v hv using hex
  obtain ⟨v₀, φ, hφ, hv_lim⟩ := hseq u v u₀ (fun n ↦ (hv n).1) hu_lim
  have hp_lim : Tendsto (fun n ↦ (u (φ n), v (φ n))) atTop (𝓝 (u₀, v₀)) :=
    (hu_lim.comp hφ.tendsto_atTop).prodMk_nhds hv_lim
  have hpE : (u₀, v₀) ∈ E :=
    hE.mem_of_tendsto hp_lim (Eventually.of_forall fun n ↦ (hv (φ n)).1)
  have hv₀F : v₀ ∈ F :=
    hF.mem_of_tendsto hv_lim (Eventually.of_forall fun n ↦ (hv (φ n)).2)
  exact ⟨(u₀, v₀), ⟨hpE, trivial, hv₀F⟩, rfl⟩

/-- Under sequential fiberwise compactness along convergent base sequences, the first-coordinate
projection `Prod.fst '' E` of a closed subset `E ⊆ U × V` over a metrizable space `U` is closed. -/
theorem isClosed_fst_image_of_isClosed_of_seqCompact
    {U V : Type*} [TopologicalSpace U] [MetrizableSpace U] [TopologicalSpace V]
    {E : Set (U × V)} (hE : IsClosed E)
    (hseq : ∀ (u : ℕ → U) (v : ℕ → V) (u₀ : U),
      (∀ n, (u n, v n) ∈ E) → Tendsto u atTop (𝓝 u₀) →
        ∃ (v₀ : V) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 v₀)) :
    IsClosed (Prod.fst '' E) := by
  have heq : E = E ∩ (univ ×ˢ (univ : Set V)) := by ext p; simp
  rw [heq]
  exact isClosed_fst_image_inter_prod_of_isClosed hE hseq isClosed_univ

/-- Under sequential fiberwise compactness along convergent base sequences, the first-coordinate
projection `Prod.fst '' E` of a closed subset `E ⊆ U × V` over a metrizable Borel space `U` is
Borel measurable. -/
theorem measurableSet_fst_image_of_isClosed_of_seqCompact
    {U V : Type*} [TopologicalSpace U] [MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] {E : Set (U × V)} (hE : IsClosed E)
    (hseq : ∀ (u : ℕ → U) (v : ℕ → V) (u₀ : U),
      (∀ n, (u n, v n) ∈ E) → Tendsto u atTop (𝓝 u₀) →
        ∃ (v₀ : V) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 v₀)) :
    MeasurableSet (Prod.fst '' E) :=
  (isClosed_fst_image_of_isClosed_of_seqCompact hE hseq).measurableSet

/-- Under sequential fiberwise compactness along convergent base sequences, every vertical section
`{v : V | (u, v) ∈ E}` of a closed subset `E ⊆ U × V` into a metrizable space `V` is compact. -/
theorem isCompact_verticalSection_of_isClosed_of_seqCompact
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] [MetrizableSpace V]
    {E : Set (U × V)} (hE : IsClosed E)
    (hseq : ∀ (u : ℕ → U) (v : ℕ → V) (u₀ : U),
      (∀ n, (u n, v n) ∈ E) → Tendsto u atTop (𝓝 u₀) →
        ∃ (v₀ : V) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 v₀))
    (u : U) :
    IsCompact {v : V | (u, v) ∈ E} := by
  let _ : MetricSpace V := TopologicalSpace.metrizableSpaceMetric V
  refine IsSeqCompact.isCompact fun v hv ↦ ?_
  obtain ⟨v₀, φ, hφ, hv_lim⟩ := hseq (fun _ ↦ u) v u hv tendsto_const_nhds
  have hp_lim : Tendsto (fun n ↦ (u, v (φ n))) atTop (𝓝 (u, v₀)) :=
    tendsto_const_nhds.prodMk_nhds hv_lim
  exact ⟨v₀, hE.mem_of_tendsto hp_lim (Eventually.of_forall fun n ↦ hv (φ n)), ⟨φ, hφ, hv_lim⟩⟩

/-- Under sequential fiberwise compactness along convergent base sequences, the vertical-section
correspondence `u ↦ {v : V | (u.1, v) ∈ E}` over `↥(Prod.fst '' E)` from a metrizable Borel space
`U` into a metrizable space `V` is Effros measurable. -/
theorem isEffrosMeasurable_verticalSection_of_isClosed_of_seqCompact
    {U V : Type*} [TopologicalSpace U] [MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [MetrizableSpace V]
    {E : Set (U × V)} (hE : IsClosed E)
    (hseq : ∀ (u : ℕ → U) (v : ℕ → V) (u₀ : U),
      (∀ n, (u n, v n) ∈ E) → Tendsto u atTop (𝓝 u₀) →
        ∃ (v₀ : V) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 v₀)) :
    MeasureTheory.IsEffrosMeasurable (fun u : ↥(Prod.fst '' E) ↦ {v : V | (u.val, v) ∈ E}) := by
  rw [MeasureTheory.isEffrosMeasurable_iff]
  intro O hO
  obtain ⟨W, hW_open, hOc_eq⟩ := isGδ_iff_eq_iInter_nat.mp hO.isClosed_compl.isGδ
  have hO_eq : O = ⋃ k : ℕ, (W k)ᶜ := by rw [← compl_compl O, hOc_eq, compl_iInter]
  rw [hO_eq, SetValuedMap.preimage_iUnion]
  refine MeasurableSet.iUnion fun k ↦ ?_
  have hpre : SetValuedMap.preimage (fun u : ↥(Prod.fst '' E) ↦ {v : V | (u.val, v) ∈ E}) (W k)ᶜ =
      Subtype.val ⁻¹' (Prod.fst '' (E ∩ (univ ×ˢ (W k)ᶜ))) := by
    ext u
    simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, mem_inter_iff, mem_ofPred_eq,
      mem_preimage, mem_image, Prod.exists, mem_prod, mem_univ, true_and, exists_and_right,
      exists_eq_right]
  rw [hpre]
  exact measurable_subtypeVal
    (isClosed_fst_image_inter_prod_of_isClosed hE hseq (hW_open k).isClosed_compl).measurableSet

/-- **Proper Closed-Graph Borel Selection Theorem**: let `U` be a metrizable Borel space, let `V`
be a Polish Borel space, and let `E ⊆ U × V` be a closed relation satisfying sequential fiberwise
compactness along convergent base sequences. Then there exist a Borel uniformization `S ⊆ U × V` of
`E` and a Borel measurable selector `ρ : ↥(Prod.fst '' E) → V` whose graph over `Prod.fst '' E` is
`S`. -/
theorem exists_borel_selector_of_isClosed_of_seqCompact
    {U V : Type*} [TopologicalSpace U] [MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [PolishSpace V] [MeasurableSpace V] [BorelSpace V]
    {E : Set (U × V)} (hE : IsClosed E)
    (hseq : ∀ (u : ℕ → U) (v : ℕ → V) (u₀ : U),
      (∀ n, (u n, v n) ∈ E) → Tendsto u atTop (𝓝 u₀) →
        ∃ (v₀ : V) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 v₀)) :
    ∃ (S : Set (U × V)) (ρ : ↥(Prod.fst '' E) → V),
      MeasurableSet S ∧
        IsUniformization S E ∧
        Prod.fst '' E = Prod.fst '' S ∧
        Measurable ρ ∧
        (∀ u : ↥(Prod.fst '' E), (u.val, ρ u) ∈ S ∧ (u.val, ρ u) ∈ E) ∧
        ∀ (u : ↥(Prod.fst '' E)) (v : V), (u.val, v) ∈ S ↔ v = ρ u := by
  let D : Set U := Prod.fst '' E
  have hD : MeasurableSet D := measurableSet_fst_image_of_isClosed_of_seqCompact hE hseq
  let Φ : ↥D → Set V := fun u ↦ {v : V | (u.val, v) ∈ E}
  have hΦ_ne : ∀ u : ↥D, (Φ u).Nonempty := by
    rintro ⟨u, ⟨⟨_, v⟩, hpE, rfl⟩⟩
    exact ⟨v, hpE⟩
  have hΦ_closed : ∀ u : ↥D, IsClosed (Φ u) := fun u ↦
    hE.preimage (continuous_const.prodMk continuous_id)
  have hΦ_effros : MeasureTheory.IsEffrosMeasurable Φ :=
    isEffrosMeasurable_verticalSection_of_isClosed_of_seqCompact hE hseq
  obtain ⟨ρ, hρ_sel⟩ :=
    MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable
      hΦ_ne hΦ_closed hΦ_effros
  obtain ⟨hρ_meas, hρ_mem⟩ := MeasureTheory.isEverywhereMeasurableSelection_iff.mp hρ_sel
  let S : Set (U × V) := {p : U × V | ∃ hu : p.1 ∈ D, p.2 = ρ ⟨p.1, hu⟩}
  have hS_meas : MeasurableSet S := by
    let G : Set (↥D × V) := (fun q : ↥D × V ↦ (q.2, ρ q.1)) ⁻¹' diagonal V
    have hG_meas : MeasurableSet G :=
      (measurable_snd.prodMk (hρ_meas.comp measurable_fst)) isClosed_diagonal.measurableSet
    have himg : Prod.map (Subtype.val : ↥D → U) (id : V → V) '' G = S := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨⟨u, hu⟩, v⟩, hvG, rfl⟩
        exact ⟨hu, hvG⟩
      · rintro ⟨u, v⟩ ⟨hu, hv⟩
        exact ⟨(⟨u, hu⟩, v), hv, rfl⟩
    rw [← himg]
    exact ((MeasurableEmbedding.subtypeVal hD).prodMap MeasurableEmbedding.id).measurableSet_image
      |>.mpr hG_meas
  have hS_unif : IsUniformization S E := by
    rw [isUniformization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      dsimp only at hu hv
      rw [hv]
      exact hρ_mem ⟨u, hu⟩
    · rintro u ⟨v, huv⟩
      have hu : u ∈ D := ⟨(u, v), huv, rfl⟩
      exact ⟨ρ ⟨u, hu⟩, hu, rfl⟩
    · rintro u v₁ v₂ ⟨hu₁, hv₁⟩ ⟨_, hv₂⟩
      dsimp only at hu₁ hv₁ hv₂
      exact hv₁.trans hv₂.symm
  refine ⟨S, ρ, hS_meas, hS_unif, hS_unif.image_fst_eq.symm, hρ_meas,
    fun u ↦ ⟨⟨u.property, rfl⟩, hρ_mem u⟩, fun u v ↦ ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨u.property, hv⟩⟩⟩

/-- **Proper Closed-Graph Borel Uniformization**: under sequential fiberwise compactness along
convergent base sequences, every closed relation `E ⊆ U × V` from a metrizable Borel space `U` to a
Polish Borel space `V` has Borel measurable projection `Prod.fst '' E` and admits a Borel
measurable uniformization `S ⊆ E`. -/
theorem exists_isUniformization_of_isClosed_of_seqCompact
    {U V : Type*} [TopologicalSpace U] [MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [PolishSpace V] [MeasurableSpace V] [BorelSpace V]
    {E : Set (U × V)} (hE : IsClosed E)
    (hseq : ∀ (u : ℕ → U) (v : ℕ → V) (u₀ : U),
      (∀ n, (u n, v n) ∈ E) → Tendsto u atTop (𝓝 u₀) →
        ∃ (v₀ : V) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 v₀)) :
    MeasurableSet (Prod.fst '' E) ∧
      ∃ S : Set (U × V), MeasurableSet S ∧ IsUniformization S E := by
  obtain ⟨S, _, hS_meas, hS_unif, _, _, _, _⟩ :=
    exists_borel_selector_of_isClosed_of_seqCompact hE hseq
  exact ⟨measurableSet_fst_image_of_isClosed_of_seqCompact hE hseq, S, hS_meas, hS_unif⟩

/-- **Compact-Codomain Closed-Graph Borel Selection**: when `V` is a compact Polish Borel space,
every closed subset `E ⊆ U × V` over a metrizable Borel space `U` admits a Borel uniformization `S`
and a Borel measurable selector `ρ : ↥(Prod.fst '' E) → V`. -/
theorem exists_borel_selector_of_isClosed_compactSpace
    {U V : Type*} [TopologicalSpace U] [MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [PolishSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {E : Set (U × V)} (hE : IsClosed E) :
    ∃ (S : Set (U × V)) (ρ : ↥(Prod.fst '' E) → V),
      MeasurableSet S ∧
        IsUniformization S E ∧
        Prod.fst '' E = Prod.fst '' S ∧
        Measurable ρ ∧
        (∀ u : ↥(Prod.fst '' E), (u.val, ρ u) ∈ S ∧ (u.val, ρ u) ∈ E) ∧
        ∀ (u : ↥(Prod.fst '' E)) (v : V), (u.val, v) ∈ S ↔ v = ρ u := by
  refine exists_borel_selector_of_isClosed_of_seqCompact hE fun _ v _ _ _ ↦ ?_
  obtain ⟨v₀, -, φ, hφ, hv_lim⟩ := isCompact_univ.tendsto_subseq fun n ↦ mem_univ (v n)
  exact ⟨v₀, φ, hφ, hv_lim⟩

/-- **Compact-Codomain Closed-Graph Borel Uniformization**: when `V` is a compact Polish Borel
space, every closed subset `E ⊆ U × V` over a metrizable Borel space `U` has Borel measurable
projection `Prod.fst '' E` and admits a Borel uniformization `S ⊆ E`. -/
theorem exists_isUniformization_of_isClosed_compactSpace
    {U V : Type*} [TopologicalSpace U] [MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [PolishSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {E : Set (U × V)} (hE : IsClosed E) :
    MeasurableSet (Prod.fst '' E) ∧
      ∃ S : Set (U × V), MeasurableSet S ∧ IsUniformization S E := by
  obtain ⟨S, _, hS_meas, hS_unif, _, _, _, _⟩ := exists_borel_selector_of_isClosed_compactSpace hE
  have hclosed : IsClosed (Prod.fst '' E) :=
    isClosed_fst_image_of_isClosed_of_seqCompact hE fun _ v _ _ _ ↦ by
      obtain ⟨v₀, -, φ, hφ, hv_lim⟩ := isCompact_univ.tendsto_subseq fun n ↦ mem_univ (v n)
      exact ⟨v₀, φ, hφ, hv_lim⟩
  exact ⟨hclosed.measurableSet, S, hS_meas, hS_unif⟩

/-- Concrete positive witness on the nontrivial non-compact Polish carrier `ℝ × ℝ`: the closed
unit disk `{(x, y) : ℝ × ℝ | x ^ 2 + y ^ 2 ≤ 1}` satisfies sequential fiberwise compactness,
projects onto `Set.Icc (-1 : ℝ) 1`, and admits a Borel uniformization and Borel selector. -/
theorem exists_borel_selector_closedUnitDisk_real :
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
    IsClosed E ∧
      Prod.fst '' E = Icc (-1 : ℝ) 1 ∧
      ∃ (S : Set (ℝ × ℝ)) (ρ : ↥(Prod.fst '' E) → ℝ),
        MeasurableSet S ∧
          IsUniformization S E ∧
          Measurable ρ ∧
          ∀ u : ↥(Prod.fst '' E), (u.val, ρ u) ∈ S ∧ (u.val, ρ u) ∈ E := by
  intro E
  have hE : IsClosed E :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hdom : Prod.fst '' E = Icc (-1 : ℝ) 1 := by
    ext x
    simp only [E, mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_ofPred_eq,
      mem_Icc]
    refine ⟨fun ⟨y, hxy⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ⟨0, ?_⟩⟩
    · have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
      exact ⟨by nlinarith, by nlinarith⟩
    · nlinarith
  have hseq : ∀ (u : ℕ → ℝ) (v : ℕ → ℝ) (u₀ : ℝ),
      (∀ n, (u n, v n) ∈ E) → Tendsto u atTop (𝓝 u₀) →
        ∃ (v₀ : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 v₀) := by
    intro u v _ huv _
    have hv_mem : ∀ n, v n ∈ Icc (-1 : ℝ) 1 := by
      intro n
      have hvn : (u n) ^ 2 + (v n) ^ 2 ≤ 1 := huv n
      have hv2 : (v n) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u n)]
      exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨v₀, -, φ, hφ, hv_lim⟩ := isCompact_Icc.tendsto_subseq hv_mem
    exact ⟨v₀, φ, hφ, hv_lim⟩
  obtain ⟨S, ρ, hS_meas, hS_unif, _, hρ_meas, hρ_mem, _⟩ :=
    exists_borel_selector_of_isClosed_of_seqCompact hE hseq
  exact ⟨hE, hdom, S, ρ, hS_meas, hS_unif, hρ_meas, hρ_mem⟩

end ProperClosedSelection

/-! ### Sharpness counterexample on Baire space -/

section BaireSharpness

/-- **Sharpness of $\sigma$-compact sections on Baire space**: there exists a closed subset
`E ⊆ (ℕ → ℕ) × (ℕ → ℕ)` (hence Borel measurable with closed vertical sections) whose
first-coordinate projection `Prod.fst '' E` is not Borel measurable and which admits no Borel
measurable uniformization `S ⊆ E`. -/
theorem exists_isClosed_not_measurableSet_fst_image_baire :
    ∃ E : Set ((ℕ → ℕ) × (ℕ → ℕ)),
      IsClosed E ∧
        (∀ u : ℕ → ℕ, IsClosed {v : ℕ → ℕ | (u, v) ∈ E}) ∧
        ¬ MeasurableSet (Prod.fst '' E) ∧
        ¬ ∃ S : Set ((ℕ → ℕ) × (ℕ → ℕ)), MeasurableSet S ∧ IsUniformization S E := by
  obtain ⟨E, hE_closed, hE_proj⟩ :=
    isProjectiveSigma_one_iff.mp (isProjectiveSigma_compl_diagonalProjectivePi 1)
  have hnot_meas : ¬ MeasurableSet (Prod.fst '' E) := by
    intro hmeas
    have hpi : IsProjectivePi 1 (Prod.fst '' E) := hmeas.isProjectiveDelta_one.isProjectivePi
    rw [← hE_proj] at hpi
    exact not_isProjectivePi_compl_diagonalProjectivePi 1 hpi
  refine ⟨E, hE_closed, fun u ↦ hE_closed.preimage (continuous_const.prodMk continuous_id),
    hnot_meas, ?_⟩
  rintro ⟨S, hS_meas, hS_unif⟩
  exact hnot_meas (hS_unif.measurableSet_fst_image hS_meas)

end BaireSharpness

end Descriptive
