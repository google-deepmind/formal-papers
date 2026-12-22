module

public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Finite-Image Corestriction of Statistics and Functionals

Finite-image restrictions `InformationTheory.StatImage` and `InformationTheory.FunctionalImage` of
statistics and real-valued functionals on finite spaces, canonical measurable retractions onto
finite images, invariance and finiteness of mutual information under finite-image corestriction,
and the almost-everywhere deterministic characterization of vanishing conditional Shannon entropy.

## Main declarations

- `InformationTheory.StatImage`, `InformationTheory.restrictStat`,
  `InformationTheory.restrictStat_def`, `InformationTheory.coe_restrictStat`,
  `InformationTheory.val_comp_restrictStat`, `InformationTheory.surjective_restrictStat`:
  finite-image corestriction of statistics on finite spaces.
- `InformationTheory.FunctionalImage`, `InformationTheory.restrictToImage`,
  `InformationTheory.restrictToImage_def`, `InformationTheory.coe_restrictToImage`,
  `InformationTheory.surjective_restrictToImage`: finite-image corestriction of real-valued
  functionals.
- `InformationTheory.measurable_of_eq_const_outside_finset`, `InformationTheory.retractStat`,
  `InformationTheory.retractStat_def`, `InformationTheory.retractStat_apply_of_mem`,
  `InformationTheory.retractStat_apply_of_not_mem`, `InformationTheory.measurable_retractStat`,
  `InformationTheory.retractStat_comp_self`: canonical measurable retraction onto `StatImage`.
- `InformationTheory.mutualInfoRV_comp_eq_restrictStat`,
  `InformationTheory.mutualInfoRV_comp_ne_top`,
  `InformationTheory.mutualInfoRV_comp_real_eq_restrictToImage`,
  `InformationTheory.mutualInfoRV_comp_real_ne_top`,
  `InformationTheory.condEntropyRVReal_restrictToImage_eq_zero_iff`: mutual information invariance,
  finiteness, and almost-everywhere deterministic characterization of vanishing conditional entropy.

## References

* Piotr Frydrych, *The Preisach Extremum Stack is a Shannon-Minimal Sufficient Statistic for
  Rate-Independent Functionals*, arXiv:2606.04784 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section FiniteImageRestriction

variable {X Y : Type*} [Fintype X]

/-- The finite image `{y : Y // y ∈ Finset.univ.image s}` of a statistic `s : X → Y` on a
finite space `X`. -/
abbrev StatImage (s : X → Y) : Type _ :=
  {y : Y // y ∈ @Finset.image X Y (Classical.decEq Y) s Finset.univ}

instance instNonemptyStatImage [Nonempty X] (s : X → Y) : Nonempty (StatImage s) :=
  by classical exact ⟨⟨s (Classical.arbitrary X), Finset.mem_image_of_mem s (Finset.mem_univ _)⟩⟩

noncomputable instance instDecidableEqStatImage (s : X → Y) : DecidableEq (StatImage s) :=
  @Subtype.instDecidableEq _ _ (Classical.decEq Y)

/-- Restriction of a statistic `s : X → Y` to its finite image `StatImage s`. -/
def restrictStat (s : X → Y) (x : X) : StatImage s :=
  by classical exact ⟨s x, Finset.mem_image_of_mem s (Finset.mem_univ x)⟩

/-- Definitional unfolding of `restrictStat`. -/
theorem restrictStat_def (s : X → Y) (x : X) :
    restrictStat s x =
      (by classical exact ⟨s x, Finset.mem_image_of_mem s (Finset.mem_univ x)⟩) :=
  rfl

/-- Coercing `restrictStat s x` back to `Y` recovers `s x`. -/
@[simp, grind =]
theorem coe_restrictStat (s : X → Y) (x : X) : (restrictStat s x : Y) = s x :=
  rfl

/-- Composition of `Subtype.val` with `restrictStat s` equals `s`. -/
@[simp]
theorem val_comp_restrictStat (s : X → Y) : Subtype.val ∘ restrictStat s = s :=
  rfl

/-- `restrictStat s : X → StatImage s` is surjective. -/
theorem surjective_restrictStat (s : X → Y) : Function.Surjective (restrictStat s) := by
  classical
  rintro ⟨y, hy⟩
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨x, rfl⟩

/-- The finite image `{y : ℝ // y ∈ Finset.univ.image F}` of a real-valued functional `F : X → ℝ`
on a finite space `X`. -/
abbrev FunctionalImage (F : X → ℝ) : Type :=
  StatImage F

/-- Restriction of a real-valued functional `F : X → ℝ` to its finite image `FunctionalImage F`. -/
abbrev restrictToImage (F : X → ℝ) : X → FunctionalImage F :=
  restrictStat F

/-- Definitional unfolding of `restrictToImage`. -/
theorem restrictToImage_def (F : X → ℝ) (x : X) :
    restrictToImage F x =
      (by classical exact ⟨F x, Finset.mem_image_of_mem F (Finset.mem_univ x)⟩) :=
  rfl

/-- Coercing `restrictToImage F x` back to `ℝ` recovers `F x`. -/
@[simp, grind =]
theorem coe_restrictToImage (F : X → ℝ) (x : X) : (restrictToImage F x : ℝ) = F x :=
  rfl

/-- `restrictToImage F : X → FunctionalImage F` is surjective. -/
theorem surjective_restrictToImage (F : X → ℝ) : Function.Surjective (restrictToImage F) :=
  surjective_restrictStat F

end FiniteImageRestriction

section MeasureAndEntropyHelpers

/-- Any function into a measurable space that is constant outside a finite set in a measurable
singleton space is measurable. -/
theorem measurable_of_eq_const_outside_finset {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (K : Finset α) (b₀ : β) (f : α → β)
    (hf : ∀ a ∉ K, f a = b₀) : Measurable f := by
  intro s _
  by_cases hb₀ : b₀ ∈ s
  · rw [← MeasurableSet.compl_iff, ← Set.preimage_compl]
    refine Set.Finite.measurableSet ((Finset.finite_toSet K).subset fun a ha ↦ ?_)
    by_contra haK
    exact ha (by simpa [hf a haK] using hb₀)
  · refine Set.Finite.measurableSet ((Finset.finite_toSet K).subset fun a ha ↦ ?_)
    by_contra haK
    exact hb₀ (by simpa [hf a haK] using ha)

/-- Canonical retraction from `Y` onto `StatImage s` for a statistic `s : X → Y` on a nonempty
finite space `X`. -/
noncomputable def retractStat {X Y : Type*} [Fintype X] [Nonempty X] (s : X → Y)
    (y : Y) : StatImage s :=
  by
    classical
    exact if hy : y ∈ Finset.univ.image s then ⟨y, hy⟩
      else restrictStat s (Classical.arbitrary X)

/-- Definitional unfolding of `retractStat`. -/
theorem retractStat_def {X Y : Type*} [Fintype X] [Nonempty X] (s : X → Y) (y : Y) :
    retractStat s y =
      (by
        classical
        exact if hy : y ∈ Finset.univ.image s then ⟨y, hy⟩
          else restrictStat s (Classical.arbitrary X)) :=
  rfl

/-- Evaluation of `retractStat s` at a point in the image of `s`. -/
theorem retractStat_apply_of_mem {X Y : Type*} [Fintype X] [Nonempty X] (s : X → Y) {y : Y}
    (hy : y ∈ @Finset.image X Y (Classical.decEq Y) s Finset.univ) :
    retractStat s y = ⟨y, hy⟩ := by
  classical
  dsimp only [retractStat]
  rw [dite_eq_left hy]

/-- Evaluation of `retractStat s` outside the image of `s`. -/
theorem retractStat_apply_of_not_mem {X Y : Type*} [Fintype X] [Nonempty X] (s : X → Y) {y : Y}
    (hy : y ∉ @Finset.image X Y (Classical.decEq Y) s Finset.univ) :
    retractStat s y = restrictStat s (Classical.arbitrary X) := by
  classical
  dsimp only [retractStat]
  rw [dite_eq_right hy]

/-- The retraction `retractStat s : Y → StatImage s` is measurable on any measurable singleton
space `Y`. -/
theorem measurable_retractStat {X Y : Type*} [Fintype X] [Nonempty X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (s : X → Y) : Measurable (retractStat s) := by
  classical
  refine measurable_of_eq_const_outside_finset (Finset.univ.image s)
    (restrictStat s (Classical.arbitrary X)) (retractStat s) fun y hy ↦ ?_
  exact retractStat_apply_of_not_mem s hy

/-- Composing `retractStat s` with `s` recovers `restrictStat s`. -/
@[simp]
theorem retractStat_comp_self {X Y : Type*} [Fintype X] [Nonempty X] (s : X → Y) :
    retractStat s ∘ s = restrictStat s := by
  classical
  ext x
  have hx : s x ∈ Finset.univ.image s := Finset.mem_image_of_mem s (Finset.mem_univ x)
  exact congrArg Subtype.val (retractStat_apply_of_mem s hx)

private lemma mutualInfoRV_comp_le_of_isFiniteMeasure {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P] {f : α → γ} {g : β → δ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hf : Measurable f) (hg : Measurable g) :
    mutualInfoRV (f ∘ X) (g ∘ Y) P ≤ mutualInfoRV X Y P := by
  set ρ : Measure (α × β) := P.map fun ω ↦ (X ω, Y ω)
  have hmap : (P.map fun ω ↦ (f (X ω), g (Y ω))) = ρ.map (Prod.map f g) := by
    rw [AEMeasurable.map_map_of_aemeasurable (hf.prodMap hg).aemeasurable (hX.prodMk hY)]
    rfl
  have hfst : (ρ.map (Prod.map f g)).fst = ρ.fst.map f := by
    rw [Measure.fst, Measure.map_map measurable_fst (hf.prodMap hg),
      show Prod.fst ∘ Prod.map f g = f ∘ Prod.fst from rfl, ← Measure.map_map hf measurable_fst,
      ← Measure.fst]
  have hsnd : (ρ.map (Prod.map f g)).snd = ρ.snd.map g := by
    rw [Measure.snd, Measure.map_map measurable_snd (hf.prodMap hg),
      show Prod.snd ∘ Prod.map f g = g ∘ Prod.snd from rfl, ← Measure.map_map hg measurable_snd,
      ← Measure.snd]
  rw [mutualInfoRV_def, mutualInfoRV_def]
  change mutualInfo (P.map fun ω ↦ (f (X ω), g (Y ω))) ≤ mutualInfo ρ
  rw [hmap, mutualInfo_def, mutualInfo_def, hfst, hsnd, Measure.map_prod_map _ _ hf hg]
  exact klDiv_map_le ρ (ρ.fst.prod ρ.snd) (hf.prodMap hg)

/-- Mutual information between `U : Ω → X` and `s ∘ U : Ω → Y'` is invariant under restricting
`s` to its finite image `StatImage s`. -/
theorem mutualInfoRV_comp_eq_restrictStat {Ω X Y' : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y'] [MeasurableSingletonClass Y']
    (s : X → Y') {U : Ω → X} {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) :
    mutualInfoRV U (s ∘ U) P = mutualInfoRV U (restrictStat s ∘ U) P := by
  by_cases hX : Nonempty X
  · have hs : Measurable s := Measurable.of_discrete
    have hrs : Measurable (restrictStat s) := Measurable.of_discrete
    have hle₁ : mutualInfoRV U (s ∘ U) P ≤ mutualInfoRV U (restrictStat s ∘ U) P := by
      have hcomp : (s ∘ U) = Subtype.val ∘ (restrictStat s ∘ U) := rfl
      rw [hcomp]
      exact mutualInfoRV_comp_le_of_isFiniteMeasure hU (hrs.comp_aemeasurable hU) measurable_id
        measurable_subtypeVal
    have hle₂ : mutualInfoRV U (restrictStat s ∘ U) P ≤ mutualInfoRV U (s ∘ U) P := by
      have hcomp : (restrictStat s ∘ U) = retractStat s ∘ (s ∘ U) := by
        rw [← Function.comp_assoc, retractStat_comp_self]
      rw [hcomp]
      exact mutualInfoRV_comp_le_of_isFiniteMeasure hU (hs.comp_aemeasurable hU) measurable_id
        (measurable_retractStat s)
    exact le_antisymm hle₁ hle₂
  · rw [not_nonempty_iff] at hX
    have hΩ : IsEmpty Ω := ⟨fun ω ↦ hX.false (U ω)⟩
    have hP0 : P = 0 := Measure.eq_zero_of_isEmpty P
    simp [hP0, mutualInfoRV_def]

/-- Mutual information between `U : Ω → X` and `s ∘ U : Ω → Y'` is finite for any finite
measure `P`. -/
theorem mutualInfoRV_comp_ne_top {Ω X Y' : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y'] [MeasurableSingletonClass Y']
    (s : X → Y') (U : Ω → X) (P : Measure Ω) [IsFiniteMeasure P] :
    mutualInfoRV U (s ∘ U) P ≠ ∞ := by
  let _ : Fintype X := Fintype.ofFinite X
  by_cases hU : AEMeasurable U P
  · rw [mutualInfoRV_comp_eq_restrictStat s hU]
    exact mutualInfoRV_ne_top_of_fintype U (restrictStat s ∘ U) P
  · rcases eq_or_ne P 0 with rfl | hP
    · simp [mutualInfoRV_def]
    · have hnot : ¬ AEMeasurable (fun ω ↦ (U ω, (s ∘ U) ω)) P := fun h ↦
        hU (measurable_fst.comp_aemeasurable h)
      rw [mutualInfoRV_def, Measure.map_of_not_aemeasurable_of_ne_zero hnot hP]
      let z := @Classical.ofNonempty _ (Measure.nonempty_of_not_aemeasurable hnot)
      have hfst : (Measure.dirac z).fst = Measure.dirac z.1 :=
        Measure.map_dirac (f := Prod.fst) z
      have hsnd : (Measure.dirac z).snd = Measure.dirac z.2 :=
        Measure.map_dirac (f := Prod.snd) z
      rw [mutualInfo_def, hfst, hsnd, Measure.dirac_prod_dirac, klDiv_self]
      simp

/-- Mutual information between `U : Ω → X` and `fun ω ↦ F (U ω)` equals the mutual information
with the finite-image restriction `fun ω ↦ restrictToImage F (U ω)`. -/
theorem mutualInfoRV_comp_real_eq_restrictToImage {Ω X : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (F : X → ℝ) {U : Ω → X} {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) :
    mutualInfoRV U (fun ω ↦ F (U ω)) P =
      mutualInfoRV U (fun ω ↦ restrictToImage F (U ω)) P :=
  mutualInfoRV_comp_eq_restrictStat F hU

/-- Mutual information between `U : Ω → X` and `fun ω ↦ F (U ω)` is finite for any finite
measure `P`. -/
theorem mutualInfoRV_comp_real_ne_top {Ω X : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (F : X → ℝ) (U : Ω → X) (P : Measure Ω) [IsFiniteMeasure P] :
    mutualInfoRV U (fun ω ↦ F (U ω)) P ≠ ∞ :=
  mutualInfoRV_comp_ne_top F U P

/-- Vanishing conditional Shannon entropy between finite-alphabet random variables `U` and `S` is
equivalent to `U` agreeing `P`-almost everywhere with a deterministic function `Φ ∘ S`. -/
theorem condEntropyRVReal_eq_zero_iff_ae_eq {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {S : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) :
    condEntropyRVReal U S P = 0 ↔ ∃ Φ : Y → X, U =ᵐ[P] (Φ ∘ S) := by
  have hΩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hx₀ : Nonempty X := ⟨U (Classical.arbitrary Ω)⟩
  constructor
  · intro h0
    rw [condEntropyRVReal_eq_zero_iff hU hS] at h0
    have hΦ_ex : ∀ y : Y, ∃ x : X, P.map S {y} ≠ 0 →
        P.map (fun ω ↦ (U ω, S ω)) {(x, y)} = P.map S {y} := fun y ↦ by
      by_cases hy : P.map S {y} = 0
      · exact ⟨Classical.arbitrary X, fun hne ↦ absurd hy hne⟩
      · obtain ⟨x, hx⟩ := h0 y hy
        exact ⟨x, fun _ ↦ hx⟩
    choose Φ hΦ using hΦ_ex
    refine ⟨Φ, ?_⟩
    set U₀ := hU.mk U
    set S₀ := hS.mk S
    have hU₀_meas : Measurable U₀ := hU.measurable_mk
    have hS₀_meas : Measurable S₀ := hS.measurable_mk
    have hU₀_ae : U =ᵐ[P] U₀ := hU.ae_eq_mk
    have hS₀_ae : S =ᵐ[P] S₀ := hS.ae_eq_mk
    have hnull_y : ∀ y : Y, P (S₀ ⁻¹' {y} \ (U₀ ⁻¹' {Φ y} ∩ S₀ ⁻¹' {y})) = 0 := by
      intro y
      have hAm : MeasurableSet (S₀ ⁻¹' {y}) := hS₀_meas (measurableSet_singleton y)
      have hBm : MeasurableSet (U₀ ⁻¹' {Φ y} ∩ S₀ ⁻¹' {y}) :=
        (hU₀_meas (measurableSet_singleton (Φ y))).inter hAm
      rw [measure_sdiff Set.inter_subset_right hBm.nullMeasurableSet (measure_ne_top P _)]
      by_cases hy : P.map S {y} = 0
      · have hS₀y : P (S₀ ⁻¹' {y}) = 0 := by
          rw [← Measure.map_apply hS₀_meas (measurableSet_singleton y), ← Measure.map_congr hS₀_ae,
            hy]
        rw [hS₀y, zero_tsub]
      · have hmap_eq := hΦ y hy
        rw [Measure.map_congr (hU₀_ae.prodMk hS₀_ae),
          Measure.map_apply (hU₀_meas.prodMk hS₀_meas) (measurableSet_singleton (Φ y, y)),
          Measure.map_congr hS₀_ae, Measure.map_apply hS₀_meas (measurableSet_singleton y)]
          at hmap_eq
        have hpre : (fun ω ↦ (U₀ ω, S₀ ω)) ⁻¹' {(Φ y, y)} =
            U₀ ⁻¹' {Φ y} ∩ S₀ ⁻¹' {y} := by
          ext ω
          simp
        rw [hpre] at hmap_eq
        rw [hmap_eq, tsub_self]
    have hsub : {ω : Ω | U₀ ω ≠ Φ (S₀ ω)} ⊆
        ⋃ y : Y, (S₀ ⁻¹' {y} \ (U₀ ⁻¹' {Φ y} ∩ S₀ ⁻¹' {y})) := by
      intro ω hω
      refine Set.mem_iUnion.2 ⟨S₀ ω, rfl, fun hmem ↦ hω hmem.1⟩
    have hU₀S₀_ae : U₀ =ᵐ[P] (Φ ∘ S₀) := by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null hsub (measure_iUnion_null hnull_y)
    filter_upwards [hU₀_ae, hS₀_ae, hU₀S₀_ae] with ω h1 h2 h3
    rw [h1, h3, Function.comp_apply, ← h2]
    rfl
  · rintro ⟨Φ, hΦ⟩
    have hΦ_meas : Measurable Φ := Measurable.of_discrete
    have hjoint : (fun ω ↦ (U ω, S ω)) =ᵐ[P] (fun ω ↦ ((Φ ∘ S) ω, S ω)) := by
      filter_upwards [hΦ] with ω hω
      exact Prod.ext hω rfl
    rw [condEntropyRVReal_def, Measure.map_congr hjoint, ← condEntropyRVReal_def]
    exact condEntropyRVReal_comp_self hΦ_meas hS

/-- Vanishing conditional Shannon entropy of `restrictToImage F ∘ U` given `S` is equivalent to
`F ∘ U` agreeing `P`-almost everywhere with a deterministic function of `S`. -/
theorem condEntropyRVReal_restrictToImage_eq_zero_iff {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (F : X → ℝ) {U : Ω → X} {S : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) :
    condEntropyRVReal (fun ω ↦ restrictToImage F (U ω)) S P = 0 ↔
      ∃ g : Y → ℝ, (fun ω ↦ F (U ω)) =ᵐ[P] (fun ω ↦ g (S ω)) := by
  have hΩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hx₀ : Nonempty X := ⟨U (Classical.arbitrary Ω)⟩
  have hU' : AEMeasurable (fun ω ↦ restrictToImage F (U ω)) P :=
    (Measurable.of_discrete (f := restrictToImage F)).comp_aemeasurable hU
  rw [condEntropyRVReal_eq_zero_iff_ae_eq hU' hS]
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨fun y ↦ (Φ y : ℝ), ?_⟩
    filter_upwards [hΦ] with ω hω
    exact congrArg Subtype.val hω
  · rintro ⟨g, hg⟩
    refine ⟨retractStat F ∘ g, ?_⟩
    filter_upwards [hg] with ω hω
    change restrictToImage F (U ω) = retractStat F (g (S ω))
    rw [← hω]
    exact (congrFun (retractStat_comp_self F) (U ω)).symm

end MeasureAndEntropyHelpers

end InformationTheory

end
