module

public import PaperLib.SetTheory.Descriptive.ArseninKunugui.Pillar

import PaperLib.SetTheory.Descriptive.ArseninKunugui.ProperSelection

/-!
# Standard Borel Selection Corollaries of the Arsenin–Kunugui Theorem

Standard consequences of `Descriptive.arsenin_kunugui_uniformization` on
Polish Borel spaces $U$ and $V$:

1. **Borel measurability of first-coordinate projections**:
   `Descriptive.measurableSet_fst_image_of_isSigmaCompact_sections`.
2. **Unique Borel measurable selector over $\mathrm{proj}_U(E)$**:
   `Descriptive.exists_borel_selector_of_isSigmaCompact_sections`, combining
   `Descriptive.arsenin_kunugui_uniformization` with Lusin–Souslin selector extraction
   (`Descriptive.IsUniformization.exists_borel_selector`).
3. **Global Borel measurable selector on $U$**:
   `Descriptive.exists_global_borel_selector_of_isSigmaCompact_sections` under `[Nonempty V]`.
4. **Compact-section and $\sigma$-compact-codomain specializations and contrapositive**:
   `Descriptive.arsenin_kunugui_of_isCompact_sections`,
   `Descriptive.exists_borel_selector_of_isCompact_sections`,
   `Descriptive.arsenin_kunugui_of_sigmaCompactSpace` (for closed vertical sections in a
   $\sigma$-compact Polish space $V$), and
   `Descriptive.exists_not_isSigmaCompact_section_of_not_measurableSet_fst_image`.

## Main declarations

- `Descriptive.measurableSet_fst_image_of_isSigmaCompact_sections`
- `Descriptive.exists_borel_selector_of_isSigmaCompact_sections`
- `Descriptive.exists_global_borel_selector_of_isSigmaCompact_sections`
- `Descriptive.arsenin_kunugui_of_isCompact_sections`,
  `Descriptive.exists_borel_selector_of_isCompact_sections`,
  `Descriptive.arsenin_kunugui_of_sigmaCompactSpace`,
  `Descriptive.exists_not_isSigmaCompact_section_of_not_measurableSet_fst_image`

## References

* Julius Lohmann, Bernhard Schmitzer, Benedikt Wirth, *Formulation of branched transport as
  geometry optimization*, arXiv:2109.07820 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set

namespace Descriptive

section PolishCorollaries

variable {U V : Type*} [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
  [TopologicalSpace V] [PolishSpace V] [MeasurableSpace V] [BorelSpace V]

/-- **Arsenin–Kunugui Borel Projection Corollary**: if `E ⊆ U × V` is Borel measurable in a
product of Polish Borel spaces and every vertical section `{v : V | (u, v) ∈ E}` is
$\sigma$-compact, then `Prod.fst '' E` is Borel measurable in `U`. -/
theorem measurableSet_fst_image_of_isSigmaCompact_sections
    {E : Set (U × V)} (hE : MeasurableSet E)
    (hsec : ∀ u : U, IsSigmaCompact {v : V | (u, v) ∈ E}) :
    MeasurableSet (Prod.fst '' E) :=
  (arsenin_kunugui_uniformization hE hsec).1

/-- **Arsenin–Kunugui Borel Selector Corollary**: if `E ⊆ U × V` is Borel measurable in a
product of Polish Borel spaces and every vertical section `{v : V | (u, v) ∈ E}` is
$\sigma$-compact, then there exist a Borel measurable uniformization `S ⊆ E` and a unique Borel
measurable selector `ρ : ↥(Prod.fst '' E) → V` whose graph in `U × V` is `S`. -/
theorem exists_borel_selector_of_isSigmaCompact_sections
    {E : Set (U × V)} (hE : MeasurableSet E)
    (hsec : ∀ u : U, IsSigmaCompact {v : V | (u, v) ∈ E}) :
    ∃ (S : Set (U × V)) (ρ : ↥(Prod.fst '' E) → V),
      MeasurableSet S ∧
        IsUniformization S E ∧
        Prod.fst '' E = Prod.fst '' S ∧
        Measurable ρ ∧
        (∀ u : ↥(Prod.fst '' E), (u.val, ρ u) ∈ S ∧ (u.val, ρ u) ∈ E) ∧
        (∀ (u : ↥(Prod.fst '' E)) (v : V), (u.val, v) ∈ S ↔ v = ρ u) ∧
        ∀ ρ' : ↥(Prod.fst '' E) → V,
          (∀ u : ↥(Prod.fst '' E), (u.val, ρ' u) ∈ S) → ρ' = ρ := by
  obtain ⟨_, S, hS_meas, hS_unif⟩ := arsenin_kunugui_uniformization hE hsec
  obtain ⟨ρ, hdom, hρ_meas, hρ_mem, hchar, huniq⟩ := hS_unif.exists_borel_selector hS_meas
  exact ⟨S, ρ, hS_meas, hS_unif, hdom, hρ_meas, hρ_mem, hchar, huniq⟩

/-- **Global Arsenin–Kunugui Borel Selector Corollary**: if `U` and `V` are Polish Borel spaces
with `[Nonempty V]` and `E ⊆ U × V` is Borel measurable with $\sigma$-compact vertical sections,
then there exists a globally defined Borel measurable map `ρ : U → V` such that `(u, ρ u) ∈ E`
for every `u ∈ Prod.fst '' E`. -/
theorem exists_global_borel_selector_of_isSigmaCompact_sections [Nonempty V]
    {E : Set (U × V)} (hE : MeasurableSet E)
    (hsec : ∀ u : U, IsSigmaCompact {v : V | (u, v) ∈ E}) :
    ∃ ρ : U → V, Measurable ρ ∧ ∀ u ∈ Prod.fst '' E, (u, ρ u) ∈ E := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let D : Set U := Prod.fst '' E
  have hD : MeasurableSet D := measurableSet_fst_image_of_isSigmaCompact_sections hE hsec
  obtain ⟨_, ρ₀, _, _, _, hρ₀_meas, hρ₀_mem, _, _⟩ :=
    exists_borel_selector_of_isSigmaCompact_sections hE hsec
  let ρ : U → V := fun u ↦ if hu : u ∈ D then ρ₀ ⟨u, hu⟩ else v₀
  have hρ_meas : Measurable ρ := by
    intro B hB
    have hpre : ρ ⁻¹' B =
        ((Subtype.val : ↥D → U) '' (ρ₀ ⁻¹' B)) ∪
          (Dᶜ ∩ ((fun _ : U ↦ v₀) ⁻¹' B)) := by
      ext u
      by_cases hu : u ∈ D
      · simp [ρ, hu]
      · simp [ρ, hu]
    rw [hpre]
    exact ((MeasurableEmbedding.subtypeVal hD).measurableSet_image.mpr (hρ₀_meas hB)).union
      (hD.compl.inter (measurable_const hB))
  refine ⟨ρ, hρ_meas, fun u hu ↦ ?_⟩
  have hEq : ρ u = ρ₀ ⟨u, hu⟩ := by simp only [ρ, D, hu, ↓reduceDIte]
  rw [hEq]
  exact (hρ₀_mem ⟨u, hu⟩).2

/-- **Compact-Section Specialization of Arsenin–Kunugui**: if `E ⊆ U × V` is Borel measurable
in a product of Polish Borel spaces and every vertical section `{v : V | (u, v) ∈ E}` is compact,
then `Prod.fst '' E` is Borel measurable and `E` admits a Borel measurable uniformization
`S ⊆ E`. -/
theorem arsenin_kunugui_of_isCompact_sections
    {E : Set (U × V)} (hE : MeasurableSet E)
    (hsec : ∀ u : U, IsCompact {v : V | (u, v) ∈ E}) :
    MeasurableSet (Prod.fst '' E) ∧
      ∃ S : Set (U × V), MeasurableSet S ∧ IsUniformization S E :=
  arsenin_kunugui_uniformization hE fun u ↦ (hsec u).isSigmaCompact

/-- **Compact-Section Borel Selector Specialization**: if `E ⊆ U × V` is Borel measurable in a
product of Polish Borel spaces and every vertical section `{v : V | (u, v) ∈ E}` is compact, then
there exist a Borel uniformization `S ⊆ E` and a unique Borel measurable selector
`ρ : ↥(Prod.fst '' E) → V` with graph `S`. -/
theorem exists_borel_selector_of_isCompact_sections
    {E : Set (U × V)} (hE : MeasurableSet E)
    (hsec : ∀ u : U, IsCompact {v : V | (u, v) ∈ E}) :
    ∃ (S : Set (U × V)) (ρ : ↥(Prod.fst '' E) → V),
      MeasurableSet S ∧
        IsUniformization S E ∧
        Prod.fst '' E = Prod.fst '' S ∧
        Measurable ρ ∧
        (∀ u : ↥(Prod.fst '' E), (u.val, ρ u) ∈ S ∧ (u.val, ρ u) ∈ E) ∧
        (∀ (u : ↥(Prod.fst '' E)) (v : V), (u.val, v) ∈ S ↔ v = ρ u) ∧
        ∀ ρ' : ↥(Prod.fst '' E) → V,
          (∀ u : ↥(Prod.fst '' E), (u.val, ρ' u) ∈ S) → ρ' = ρ :=
  exists_borel_selector_of_isSigmaCompact_sections hE fun u ↦ (hsec u).isSigmaCompact

/-- **Closed-Section Specialization on $\sigma$-Compact Polish Codomains**: when `V` is a
$\sigma$-compact Polish Borel space, every Borel subset `E ⊆ U × V` with closed vertical sections
has Borel measurable projection `Prod.fst '' E` and admits a Borel measurable uniformization. -/
theorem arsenin_kunugui_of_sigmaCompactSpace [SigmaCompactSpace V]
    {E : Set (U × V)} (hE : MeasurableSet E)
    (hsec : ∀ u : U, IsClosed {v : V | (u, v) ∈ E}) :
    MeasurableSet (Prod.fst '' E) ∧
      ∃ S : Set (U × V), MeasurableSet S ∧ IsUniformization S E :=
  arsenin_kunugui_uniformization hE fun u ↦
    isSigmaCompact_univ.of_isClosed_subset (hsec u) (subset_univ _)

/-- **Contrapositive Fiberwise Non-$\sigma$-Compactness**: if `E ⊆ U × V` is Borel measurable in
a product of Polish Borel spaces and `Prod.fst '' E` is not Borel measurable, then at least one
vertical section `{v : V | (u, v) ∈ E}` fails to be $\sigma$-compact. -/
theorem exists_not_isSigmaCompact_section_of_not_measurableSet_fst_image
    {E : Set (U × V)} (hE : MeasurableSet E) (hnot : ¬ MeasurableSet (Prod.fst '' E)) :
    ∃ u : U, ¬ IsSigmaCompact {v : V | (u, v) ∈ E} := by
  by_contra h_all
  push Not at h_all
  exact hnot (measurableSet_fst_image_of_isSigmaCompact_sections hE h_all)

end PolishCorollaries

end Descriptive
