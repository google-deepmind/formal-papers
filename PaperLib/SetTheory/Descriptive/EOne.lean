module

public import PaperLib.SetTheory.Descriptive.BorelGraph

import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence
import Mathlib.Analysis.Real.Cardinality

/-!
# Borel Embeddings, Aperiodicity, Complete Sections, Smooth Transversals, and $E_0(X)$

This module develops reusable Layer 3 descriptive set theory prerequisites on canonical `Setoid`
carriers and `ℕ → X`, building directly on `PaperLib.SetTheory.Descriptive.BorelGraph`,
`PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence`, and
`TauCeti.SetTheory.Descriptive.EZero`:

1. **Borel embeddability (`Setoid.BorelEmbeddable`)**: injective Borel reductions
   `E.BorelEmbeddable F`, reflexivity, transitivity, conversion to `Setoid.BorelReducible`,
   preservation of `Setoid.IsBorel`, `Setoid.IsSmooth`, `Setoid.IsCountableBorel`, and
   `Setoid.IsHyperfiniteBorel`, and subtype embeddings `Setoid.borelEmbeddable_subtype`.
2. **Aperiodic equivalence relations (`Setoid.IsAperiodic`)**: equivalence relations all of whose
   classes are infinite, characterization via non-finiteness, failure of `Setoid.IsFiniteBorel`,
   aperiodicity of `TauCeti.eZero` and `(⊤ : Setoid ℤ)`, non-aperiodicity of `(⊥ : Setoid X)`, and
   transfer along injective reductions and infinite-intersection subsets.
3. **Complete sections, infinite complete sections, and transversals**:
   `Setoid.IsCompleteSection`, `Setoid.IsInfiniteCompleteSection`, and `Setoid.IsTransversal`,
   with `Subsingleton`/`Nonempty`, `Set.encard = 1`, and `Set.ncard = 1` characterizations,
   saturation identities, transitivity under subset restriction
   (`Setoid.IsCompleteSection.inter_trans`, `Setoid.IsInfiniteCompleteSection.trans`), and
   `[Nontrivial]` witnesses on `ℤ` and `ℕ → Bool`.
4. **Countable measurable generators and Borel well-orderings (under standard Lean axioms)**:
   from `Setoid.IsCountableBorel` on a `StandardBorelSpace`, countable-section Lusin–Novikov
   uniformization (`MeasurableSet.exists_countable_encard_verticalSection_le_one`,
   `Descriptive.countableUnionSectionFn`) produces measurable generators `g : ℕ → X → X` with
   `g 0 = id` (`Setoid.IsCountableBorel.exists_measurable_generators_id`,
   `Setoid.IsCountableBorel.isCountablyMeasurablyGenerated`), together with Borel pair and section
   indices (`Descriptive.borelPairIndex`, `Descriptive.borelSectionIndex`) yielding a Borel
   well-ordering on every `E`-class relative to a Borel selector.
5. **Smooth Borel transversal theorem (under standard Lean axioms)**:
   every smooth countable Borel equivalence relation on a standard Borel space admits a Borel
   transversal and a Borel selector (`Setoid.IsSmooth.exists_borel_isTransversal`,
   `Setoid.IsSmooth.exists_borel_selector`), proved in ZFC (formalized in Lean with standard
   axioms) via countable-section
   Lusin–Novikov decomposition (`MeasurableSet.exists_countable_encard_verticalSection_le_one` and
   `Descriptive.countableUnionSelector`), yielding the equivalence
   `Setoid.IsCountableBorel.isSmooth_iff_exists_borel_isTransversal`.
6. **Generalized eventual equality (`Descriptive.eventualEqSetoid`)**:
   `Filter.germSetoid Filter.atTop X` on `ℕ → X`, identification with `TauCeti.eZero` for
   `X = Bool`, Borelness under `[MeasurableEq X]`, countable Borelness for `[Countable X]`,
   aperiodicity and Borel embeddability of `TauCeti.eZero` when `[Nontrivial X]`, and
   non-smoothness (`Descriptive.not_isSmooth_eventualEqSetoid`).

## Main declarations

- `Setoid.BorelEmbeddable`, `Setoid.borelEmbeddable_def`, `Setoid.borelEmbeddable_iff`,
  `Setoid.BorelEmbeddable.borelReducible`, `Setoid.BorelEmbeddable.refl`,
  `Setoid.BorelEmbeddable.trans`, `Setoid.BorelEmbeddable.isBorel`,
  `Setoid.BorelEmbeddable.isSmooth`, `Setoid.BorelEmbeddable.isCountableBorel`,
  `Setoid.BorelEmbeddable.isHyperfiniteBorel`, `Setoid.borelEmbeddable_subtype`
- `Setoid.IsAperiodic`, `Setoid.isAperiodic_def`, `Setoid.isAperiodic_iff`,
  `Setoid.isAperiodic_iff_not_finite`, `Setoid.isAperiodic_eZero`,
  `Setoid.IsAperiodic.of_injective_reduction`, `Setoid.isAperiodic_subtype_of_infinite`,
  `Setoid.not_isAperiodic_bot`, `Setoid.isAperiodic_top_int`
- `Setoid.IsCompleteSection`, `Setoid.IsInfiniteCompleteSection`, `Setoid.IsTransversal`,
  `Setoid.IsInfiniteCompleteSection.isCompleteSection`, `Setoid.IsTransversal.isCompleteSection`,
  `Setoid.IsCompleteSection.saturation_eq_univ`, `Setoid.IsCompleteSection.inter_trans`,
  `Setoid.IsInfiniteCompleteSection.trans`
- `Setoid.IsCountableBorel.exists_measurable_generators_id`,
  `Setoid.IsCountableBorel.isCountablyMeasurablyGenerated`,
  `Descriptive.borelPairIndex`, `Descriptive.borelSectionIndex`,
  `Setoid.IsCountableBorel.exists_borel_wellorder_of_borelSelector`,
  `Setoid.IsCountableBorel.exists_borel_wellorder_of_isSmooth`
- `Setoid.IsSmooth.exists_borel_isTransversal`, `Setoid.IsSmooth.exists_borel_selector`,
  `Setoid.IsTransversal.exists_borel_selector_of_isBorel`,
  `Setoid.IsBorel.isSmooth_of_isTransversal`,
  `Setoid.IsCountableBorel.isSmooth_iff_exists_borel_isTransversal`
- `Descriptive.eventualEqSetoid`, `Descriptive.eventualEqSetoid_bool_eq_eZero`,
  `Descriptive.isBorel_eventualEqSetoid`, `Descriptive.borelEmbeddable_eZero_eventualEqSetoid`,
  `Descriptive.not_isSmooth_eventualEqSetoid`

## References

* Su Gao, Ming Xiao, *The Borel Ramsey properties for countable Borel equivalence relations*,
  arXiv:2401.14605 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set

namespace Setoid

/-! ### 1. Borel embeddability -/

section BorelEmbeddable

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- An equivalence relation `E` on `X` is **Borel embeddable** into `F` on `Y`
(`E.BorelEmbeddable F`) if there exists an injective measurable map `f : X → Y` satisfying
`E x₁ x₂ ↔ F (f x₁) (f x₂)` for all `x₁, x₂ : X`. -/
def BorelEmbeddable (E : Setoid X) (F : Setoid Y) : Prop :=
  ∃ f : X → Y, Measurable f ∧ Function.Injective f ∧ ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂)

lemma borelEmbeddable_def (E : Setoid X) (F : Setoid Y) :
    E.BorelEmbeddable F =
      (∃ f : X → Y, Measurable f ∧ Function.Injective f ∧
        ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂)) := rfl

@[simp, grind =]
lemma borelEmbeddable_iff {E : Setoid X} {F : Setoid Y} :
    E.BorelEmbeddable F ↔
      ∃ f : X → Y, Measurable f ∧ Function.Injective f ∧
        ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂) := Iff.rfl

/-- Every Borel embedding is in particular a Borel reduction (`Setoid.BorelReducible`). -/
theorem BorelEmbeddable.borelReducible {E : Setoid X} {F : Setoid Y}
    (h : E.BorelEmbeddable F) : E.BorelReducible F :=
  let ⟨f, hf_meas, _, hf_rel⟩ := h
  borelReducible_iff.mpr ⟨f, hf_meas, hf_rel⟩

/-- Reflexivity of `Setoid.BorelEmbeddable`. -/
@[refl]
protected theorem BorelEmbeddable.refl (E : Setoid X) : E.BorelEmbeddable E :=
  ⟨id, measurable_id, Function.injective_id, fun _ _ ↦ Iff.rfl⟩

/-- Reflexivity of `Setoid.BorelEmbeddable` (implicit-relation variant). -/
protected theorem BorelEmbeddable.rfl {E : Setoid X} : E.BorelEmbeddable E :=
  .refl E

/-- Transitivity of `Setoid.BorelEmbeddable`. -/
@[trans]
protected theorem BorelEmbeddable.trans {E : Setoid X} {F : Setoid Y} {G : Setoid Z}
    (h₁ : E.BorelEmbeddable F) (h₂ : F.BorelEmbeddable G) : E.BorelEmbeddable G := by
  obtain ⟨f, hf_meas, hf_inj, hf_rel⟩ := h₁
  obtain ⟨g, hg_meas, hg_inj, hg_rel⟩ := h₂
  exact ⟨g ∘ f, hg_meas.comp hf_meas, hg_inj.comp hf_inj,
    fun x₁ x₂ ↦ (hf_rel x₁ x₂).trans (hg_rel (f x₁) (f x₂))⟩

/-- Borelness (`Setoid.IsBorel`) pulls back along `Setoid.BorelEmbeddable`. -/
theorem BorelEmbeddable.isBorel {E : Setoid X} {F : Setoid Y}
    (h : E.BorelEmbeddable F) (hF : F.IsBorel) : E.IsBorel :=
  h.borelReducible.isBorel hF

/-- Smoothness (`Setoid.IsSmooth`) pulls back along `Setoid.BorelEmbeddable`. -/
theorem BorelEmbeddable.isSmooth {E : Setoid X} {F : Setoid Y}
    (h : E.BorelEmbeddable F) (hF : F.IsSmooth) : E.IsSmooth :=
  h.borelReducible.isSmooth hF

/-- Countable Borelness (`Setoid.IsCountableBorel`) pulls back along `Setoid.BorelEmbeddable`. -/
theorem BorelEmbeddable.isCountableBorel {E : Setoid X} {F : Setoid Y}
    (h : E.BorelEmbeddable F) (hF : F.IsCountableBorel) : E.IsCountableBorel := by
  obtain ⟨f, hf_meas, hf_inj, hf_rel⟩ := h
  refine (isCountableBorel_iff E).mpr ⟨(borelReducible_iff.mpr ⟨f, hf_meas, hf_rel⟩).isBorel
    hF.isBorel, fun x ↦ ?_⟩
  refine (hF.countable_equivClass (f x)).preimage hf_inj |>.mono fun y hy ↦ ?_
  exact (hf_rel x y).mp hy

/-- Hyperfinite Borelness (`Setoid.IsHyperfiniteBorel`) pulls back along
`Setoid.BorelEmbeddable`. -/
theorem BorelEmbeddable.isHyperfiniteBorel {E : Setoid X} {F : Setoid Y}
    (h : E.BorelEmbeddable F) (hF : F.IsHyperfiniteBorel) : E.IsHyperfiniteBorel :=
  let ⟨_, hf_meas, hf_inj, hf_rel⟩ := h
  IsHyperfiniteBorel.of_injective_borelReduction hf_meas hf_inj hf_rel hF

/-- Pulling back `F` along an injective measurable map yields a Borel embedding. -/
theorem borelEmbeddable_comap {F : Setoid Y} {f : X → Y}
    (hf_meas : Measurable f) (hf_inj : Function.Injective f) :
    (F.comap f).BorelEmbeddable F :=
  ⟨f, hf_meas, hf_inj, fun _ _ ↦ Iff.rfl⟩

/-- Subtype inclusion embeds the restriction `E.comap Subtype.val` into `E`. -/
theorem borelEmbeddable_subtype (E : Setoid X) (s : Set X) :
    (E.comap (Subtype.val : s → X)).BorelEmbeddable E :=
  borelEmbeddable_comap measurable_subtypeVal Subtype.coe_injective

/-- Positive `[Nontrivial]` witness: `(⊥ : Setoid Bool)` Borel-embeds into `(⊥ : Setoid ℤ)`. -/
lemma borelEmbeddable_bot_bool_int : (⊥ : Setoid Bool).BorelEmbeddable (⊥ : Setoid ℤ) := by
  refine ⟨fun b ↦ if b then 1 else 0, measurable_of_countable _, ?_, fun b₁ b₂ ↦ ?_⟩
  · intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp_all
  · cases b₁ <;> cases b₂ <;> simp

/-- Negative `[Nontrivial]` witness: `(⊥ : Setoid ℤ)` is not Borel embeddable into
`(⊤ : Setoid ℤ)`. -/
lemma not_borelEmbeddable_bot_top_int : ¬ (⊥ : Setoid ℤ).BorelEmbeddable (⊤ : Setoid ℤ) := by
  rintro ⟨f, _, _, hrel⟩
  have h01 : (⊥ : Setoid ℤ) 0 1 := (hrel 0 1).mpr trivial
  change (0 : ℤ) = 1 at h01
  omega

end BorelEmbeddable

/-! ### 2. Aperiodic equivalence relations -/

section IsAperiodic

variable {X Y : Type*}

/-- An equivalence relation `E : Setoid X` is **aperiodic** (`E.IsAperiodic`) if every
`E`-equivalence class `{y : X | E x y}` is infinite. -/
def IsAperiodic (E : Setoid X) : Prop :=
  ∀ x : X, {y : X | E x y}.Infinite

lemma isAperiodic_def (E : Setoid X) :
    E.IsAperiodic = (∀ x : X, {y : X | E x y}.Infinite) := rfl

@[simp, grind =]
lemma isAperiodic_iff {E : Setoid X} : E.IsAperiodic ↔ ∀ x : X, {y : X | E x y}.Infinite :=
  Iff.rfl

/-- Characterization of `Setoid.IsAperiodic` via non-finiteness of every equivalence class. -/
lemma isAperiodic_iff_not_finite {E : Setoid X} :
    E.IsAperiodic ↔ ∀ x : X, ¬ {y : X | E x y}.Finite :=
  Iff.rfl

/-- Every equivalence class of an aperiodic equivalence relation is infinite. -/
lemma IsAperiodic.infinite_equivClass {E : Setoid X} (hE : E.IsAperiodic) (x : X) :
    {y : X | E x y}.Infinite := hE x

/-- On a nonempty measurable space, an aperiodic equivalence relation cannot be finite Borel. -/
lemma IsAperiodic.not_isFiniteBorel [MeasurableSpace X] [Nonempty X] {E : Setoid X}
    (hE : E.IsAperiodic) : ¬ E.IsFiniteBorel := fun hfin ↦
  let x := Classical.arbitrary X
  hE.infinite_equivClass x (hfin.finite_equivClass x)

/-- Transfer of `Setoid.IsAperiodic` forward along an injective reduction hitting every
`F`-class. -/
theorem IsAperiodic.of_injective_reduction {E : Setoid X} {F : Setoid Y} (hE : E.IsAperiodic)
    {f : X → Y} (hf_inj : Function.Injective f) (hred : ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂))
    (hcov : ∀ y : Y, ∃ x : X, F (f x) y) : F.IsAperiodic := by
  intro y
  obtain ⟨x, hfx⟩ := hcov y
  refine ((hE x).image hf_inj.injOn).mono ?_
  rintro _ ⟨x', hx', rfl⟩
  exact F.trans (F.symm hfx) ((hred x x').mp hx')

/-- Pullback of `Setoid.IsAperiodic` along a bijection. -/
theorem IsAperiodic.comap_of_equiv {F : Setoid Y} (hF : F.IsAperiodic) (e : X ≃ Y) :
    (F.comap e).IsAperiodic := by
  intro x
  have heq : {y : X | (F.comap e) x y} = e ⁻¹' {z : Y | F (e x) z} := rfl
  rw [heq]
  exact (hF (e x)).preimage (by simp)

/-- Pullback of `Setoid.IsAperiodic` along a map whose range has finite complement. -/
theorem IsAperiodic.comap_of_finite_compl {F : Setoid Y} (hF : F.IsAperiodic)
    {f : X → Y} (hfin : (Set.range f)ᶜ.Finite) :
    (F.comap f).IsAperiodic := by
  intro x
  have hdiff : ({y : Y | F (f x) y} \ (Set.range f)ᶜ).Infinite := (hF (f x)).sdiff hfin
  have hsub : {y : Y | F (f x) y} \ (Set.range f)ᶜ ⊆ f '' {z : X | (F.comap f) x z} := by
    rintro y ⟨hyF, hyrng⟩
    rw [mem_compl_iff, not_not, mem_range] at hyrng
    rcases hyrng with ⟨z, rfl⟩
    exact ⟨z, hyF, rfl⟩
  exact (hdiff.mono hsub).of_image f

/-- A subtype restriction `E.comap Subtype.val` is aperiodic whenever every element of `S` has
infinitely many `E`-relatives in `S`. -/
theorem isAperiodic_subtype_of_infinite {E : Setoid X} {S : Set X}
    (hinf : ∀ x ∈ S, (S ∩ {y : X | E x y}).Infinite) :
    (E.comap (Subtype.val : S → X)).IsAperiodic := by
  intro ⟨x, hx⟩
  have hsub : (Subtype.val '' {z : S | (E.comap (Subtype.val : S → X)) ⟨x, hx⟩ z}) =
      S ∩ {y : X | E x y} := by
    ext y
    simp only [mem_image, Subtype.exists, comap_rel, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun ⟨z, hz, hxz, hzy⟩ ↦ hzy ▸ ⟨hz, hxz⟩, fun ⟨hy, hxy⟩ ↦ ⟨y, hy, hxy, rfl⟩⟩
  have himg : (Subtype.val '' {z : S | (E.comap (Subtype.val : S → X)) ⟨x, hx⟩ z}).Infinite := by
    rw [hsub]
    exact hinf x hx
  exact himg.of_image Subtype.val

/-- If `E : Setoid X` is aperiodic and `Sᶜ` is finite, then the restriction of `E` to `S` is
aperiodic. -/
theorem IsAperiodic.subtype_of_finite_compl {E : Setoid X} (hE : E.IsAperiodic) {S : Set X}
    (hfin : (Sᶜ).Finite) : (E.comap (Subtype.val : S → X)).IsAperiodic := by
  refine isAperiodic_subtype_of_infinite fun x _ ↦ ?_
  have heq : S ∩ {y : X | E x y} = {y : X | E x y} \ Sᶜ := by ext y; simp [and_comm]
  rw [heq]
  exact (hE x).sdiff hfin

/-- On a nonempty type `X`, the equality relation `⊥ : Setoid X` is never aperiodic. -/
lemma not_isAperiodic_bot [Nonempty X] : ¬ (⊥ : Setoid X).IsAperiodic := by
  intro h
  let x := Classical.arbitrary X
  have hfin : {y : X | (⊥ : Setoid X) x y}.Finite := by
    simp [eq_comm]
  exact h x hfin

/-- Positive `[Nontrivial]` witness on `ℤ`: `(⊤ : Setoid ℤ)` is aperiodic. -/
lemma isAperiodic_top_int : (⊤ : Setoid ℤ).IsAperiodic := fun _ ↦ by
  simpa using infinite_univ

/-- Positive witness on Cantor space `ℕ → Bool`: `TauCeti.eZero` is aperiodic. -/
theorem isAperiodic_eZero : TauCeti.eZero.IsAperiodic := by
  intro x
  let f : ℕ → (ℕ → Bool) := fun n m ↦ if m = n then !x m else x m
  refine infinite_of_injective_forall_mem (f := f) (fun m n hmn ↦ by_contra fun hne ↦ ?_)
    fun n ↦ ?_
  · have hm := congr_fun hmn m
    simp only [f, ↓reduceIte] at hm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hm
    exact Bool.not_ne_self (x m) hm
  · rw [mem_ofPred_eq, TauCeti.eZero_iff]
    exact (eventually_gt_atTop n).mono fun m hm ↦ by simp [f, hm.ne']

end IsAperiodic

/-! ### 3. Complete sections, infinite complete sections, and transversals -/

section CompleteSectionsAndTransversals

variable {X : Type*}

/-- A subset `Y : Set X` is a **complete section** for `E : Setoid X` (`E.IsCompleteSection Y`) if
`Y` meets every `E`-equivalence class. -/
def IsCompleteSection (E : Setoid X) (Y : Set X) : Prop :=
  ∀ x : X, (Y ∩ {y : X | E x y}).Nonempty

lemma isCompleteSection_def (E : Setoid X) (Y : Set X) :
    E.IsCompleteSection Y = (∀ x : X, (Y ∩ {y : X | E x y}).Nonempty) := rfl

@[simp, grind =]
lemma isCompleteSection_iff {E : Setoid X} {Y : Set X} :
    E.IsCompleteSection Y ↔ ∀ x : X, (Y ∩ {y : X | E x y}).Nonempty := Iff.rfl

/-- Quantifier characterization of `Setoid.IsCompleteSection`. -/
lemma isCompleteSection_iff_exists {E : Setoid X} {Y : Set X} :
    E.IsCompleteSection Y ↔ ∀ x : X, ∃ y ∈ Y, E x y := by
  simp only [isCompleteSection_iff, Set.Nonempty, mem_inter_iff, mem_ofPred_eq]

/-- Every `E`-class meets a complete section `Y`. -/
lemma IsCompleteSection.nonempty_inter {E : Setoid X} {Y : Set X} (hY : E.IsCompleteSection Y)
    (x : X) : (Y ∩ {y : X | E x y}).Nonempty := hY x

/-- Monotonicity of `Setoid.IsCompleteSection` under set inclusion. -/
lemma IsCompleteSection.mono {E : Setoid X} {Y Z : Set X} (hYZ : Y ⊆ Z)
    (hY : E.IsCompleteSection Y) : E.IsCompleteSection Z :=
  fun x ↦ (hY x).mono (inter_subset_inter_left _ hYZ)

/-- The `E`-saturation of a complete section equals `Set.univ`. -/
theorem IsCompleteSection.saturation_eq_univ {E : Setoid X} {Y : Set X}
    (hY : E.IsCompleteSection Y) : {x : X | ∃ y ∈ Y, E x y} = Set.univ :=
  eq_univ_of_forall fun x ↦ isCompleteSection_iff_exists.mp hY x

/-- A subset `Y` is a complete section iff its `E`-saturation equals `Set.univ`. -/
theorem isCompleteSection_iff_saturation_eq_univ {E : Setoid X} {Y : Set X} :
    E.IsCompleteSection Y ↔ {x : X | ∃ y ∈ Y, E x y} = Set.univ := by
  refine ⟨IsCompleteSection.saturation_eq_univ, fun h ↦ isCompleteSection_iff_exists.mpr fun x ↦ ?_⟩
  have hx : x ∈ {x : X | ∃ y ∈ Y, E x y} := h ▸ mem_univ x
  exact hx

/-- The quotient image of a complete section is `Set.univ`. -/
theorem IsCompleteSection.image_quotient_mk_eq_univ {E : Setoid X} {Y : Set X}
    (hY : E.IsCompleteSection Y) : Quotient.mk E '' Y = Set.univ := by
  refine eq_univ_of_forall fun q ↦ ?_
  induction q using Quotient.ind with
  | _ x =>
    obtain ⟨y, hyY, hxy⟩ := isCompleteSection_iff_exists.mp hY x
    exact ⟨y, hyY, Quotient.sound (E.symm hxy)⟩

/-- `Set.univ` is a complete section for every `E : Setoid X`. -/
lemma isCompleteSection_univ (E : Setoid X) : E.IsCompleteSection Set.univ :=
  fun x ↦ ⟨x, mem_univ x, E.refl x⟩

/-- On a nonempty type, `∅` is never a complete section. -/
lemma not_isCompleteSection_empty [Nonempty X] (E : Setoid X) : ¬ E.IsCompleteSection ∅ :=
  fun h ↦ by simpa using h (Classical.arbitrary X)

/-- Transitivity of `Setoid.IsCompleteSection` via subtype image: a complete section `Z` of
`E|Y` pushes forward to a complete section of `E`. -/
theorem IsCompleteSection.subtype_trans {E : Setoid X} {Y : Set X} (hY : E.IsCompleteSection Y)
    {Z : Set Y} (hZ : (E.comap (Subtype.val : Y → X)).IsCompleteSection Z) :
    E.IsCompleteSection (Subtype.val '' Z) := by
  rw [isCompleteSection_iff_exists] at hY hZ ⊢
  intro x
  obtain ⟨y, hyY, hxy⟩ := hY x
  obtain ⟨⟨z, hzY⟩, hzZ, hyz⟩ := hZ ⟨y, hyY⟩
  exact ⟨z, ⟨⟨z, hzY⟩, hzZ, rfl⟩, E.trans hxy hyz⟩

/-- Transitivity of `Setoid.IsCompleteSection` under intersection (`Y ∩ Z`). -/
theorem IsCompleteSection.inter_trans {E : Setoid X} {Y Z : Set X} (hY : E.IsCompleteSection Y)
    (hZ : (E.comap (Subtype.val : Y → X)).IsCompleteSection (Subtype.val ⁻¹' Z)) :
    E.IsCompleteSection (Y ∩ Z) := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' Z : Set Y) = Y ∩ Z := by ext x; simp
  exact himg ▸ hY.subtype_trans hZ

/-- A subset `Y : Set X` is an **infinite complete section** for `E : Setoid X`
(`E.IsInfiniteCompleteSection Y`) if `Y ∩ {y : X | E x y}` is infinite for every `x : X`. -/
def IsInfiniteCompleteSection (E : Setoid X) (Y : Set X) : Prop :=
  ∀ x : X, (Y ∩ {y : X | E x y}).Infinite

lemma isInfiniteCompleteSection_def (E : Setoid X) (Y : Set X) :
    E.IsInfiniteCompleteSection Y = (∀ x : X, (Y ∩ {y : X | E x y}).Infinite) := rfl

@[simp, grind =]
lemma isInfiniteCompleteSection_iff {E : Setoid X} {Y : Set X} :
    E.IsInfiniteCompleteSection Y ↔ ∀ x : X, (Y ∩ {y : X | E x y}).Infinite := Iff.rfl

/-- Every `E`-class meets an infinite complete section `Y` in an infinite set. -/
lemma IsInfiniteCompleteSection.infinite_inter {E : Setoid X} {Y : Set X}
    (hY : E.IsInfiniteCompleteSection Y) (x : X) : (Y ∩ {y : X | E x y}).Infinite := hY x

/-- Every infinite complete section is a complete section. -/
theorem IsInfiniteCompleteSection.isCompleteSection {E : Setoid X} {Y : Set X}
    (hY : E.IsInfiniteCompleteSection Y) : E.IsCompleteSection Y :=
  fun x ↦ (hY x).nonempty

/-- Any equivalence relation admitting an infinite complete section is aperiodic. -/
theorem IsInfiniteCompleteSection.isAperiodic {E : Setoid X} {Y : Set X}
    (hY : E.IsInfiniteCompleteSection Y) : E.IsAperiodic :=
  fun x ↦ (hY x).mono inter_subset_right

/-- Restriction of `E` to an infinite complete section `Y` is aperiodic. -/
theorem IsInfiniteCompleteSection.isAperiodic_subtype {E : Setoid X} {Y : Set X}
    (hY : E.IsInfiniteCompleteSection Y) : (E.comap (Subtype.val : Y → X)).IsAperiodic :=
  isAperiodic_subtype_of_infinite fun x _ ↦ hY x

/-- Monotonicity of `Setoid.IsInfiniteCompleteSection` under set inclusion. -/
lemma IsInfiniteCompleteSection.mono {E : Setoid X} {Y Z : Set X} (hYZ : Y ⊆ Z)
    (hY : E.IsInfiniteCompleteSection Y) : E.IsInfiniteCompleteSection Z :=
  fun x ↦ (hY x).mono (inter_subset_inter_left _ hYZ)

/-- An infinite complete section `Z` of `E|Y` inside a complete section `Y` is an infinite
complete section of `E`. -/
theorem IsCompleteSection.trans_infinite {E : Setoid X} {Y : Set X} (hY : E.IsCompleteSection Y)
    {Z : Set Y} (hZ : (E.comap (Subtype.val : Y → X)).IsInfiniteCompleteSection Z) :
    E.IsInfiniteCompleteSection (Subtype.val '' Z) := by
  intro x
  obtain ⟨y, hyY, hxy⟩ := isCompleteSection_iff_exists.mp hY x
  have hsub : Subtype.val '' (Z ∩ {z : Y | (E.comap (Subtype.val : Y → X)) ⟨y, hyY⟩ z}) ⊆
      (Subtype.val '' Z) ∩ {w : X | E x w} := by
    rintro _ ⟨⟨z, hzY⟩, ⟨hzZ, hyz⟩, rfl⟩
    exact ⟨⟨⟨z, hzY⟩, hzZ, rfl⟩, E.trans hxy hyz⟩
  exact ((hZ ⟨y, hyY⟩).image Subtype.coe_injective.injOn).mono hsub

/-- Transitivity of `Setoid.IsInfiniteCompleteSection`: an infinite complete section `Z` of `E|Y`
inside an infinite complete section `Y` of `E` is an infinite complete section of `E`. -/
theorem IsInfiniteCompleteSection.trans {E : Setoid X} {Y : Set X}
    (hY : E.IsInfiniteCompleteSection Y) {Z : Set Y}
    (hZ : (E.comap (Subtype.val : Y → X)).IsInfiniteCompleteSection Z) :
    E.IsInfiniteCompleteSection (Subtype.val '' Z) :=
  hY.isCompleteSection.trans_infinite hZ

/-- Intersection form of transitivity for `Setoid.IsInfiniteCompleteSection`. -/
theorem IsInfiniteCompleteSection.inter_trans {E : Setoid X} {Y Z : Set X}
    (hY : E.IsInfiniteCompleteSection Y)
    (hZ : (E.comap (Subtype.val : Y → X)).IsInfiniteCompleteSection (Subtype.val ⁻¹' Z)) :
    E.IsInfiniteCompleteSection (Y ∩ Z) := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' Z : Set Y) = Y ∩ Z := by ext x; simp
  exact himg ▸ hY.trans hZ

/-- A subset `Y : Set X` is a **transversal** (selector set) for `E : Setoid X`
(`E.IsTransversal Y`) if `Y` meets every `E`-equivalence class in a unique point. -/
def IsTransversal (E : Setoid X) (Y : Set X) : Prop :=
  ∀ x : X, ∃! y : X, y ∈ Y ∧ E x y

lemma isTransversal_def (E : Setoid X) (Y : Set X) :
    E.IsTransversal Y = (∀ x : X, ∃! y : X, y ∈ Y ∧ E x y) := rfl

@[simp, grind =]
lemma isTransversal_iff {E : Setoid X} {Y : Set X} :
    E.IsTransversal Y ↔ ∀ x : X, ∃! y : X, y ∈ Y ∧ E x y := Iff.rfl

/-- Characterization of `Setoid.IsTransversal` by subsingleton and nonempty intersections with
every `E`-class. -/
theorem isTransversal_iff_subsingleton_nonempty {E : Setoid X} {Y : Set X} :
    E.IsTransversal Y ↔
      ∀ x : X, (Y ∩ {y : X | E x y}).Subsingleton ∧ (Y ∩ {y : X | E x y}).Nonempty := by
  refine forall_congr' fun x ↦ ?_
  constructor
  · rintro ⟨y, hy, huniq⟩
    exact ⟨fun z₁ hz₁ z₂ hz₂ ↦ (huniq z₁ hz₁).trans (huniq z₂ hz₂).symm, ⟨y, hy⟩⟩
  · rintro ⟨hsub, ⟨y, hy⟩⟩
    exact ⟨y, hy, fun z hz ↦ hsub hz hy⟩

/-- Characterization of `Setoid.IsTransversal` by `(Y ∩ {y | E x y}).encard = 1` for all `x`. -/
theorem isTransversal_iff_encard_eq_one {E : Setoid X} {Y : Set X} :
    E.IsTransversal Y ↔ ∀ x : X, (Y ∩ {y : X | E x y}).encard = 1 := by
  rw [isTransversal_iff_subsingleton_nonempty]
  refine forall_congr' fun x ↦ ?_
  rw [Set.encard_eq_one]
  constructor
  · rintro ⟨hsub, ⟨y, hy⟩⟩
    exact ⟨y, Set.Subset.antisymm (fun z hz ↦ hsub hz hy) (Set.singleton_subset_iff.mpr hy)⟩
  · rintro ⟨y, hy⟩
    rw [hy]
    exact ⟨subsingleton_singleton, singleton_nonempty y⟩

/-- Characterization of `Setoid.IsTransversal` by `(Y ∩ {y | E x y}).ncard = 1` for all `x`. -/
theorem isTransversal_iff_ncard_eq_one {E : Setoid X} {Y : Set X} :
    E.IsTransversal Y ↔ ∀ x : X, (Y ∩ {y : X | E x y}).ncard = 1 := by
  simp only [Set.ncard_eq_one, isTransversal_iff_encard_eq_one, Set.encard_eq_one]

/-- Every transversal is a complete section. -/
theorem IsTransversal.isCompleteSection {E : Setoid X} {Y : Set X} (hY : E.IsTransversal Y) :
    E.IsCompleteSection Y :=
  fun x ↦ (isTransversal_iff_subsingleton_nonempty.mp hY x).2

/-- Uniqueness of representatives in a transversal `Y` for a given `x`. -/
lemma IsTransversal.unique_mem {E : Setoid X} {Y : Set X} (hY : E.IsTransversal Y)
    {x y₁ y₂ : X} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (hxy₁ : E x y₁) (hxy₂ : E x y₂) : y₁ = y₂ :=
  (isTransversal_iff_subsingleton_nonempty.mp hY x).1 ⟨hy₁, hxy₁⟩ ⟨hy₂, hxy₂⟩

/-- Two `E`-equivalent points lying in a transversal `Y` are equal. -/
lemma IsTransversal.eq_of_rel {E : Setoid X} {Y : Set X} (hY : E.IsTransversal Y)
    {y₁ y₂ : X} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (hrel : E y₁ y₂) : y₁ = y₂ :=
  hY.unique_mem hy₁ hy₂ (E.refl y₁) hrel

/-- A subset `Y` is a transversal for equality `⊥ : Setoid X` iff `Y = Set.univ`. -/
theorem isTransversal_bot_iff {Y : Set X} : (⊥ : Setoid X).IsTransversal Y ↔ Y = Set.univ := by
  refine ⟨fun h ↦ eq_univ_of_forall fun x ↦ ?_, fun h x ↦ ⟨x, ⟨h ▸ mem_univ x, rfl⟩, ?_⟩⟩
  · obtain ⟨y, ⟨hyY, hxy⟩, _⟩ := h x
    change x = y at hxy
    exact hxy ▸ hyY
  · rintro y ⟨_, hxy⟩
    exact hxy.symm

/-- `Set.univ` is a transversal for `E` iff `E = ⊥`. -/
theorem isTransversal_univ_iff {E : Setoid X} : E.IsTransversal Set.univ ↔ E = ⊥ := by
  refine ⟨fun h ↦ Setoid.ext fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ E.refl x⟩,
    fun h ↦ h ▸ isTransversal_bot_iff.mpr rfl⟩
  exact h.eq_of_rel (mem_univ x) (mem_univ y) hxy

/-- Positive `[Nontrivial]` witness on `ℤ`: `{0}` is a transversal for `(⊤ : Setoid ℤ)`. -/
lemma isTransversal_singleton_top_int : (⊤ : Setoid ℤ).IsTransversal ({0} : Set ℤ) :=
  fun _ ↦ ⟨0, ⟨mem_singleton 0, trivial⟩, fun _ ⟨hy, _⟩ ↦ mem_singleton_iff.mp hy⟩

/-- Negative `[Nontrivial]` witness on `ℤ`: `{0, 1}` is not a transversal for `(⊤ : Setoid ℤ)`. -/
lemma not_isTransversal_pair_top_int : ¬ (⊤ : Setoid ℤ).IsTransversal ({0, 1} : Set ℤ) := by
  intro h
  have h01 : (0 : ℤ) = 1 := h.eq_of_rel (by simp) (by simp) trivial
  omega

/-- Positive `[Nontrivial]` witness on `ℤ`: `{z : ℤ | Even z}` is an infinite complete section
for `(⊤ : Setoid ℤ)`. -/
lemma isInfiniteCompleteSection_even_top_int :
    (⊤ : Setoid ℤ).IsInfiniteCompleteSection {z : ℤ | Even z} := by
  intro _
  refine infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (2 * n : ℤ))
    (fun a b hab ↦ by dsimp at hab; omega) fun n ↦ ⟨⟨(n : ℤ), by ring⟩, trivial⟩

/-- Negative `[Nontrivial]` witness on `ℤ`: `{0}` is not an infinite complete section for
`(⊤ : Setoid ℤ)`. -/
lemma not_isInfiniteCompleteSection_singleton_top_int :
    ¬ (⊤ : Setoid ℤ).IsInfiniteCompleteSection ({0} : Set ℤ) := fun h ↦
  (h 0).mono inter_subset_left (finite_singleton 0)

/-- Positive witness on `ℕ → Bool`: `{x : ℕ → Bool | x 0 = true}` is an infinite complete section
(hence a complete section) for `TauCeti.eZero`. -/
theorem isInfiniteCompleteSection_headTrue_eZero :
    TauCeti.eZero.IsInfiniteCompleteSection {x : ℕ → Bool | x 0 = true} := by
  intro x
  let f : ℕ → (ℕ → Bool) := fun n m ↦ if m = 0 then true else if m = n + 1 then !x m else x m
  refine infinite_of_injective_forall_mem (f := f) (fun a b hab ↦ by_contra fun hne ↦ ?_)
    fun n ↦ ⟨by simp [f], ?_⟩
  · have hm := congr_fun hab (a + 1)
    have h0 : a + 1 ≠ 0 := by omega
    have hab1 : a + 1 ≠ b + 1 := by omega
    simp only [f, h0, ↓reduceIte, hab1] at hm
    exact Bool.not_ne_self (x (a + 1)) hm
  · rw [mem_ofPred_eq, TauCeti.eZero_iff]
    exact (eventually_gt_atTop (n + 1)).mono fun m hm ↦ by
      have h0 : m ≠ 0 := by omega
      have hn : m ≠ n + 1 := by omega
      simp [f, h0, hn]

/-- Negative witness on `ℕ → Bool`: `{x : ℕ → Bool | x 0 = true}` is not a transversal for
`TauCeti.eZero`. -/
theorem not_isTransversal_headTrue_eZero :
    ¬ TauCeti.eZero.IsTransversal {x : ℕ → Bool | x 0 = true} := fun h ↦ by
  have hinf := isInfiniteCompleteSection_headTrue_eZero (fun _ ↦ true)
  obtain ⟨y, ⟨_, _⟩, huniq⟩ := h (fun _ ↦ true)
  have hsub : {z : ℕ → Bool | z 0 = true} ∩ {z : ℕ → Bool | TauCeti.eZero (fun _ ↦ true) z} ⊆
      {y} := fun z hz ↦ mem_singleton_iff.mpr (huniq z hz)
  exact hinf ((finite_singleton y).subset hsub)

end CompleteSectionsAndTransversals

/-! ### 4 & 5. Countable generators, smooth Borel transversals, and Borel well-orders (in Lean with
standard axioms) -/

section SmoothBorelTransversalAndGenerators

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- **Countable measurable generators (under standard Lean axioms)**: every countable Borel
equivalence relation
`E : Setoid X` on a standard Borel space admits a sequence of measurable self-maps `g : ℕ → X → X`
with `g 0 = id` and `E x y ↔ ∃ n, g n x = y` for all `x, y : X`. -/
theorem IsCountableBorel.exists_measurable_generators_id {E : Setoid X} (hE : E.IsCountableBorel) :
    ∃ g : ℕ → X → X, g 0 = id ∧ (∀ n : ℕ, Measurable (g n)) ∧
      ∀ x y : X, E x y ↔ ∃ n : ℕ, g n x = y := by
  by_cases hne : Nonempty X
  · let R : Set (X × X) := {p : X × X | E p.1 p.2}
    have hR_meas : MeasurableSet R := hE.measurableSet_graph
    have hR_cnt : ∀ x : X, (Descriptive.verticalSection R x).Countable :=
      fun x ↦ hE.countable_equivClass x
    obtain ⟨P, hPm, hPsec, hPcov⟩ :=
      hR_meas.exists_countable_encard_verticalSection_le_one hR_cnt
    let ψ : ℕ → X → X := Descriptive.countableUnionSectionFn P (fun _ ↦ 1)
    have hPsec' : ∀ (n : ℕ) (x : X), (Descriptive.verticalSection (P n) x).encard ≤ (1 : ℕ) :=
      fun n x ↦ by rw [Nat.cast_one]; exact hPsec n x
    have hψ_meas : ∀ k : ℕ, Measurable (ψ k) := fun k ↦
      Descriptive.measurable_countableUnionSectionFn hPm hPsec' k
    have hψ_rng : ∀ x : X, Set.range (fun k : ℕ ↦ ψ k x) = {y : X | E x y} := fun x ↦ by
      have hx : x ∈ Prod.fst '' (⋃ n : ℕ, P n) := by
        rw [hPcov]
        exact ⟨(x, x), E.refl x, rfl⟩
      have heq := Descriptive.range_countableUnionSectionFn_eq_verticalSection (R := P)
        (M := fun _ ↦ 1) hPsec' hx
      rw [hPcov] at heq
      exact heq
    let g : ℕ → X → X := fun n ↦ match n with | 0 => id | k + 1 => ψ k
    refine ⟨g, rfl, fun n ↦ ?_, fun x y ↦ ?_⟩
    · cases n with
      | zero => exact measurable_id
      | succ k => exact hψ_meas k
    · constructor
      · intro hxy
        have hymem : y ∈ Set.range (fun k : ℕ ↦ ψ k x) := by
          rw [hψ_rng x]; exact hxy
        obtain ⟨k, hk⟩ := hymem
        exact ⟨k + 1, hk⟩
      · rintro ⟨n, hn⟩
        cases n with
        | zero => exact hn ▸ E.refl x
        | succ k =>
          have hymem : y ∈ Set.range (fun m : ℕ ↦ ψ m x) := ⟨k, hn⟩
          rwa [hψ_rng x] at hymem
  · refine ⟨fun _ ↦ id, rfl, fun _ ↦ measurable_id, fun x _ ↦ False.elim (hne ⟨x⟩)⟩

/-- Every countable Borel equivalence relation on a standard Borel space is countably measurably
generated (`Setoid.IsCountablyMeasurablyGenerated`). -/
theorem IsCountableBorel.isCountablyMeasurablyGenerated {E : Setoid X}
    (hE : E.IsCountableBorel) : E.IsCountablyMeasurablyGenerated := by
  obtain ⟨g, _, hg_meas, hg_rel⟩ := hE.exists_measurable_generators_id
  exact ⟨g, hg_meas, fun x y ↦ (hg_rel x y).trans (exists_congr fun _ ↦ eq_comm)⟩

/-- **Smooth Borel Transversal and Selector Theorem (under standard Lean axioms)**: every smooth
countable Borel
equivalence relation on a standard Borel space admits a measurable transversal `T` and a measurable
selector `σ : X → X` landing in `T`. -/
theorem IsSmooth.exists_borel_isTransversal_and_selector {E : Setoid X}
    (hE_smooth : E.IsSmooth) (hE_cnt : E.IsCountableBorel) :
    ∃ T : Set X, MeasurableSet T ∧ E.IsTransversal T ∧
      ∃ σ : X → X, Measurable σ ∧ (∀ x : X, σ x ∈ T) ∧
        (∀ x : X, E x (σ x)) ∧ ∀ x y : X, E x y → σ x = σ y := by
  by_cases hne : Nonempty X
  · obtain ⟨f, hf_meas, hf_rel⟩ := isSmooth_iff.mp hE_smooth
    let R : Set ((ℕ → Bool) × X) := {p : (ℕ → Bool) × X | f p.2 = p.1}
    have hR_meas : MeasurableSet R :=
      (hf_meas.comp measurable_snd).measurableSet_eq_of_standardBorel measurable_fst
    have hR_cnt : ∀ y : ℕ → Bool, (Descriptive.verticalSection R y).Countable := fun y ↦ by
      by_cases hy : (Descriptive.verticalSection R y).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hy
        have hf₀ : f x₀ = y := hx₀
        refine (hE_cnt.countable_equivClass x₀).mono fun x hx ↦ ?_
        have hfx : f x = y := hx
        exact (hf_rel x₀ x).mpr (hf₀.trans hfx.symm)
      · rw [not_nonempty_iff_eq_empty.mp hy]
        exact countable_empty
    obtain ⟨P, hPm, hPsec, hPcov⟩ :=
      hR_meas.exists_countable_encard_verticalSection_le_one hR_cnt
    have hPsec' : ∀ (n : ℕ) (y : ℕ → Bool),
        (Descriptive.verticalSection (P n) y).encard ≤ (1 : ℕ) :=
      fun n y ↦ by rw [Nat.cast_one]; exact hPsec n y
    let s : (ℕ → Bool) → X := Descriptive.countableUnionSelector P
    have hs_meas : Measurable s := Descriptive.measurable_countableUnionSelector hPm hPsec'
    have hs_mem : ∀ x : X, f (s (f x)) = f x := fun x ↦ by
      have hx_dom : f x ∈ Prod.fst '' (⋃ n : ℕ, P n) := by
        rw [hPcov]
        exact ⟨(f x, x), rfl, rfl⟩
      have hpair := Descriptive.mem_iUnion_countableUnionSelector (R := P)
        (fun n y ↦ Set.finite_of_encard_le_coe (hPsec' n y)) hx_dom
      rw [hPcov] at hpair
      exact hpair
    let σ : X → X := s ∘ f
    have hσ_meas : Measurable σ := hs_meas.comp hf_meas
    let T : Set X := {x : X | σ x = x}
    have hT_meas : MeasurableSet T := hσ_meas.measurableSet_eq_of_standardBorel measurable_id
    have hσ_rel : ∀ x : X, E x (σ x) := fun x ↦ (hf_rel x (σ x)).mpr (hs_mem x).symm
    have hσ_inv : ∀ x y : X, E x y → σ x = σ y := fun x y hxy ↦ by
      dsimp only [σ, Function.comp_apply]
      rw [(hf_rel x y).mp hxy]
    have hσ_mem_T : ∀ x : X, σ x ∈ T := fun x ↦ by
      change σ (σ x) = σ x
      exact hσ_inv (σ x) x (E.symm (hσ_rel x))
    refine ⟨T, hT_meas, fun x ↦ ⟨σ x, ⟨hσ_mem_T x, hσ_rel x⟩, ?_⟩,
      σ, hσ_meas, hσ_mem_T, hσ_rel, hσ_inv⟩
    rintro z ⟨hzT, hxz⟩
    have hz_eq : σ z = z := hzT
    rw [← hz_eq]
    exact hσ_inv z x (E.symm hxz)
  · refine ⟨∅, MeasurableSet.empty, fun x ↦ False.elim (hne ⟨x⟩),
      id, measurable_id, fun x ↦ False.elim (hne ⟨x⟩), fun x ↦ False.elim (hne ⟨x⟩),
      fun x _ ↦ False.elim (hne ⟨x⟩)⟩

/-- **Smooth Borel Transversal Theorem (under standard Lean axioms)**: every smooth countable
Borel equivalence
relation on a standard Borel space admits a Borel transversal. -/
theorem IsSmooth.exists_borel_isTransversal {E : Setoid X}
    (hE_smooth : E.IsSmooth) (hE_cnt : E.IsCountableBorel) :
    ∃ T : Set X, MeasurableSet T ∧ E.IsTransversal T :=
  let ⟨T, hT_meas, hT_trans, _⟩ := hE_smooth.exists_borel_isTransversal_and_selector hE_cnt
  ⟨T, hT_meas, hT_trans⟩

/-- Every smooth countable Borel equivalence relation on a standard Borel space admits a Borel
selector `σ : X → X`. -/
theorem IsSmooth.exists_borel_selector {E : Setoid X}
    (hE_smooth : E.IsSmooth) (hE_cnt : E.IsCountableBorel) :
    ∃ σ : X → X, Measurable σ ∧ (∀ x : X, E x (σ x)) ∧ ∀ x y : X, E x y → σ x = σ y :=
  let ⟨_, _, _, σ, hσ_meas, _, hσ_rel, hσ_inv⟩ :=
    hE_smooth.exists_borel_isTransversal_and_selector hE_cnt
  ⟨σ, hσ_meas, hσ_rel, hσ_inv⟩

/-- Any Borel equivalence relation on a standard Borel space admitting a Borel transversal `T`
admits a Borel selector landing in `T`. -/
theorem IsTransversal.exists_borel_selector_of_isBorel {E : Setoid X} {T : Set X}
    (hT_trans : E.IsTransversal T) (hT_meas : MeasurableSet T) (hE : E.IsBorel) :
    ∃ σ : X → X, Measurable σ ∧ (∀ x : X, σ x ∈ T) ∧
      (∀ x : X, E x (σ x)) ∧ ∀ x y : X, E x y → σ x = σ y := by
  by_cases hne : Nonempty X
  · let R : Set (X × X) := {p : X × X | E p.1 p.2 ∧ p.2 ∈ T}
    have hR_meas : MeasurableSet R :=
      hE.measurableSet_setOf.inter (hT_meas.preimage measurable_snd)
    have hR_sec : ∀ x : X, (Descriptive.verticalSection R x).encard ≤ (1 : ℕ) := fun x ↦ by
      have heq : Descriptive.verticalSection R x = T ∩ {y : X | E x y} := by
        ext y; simp [R, Descriptive.mem_verticalSection, and_comm]
      rw [heq, Nat.cast_one]
      exact (isTransversal_iff_encard_eq_one.mp hT_trans x).le
    let σ : X → X := Descriptive.borelSectionSelector R
    have hσ_meas : Measurable σ := hR_meas.measurable_borelSectionSelector hR_sec
    have hσ_in : ∀ x : X, (x, σ x) ∈ R := fun x ↦ by
      obtain ⟨y, hyT, hxy⟩ := isCompleteSection_iff_exists.mp hT_trans.isCompleteSection x
      exact Descriptive.mk_borelSectionSelector_mem hR_sec ⟨(x, y), ⟨hxy, hyT⟩, rfl⟩
    refine ⟨σ, hσ_meas, fun x ↦ (hσ_in x).2, fun x ↦ (hσ_in x).1, fun x y hxy ↦ ?_⟩
    exact hT_trans.unique_mem (hσ_in x).2 (hσ_in y).2 (hσ_in x).1 (E.trans hxy (hσ_in y).1)
  · exact ⟨id, measurable_id, fun x ↦ False.elim (hne ⟨x⟩),
      fun x ↦ False.elim (hne ⟨x⟩), fun x _ ↦ False.elim (hne ⟨x⟩)⟩

/-- Any Borel equivalence relation on a standard Borel space admitting a Borel transversal is
smooth. -/
theorem IsBorel.isSmooth_of_isTransversal {E : Setoid X} {T : Set X}
    (hE : E.IsBorel) (hT_meas : MeasurableSet T) (hT_trans : E.IsTransversal T) : E.IsSmooth := by
  obtain ⟨σ, hσ_meas, _, hσ_rel, hσ_inv⟩ :=
    hT_trans.exists_borel_selector_of_isBorel hT_meas hE
  have hred : E.BorelReducible (⊥ : Setoid X) :=
    borelReducible_iff.mpr ⟨σ, hσ_meas, fun x y ↦
      ⟨hσ_inv x y, fun hxy ↦ E.trans (hσ_rel x) (hxy ▸ E.symm (hσ_rel y))⟩⟩
  exact hred.isSmooth (isSmooth_bot_iff.mpr inferInstance)

/-- Characterization of smoothness for countable Borel equivalence relations on a standard Borel
space by existence of a Borel transversal. -/
theorem IsCountableBorel.isSmooth_iff_exists_borel_isTransversal {E : Setoid X}
    (hE : E.IsCountableBorel) :
    E.IsSmooth ↔ ∃ T : Set X, MeasurableSet T ∧ E.IsTransversal T :=
  ⟨fun hS ↦ hS.exists_borel_isTransversal hE,
    fun ⟨_, hT_meas, hT_trans⟩ ↦ hE.isBorel.isSmooth_of_isTransversal hT_meas hT_trans⟩

end SmoothBorelTransversalAndGenerators

end Setoid

namespace Descriptive

section BorelIndex

variable {X : Type*}

/-- Least generator index `n : ℕ` with `g n x = y` (returning `0` if none exists). -/
noncomputable def borelPairIndex (g : ℕ → X → X) (x y : X) : ℕ :=
  @dite _ (∃ n : ℕ, g n x = y) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

lemma borelPairIndex_def (g : ℕ → X → X) (x y : X) :
    borelPairIndex g x y =
      @dite _ (∃ n : ℕ, g n x = y) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := rfl

/-- When `∃ n, g n x = y`, `g (borelPairIndex g x y) x = y`. -/
theorem apply_borelPairIndex_eq {g : ℕ → X → X} {x y : X} (hex : ∃ n : ℕ, g n x = y) :
    g (borelPairIndex g x y) x = y := by
  rw [borelPairIndex_def]
  split_ifs
  exact @Nat.find_spec _ (Classical.decPred _) hex

/-- Minimality of `borelPairIndex`: if `g n x = y`, then `borelPairIndex g x y ≤ n`. -/
theorem borelPairIndex_le {g : ℕ → X → X} {x y : X} {n : ℕ} (hn : g n x = y) :
    borelPairIndex g x y ≤ n := by
  have hex : ∃ m : ℕ, g m x = y := ⟨n, hn⟩
  rw [borelPairIndex_def]
  split_ifs
  exact @Nat.find_min' _ (Classical.decPred _) hex n hn

/-- When `g 0 = id`, `borelPairIndex g x y = 0` holds iff `x = y` (assuming `∃ n, g n x = y`). -/
theorem borelPairIndex_eq_zero_iff {g : ℕ → X → X} (hg0 : g 0 = id) {x y : X}
    (hex : ∃ n : ℕ, g n x = y) : borelPairIndex g x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq := apply_borelPairIndex_eq hex
    rwa [h, hg0] at heq
  · subst h
    exact Nat.eq_zero_of_le_zero (borelPairIndex_le (n := 0) (by rw [hg0]; rfl))

/-- Section index of `x : X` relative to generator family `g : ℕ → X → X` and selector
`σ : X → X`, defined as `borelPairIndex g (σ x) x`. -/
noncomputable def borelSectionIndex (g : ℕ → X → X) (σ : X → X) (x : X) : ℕ :=
  borelPairIndex g (σ x) x

lemma borelSectionIndex_def (g : ℕ → X → X) (σ : X → X) (x : X) :
    borelSectionIndex g σ x = borelPairIndex g (σ x) x := rfl

/-- When `∃ n, g n (σ x) = x`, `g (borelSectionIndex g σ x) (σ x) = x`. -/
theorem apply_borelSectionIndex_eq {g : ℕ → X → X} {σ : X → X} {x : X}
    (hex : ∃ n : ℕ, g n (σ x) = x) : g (borelSectionIndex g σ x) (σ x) = x :=
  apply_borelPairIndex_eq hex

/-- When `g 0 = id` and `∃ n, g n (σ x) = x`, `borelSectionIndex g σ x = 0 ↔ σ x = x`. -/
theorem borelSectionIndex_eq_zero_iff {g : ℕ → X → X} (hg0 : g 0 = id) {σ : X → X} {x : X}
    (hex : ∃ n : ℕ, g n (σ x) = x) : borelSectionIndex g σ x = 0 ↔ σ x = x :=
  borelPairIndex_eq_zero_iff hg0 hex

/-- On each `E`-class where `σ` is constant and hits every point via `g`,
`borelSectionIndex g σ` is injective. -/
theorem injOn_borelSectionIndex {E : Setoid X} {g : ℕ → X → X} {σ : X → X}
    (hσ_inv : ∀ x y : X, E x y → σ x = σ y) (hgen : ∀ x : X, ∃ n : ℕ, g n (σ x) = x)
    (x₀ : X) : Set.InjOn (borelSectionIndex g σ) {y : X | E x₀ y} := by
  intro y₁ hy₁ y₂ hy₂ heq
  have hσ_eq : σ y₁ = σ y₂ := hσ_inv y₁ y₂ (E.trans (E.symm hy₁) hy₂)
  calc
    y₁ = g (borelSectionIndex g σ y₁) (σ y₁) := (apply_borelSectionIndex_eq (hgen y₁)).symm
    _ = g (borelSectionIndex g σ y₂) (σ y₂) := by rw [heq, hσ_eq]
    _ = y₂ := apply_borelSectionIndex_eq (hgen y₂)

end BorelIndex

section BorelWellorder

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- On a standard Borel space `X`, `fun p : X × X ↦ borelPairIndex g p.1 p.2` is measurable
whenever every `g n : X → X` is measurable. -/
theorem measurable_borelPairIndex {g : ℕ → X → X} (hg : ∀ n : ℕ, Measurable (g n)) :
    Measurable (fun p : X × X ↦ borelPairIndex g p.1 p.2) := by
  have hhit : ∀ k : ℕ, MeasurableSet {p : X × X | g k p.1 = p.2} := fun k ↦
    ((hg k).comp measurable_fst).measurableSet_eq_of_standardBorel measurable_snd
  have hex_meas : MeasurableSet {p : X × X | ∃ k : ℕ, g k p.1 = p.2} := by
    have heq : {p : X × X | ∃ k : ℕ, g k p.1 = p.2} = ⋃ k : ℕ, {p : X × X | g k p.1 = p.2} := by
      ext p; simp
    exact heq ▸ MeasurableSet.iUnion hhit
  have hfind_eq : ∀ k : ℕ, {p : X × X | (∃ m : ℕ, g m p.1 = p.2) ∧ borelPairIndex g p.1 p.2 = k} =
      {p : X × X | g k p.1 = p.2} ∩ ⋂ j : Fin k, {p : X × X | g j.val p.1 = p.2}ᶜ := fun k ↦ by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · rintro ⟨hex, hidx⟩
      have hk : g k p.1 = p.2 := hidx ▸ apply_borelPairIndex_eq hex
      refine ⟨hk, fun j hj ↦ ?_⟩
      have hle : borelPairIndex g p.1 p.2 ≤ j.val := borelPairIndex_le hj
      omega
    · rintro ⟨hk, hlt⟩
      have hex : ∃ m : ℕ, g m p.1 = p.2 := ⟨k, hk⟩
      refine ⟨hex, le_antisymm (borelPairIndex_le hk) ?_⟩
      by_contra hlt_k
      have hj_lt : borelPairIndex g p.1 p.2 < k := not_le.mp hlt_k
      exact hlt ⟨borelPairIndex g p.1 p.2, hj_lt⟩ (apply_borelPairIndex_eq hex)
  have hfind_meas : ∀ k : ℕ,
      MeasurableSet {p : X × X | (∃ m : ℕ, g m p.1 = p.2) ∧ borelPairIndex g p.1 p.2 = k} :=
    fun k ↦ (hfind_eq k) ▸ (hhit k).inter (MeasurableSet.iInter fun j ↦ (hhit j.val).compl)
  have hpre_sing : ∀ n : ℕ,
      MeasurableSet ((fun p : X × X ↦ borelPairIndex g p.1 p.2) ⁻¹' {n}) := fun n ↦ by
    cases n with
    | zero =>
      have heq : (fun p : X × X ↦ borelPairIndex g p.1 p.2) ⁻¹' {0} =
          {p : X × X | (∃ m : ℕ, g m p.1 = p.2) ∧ borelPairIndex g p.1 p.2 = 0} ∪
            {p : X × X | ∃ m : ℕ, g m p.1 = p.2}ᶜ := by
        ext p
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, mem_compl_iff]
        by_cases hex : ∃ m : ℕ, g m p.1 = p.2
        · simp [hex]
        · simp [hex, borelPairIndex_def]
      exact heq ▸ (hfind_meas 0).union hex_meas.compl
    | succ k =>
      have heq : (fun p : X × X ↦ borelPairIndex g p.1 p.2) ⁻¹' {k + 1} =
          {p : X × X | (∃ m : ℕ, g m p.1 = p.2) ∧ borelPairIndex g p.1 p.2 = k + 1} := by
        ext p
        simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
        by_cases hex : ∃ m : ℕ, g m p.1 = p.2
        · simp [hex]
        · simp [hex, borelPairIndex_def]
      exact heq ▸ hfind_meas (k + 1)
  intro B _
  have heqB : (fun p : X × X ↦ borelPairIndex g p.1 p.2) ⁻¹' B =
      ⋃ n ∈ B, (fun p : X × X ↦ borelPairIndex g p.1 p.2) ⁻¹' {n} := by
    ext p; simp
  rw [heqB]
  exact MeasurableSet.biUnion (Set.to_countable B) fun n _ ↦ hpre_sing n

/-- Measurability of `Descriptive.borelSectionIndex g σ` whenever `g n` and `σ` are measurable. -/
theorem measurable_borelSectionIndex {g : ℕ → X → X} (hg : ∀ n : ℕ, Measurable (g n))
    {σ : X → X} (hσ : Measurable σ) : Measurable (borelSectionIndex g σ) :=
  (measurable_borelPairIndex hg).comp (hσ.prodMk measurable_id)

end BorelWellorder

end Descriptive

namespace Setoid

section BorelWellorder

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- **Borel classwise well-ordering relative to a Borel selector**: for any countable Borel
equivalence relation `E` on a standard Borel space `X` and any Borel selector `σ : X → X`, there
exists a Borel well-founded strict order `lt : X → X → Prop` restricting to a well-order on every
`E`-equivalence class with `σ x` as its least element. -/
theorem IsCountableBorel.exists_borel_wellorder_of_borelSelector {E : Setoid X}
    (hE : E.IsCountableBorel) {σ : X → X} (hσ_meas : Measurable σ)
    (hσ_rel : ∀ x : X, E x (σ x)) (hσ_inv : ∀ x y : X, E x y → σ x = σ y) :
    ∃ lt : X → X → Prop,
      MeasurableSet {p : X × X | lt p.1 p.2} ∧
      WellFounded lt ∧
      (∀ x y : X, lt x y → E x y) ∧
      (∀ x y z : X, lt x y → lt y z → lt x z) ∧
      (∀ x y : X, E x y → lt x y ∨ x = y ∨ lt y x) ∧
      (∀ x y : X, E x y → σ x ≠ y → lt (σ x) y) := by
  obtain ⟨g, hg0, hg_meas, hg_rel⟩ := hE.exists_measurable_generators_id
  let idx : X → ℕ := Descriptive.borelSectionIndex g σ
  have hidx_meas : Measurable idx := Descriptive.measurable_borelSectionIndex hg_meas hσ_meas
  have hgen : ∀ x : X, ∃ n : ℕ, g n (σ x) = x := fun x ↦
    (hg_rel (σ x) x).mp (E.symm (hσ_rel x))
  let lt : X → X → Prop := fun x y ↦ E x y ∧ idx x < idx y
  refine ⟨lt, ?_, ?_, fun _ _ h ↦ h.1, fun _ _ _ h₁ h₂ ↦ ⟨E.trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩,
    fun x y hxy ↦ ?_, fun x y hxy hne ↦ ?_⟩
  · have hlt_nat : MeasurableSet {p : ℕ × ℕ | p.1 < p.2} := MeasurableSet.of_discrete
    have hidx_lt : MeasurableSet {p : X × X | idx p.1 < idx p.2} :=
      (hidx_meas.prodMap hidx_meas) hlt_nat
    exact hE.measurableSet_graph.inter hidx_lt
  · exact Subrelation.wf (fun h ↦ h.2) (InvImage.wf idx Nat.lt_wfRel.wf)
  · rcases lt_trichotomy (idx x) (idx y) with hlt | heq | hgt
    · exact Or.inl ⟨hxy, hlt⟩
    · exact Or.inr (Or.inl (Descriptive.injOn_borelSectionIndex hσ_inv hgen x (E.refl x) hxy heq))
    · exact Or.inr (Or.inr ⟨E.symm hxy, hgt⟩)
  · have hσ_zero : idx (σ x) = 0 :=
      (Descriptive.borelSectionIndex_eq_zero_iff hg0 (hgen (σ x))).mpr
        (hσ_inv (σ x) x (E.symm (hσ_rel x)))
    have hy_ne_zero : idx y ≠ 0 := by
      intro hy0
      have hy_eq : σ y = y := (Descriptive.borelSectionIndex_eq_zero_iff hg0 (hgen y)).mp hy0
      exact hne ((hσ_inv x y hxy).trans hy_eq)
    exact ⟨E.trans (E.symm (hσ_rel x)) hxy, hσ_zero ▸ Nat.pos_of_ne_zero hy_ne_zero⟩

/-- Every smooth countable Borel equivalence relation on a standard Borel space admits a Borel
well-founded strict order restricting to a well-order on each equivalence class. -/
theorem IsCountableBorel.exists_borel_wellorder_of_isSmooth {E : Setoid X}
    (hE : E.IsCountableBorel) (hS : E.IsSmooth) :
    ∃ lt : X → X → Prop,
      MeasurableSet {p : X × X | lt p.1 p.2} ∧
      WellFounded lt ∧
      (∀ x y : X, lt x y → E x y) ∧
      (∀ x y z : X, lt x y → lt y z → lt x z) ∧
      (∀ x y : X, E x y → lt x y ∨ x = y ∨ lt y x) := by
  obtain ⟨_, hσ_meas, hσ_rel, hσ_inv⟩ := hS.exists_borel_selector hE
  obtain ⟨lt, hm, hwf, hrel, htr, htri, _⟩ :=
    hE.exists_borel_wellorder_of_borelSelector hσ_meas hσ_rel hσ_inv
  exact ⟨lt, hm, hwf, hrel, htr, htri⟩

end BorelWellorder

end Setoid

/-! ### 6. Generalized eventual equality `E₀(X)` -/

namespace Descriptive

section EventualEqSetoid

/-- Generalized eventual equality `E₀(X)` on `ℕ → X` (`Filter.germSetoid Filter.atTop X`): two
sequences are equivalent iff they agree from some index onwards. -/
def eventualEqSetoid (X : Type*) : Setoid (ℕ → X) :=
  Filter.germSetoid Filter.atTop X

lemma eventualEqSetoid_def (X : Type*) :
    eventualEqSetoid X = Filter.germSetoid Filter.atTop X := rfl

@[simp, grind =]
lemma eventualEqSetoid_iff {X : Type*} {x y : ℕ → X} :
    eventualEqSetoid X x y ↔ ∀ᶠ n in Filter.atTop, x n = y n := Iff.rfl

/-- Explicit index form of `Descriptive.eventualEqSetoid`. -/
lemma eventualEqSetoid_iff_exists {X : Type*} {x y : ℕ → X} :
    eventualEqSetoid X x y ↔ ∃ N : ℕ, ∀ n ≥ N, x n = y n :=
  Filter.eventually_atTop

/-- `Descriptive.eventualEqSetoid Bool` coincides with `TauCeti.eZero`. -/
theorem eventualEqSetoid_bool_eq_eZero : eventualEqSetoid Bool = TauCeti.eZero :=
  Setoid.ext fun _ _ ↦ (TauCeti.eZero_iff).symm

/-- For any measurable space `X` with measurable diagonal (`[MeasurableEq X]`),
`Descriptive.eventualEqSetoid X` is a Borel equivalence relation on `ℕ → X`. -/
theorem isBorel_eventualEqSetoid (X : Type*) [MeasurableSpace X] [MeasurableEq X] :
    (eventualEqSetoid X).IsBorel := by
  rw [Setoid.isBorel_iff]
  have hgraph : {p : (ℕ → X) × (ℕ → X) | eventualEqSetoid X p.1 p.2} =
      ⋃ n : ℕ, ⋂ m : ℕ, ⋂ _ : n ≤ m, {p : (ℕ → X) × (ℕ → X) | p.1 m = p.2 m} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, eventualEqSetoid_iff_exists, mem_iUnion, mem_iInter]
  rw [hgraph]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_eq_fun ((measurable_pi_apply m).comp measurable_fst)
      ((measurable_pi_apply m).comp measurable_snd)

/-- For any countable measurable space `X` with measurable diagonal,
`Descriptive.eventualEqSetoid X` is countable Borel. -/
theorem isCountableBorel_eventualEqSetoid (X : Type*) [Countable X] [MeasurableSpace X]
    [MeasurableEq X] : (eventualEqSetoid X).IsCountableBorel := by
  refine (Setoid.isCountableBorel_iff _).mpr ⟨isBorel_eventualEqSetoid X, fun x ↦ ?_⟩
  let patch : (N : ℕ) → (Fin N → X) → (ℕ → X) := fun N f m ↦
    if h : m < N then f ⟨m, h⟩ else x m
  have hcov : {y : ℕ → X | eventualEqSetoid X x y} ⊆
      ⋃ N : ℕ, Set.range (patch N) := fun y hy ↦ by
    obtain ⟨N, hN⟩ := eventualEqSetoid_iff_exists.mp hy
    refine mem_iUnion.mpr ⟨N, ⟨fun i ↦ y i.val, funext fun m ↦ ?_⟩⟩
    dsimp only [patch]
    split_ifs with h
    · rfl
    · exact hN m (Nat.le_of_not_lt h)
  exact (countable_iUnion fun N ↦ countable_range (patch N)).mono hcov

/-- Whenever `X` is nontrivial, `Descriptive.eventualEqSetoid X` is aperiodic. -/
theorem isAperiodic_eventualEqSetoid (X : Type*) [Nontrivial X] :
    (eventualEqSetoid X).IsAperiodic := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  intro x
  let f : ℕ → (ℕ → X) := fun n m ↦ if m = n then (if x m = a then b else a) else x m
  refine infinite_of_injective_forall_mem (f := f) (fun m n hmn ↦ by_contra fun hne ↦ ?_)
    fun n ↦ ?_
  · have hm := congr_fun hmn m
    simp only [f, ↓reduceIte] at hm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hm
    split_ifs at hm with hxm
    · exact hab (hm.trans hxm).symm
    · exact hxm hm.symm
  · rw [mem_ofPred_eq, eventualEqSetoid_iff]
    exact (eventually_gt_atTop n).mono fun m hm ↦ by simp [f, hm.ne']

/-- Whenever `X` is nontrivial, `TauCeti.eZero` Borel-embeds into `Descriptive.eventualEqSetoid X`
for any measurable space structure on `X`. -/
theorem borelEmbeddable_eZero_eventualEqSetoid (X : Type*) [MeasurableSpace X] [Nontrivial X] :
    TauCeti.eZero.BorelEmbeddable (eventualEqSetoid X) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  let ι : Bool → X := fun c ↦ if c then b else a
  have hι_inj : Function.Injective ι := by
    intro c₁ c₂ hc
    cases c₁ <;> cases c₂ <;> simp_all [ι, hab.symm]
  let f : (ℕ → Bool) → (ℕ → X) := fun x n ↦ ι (x n)
  refine ⟨f, Measurable.of_eval fun n ↦ (measurable_of_countable ι).comp (measurable_pi_apply n),
    fun x y hxy ↦ funext fun n ↦ hι_inj (congr_fun hxy n), fun x y ↦ ?_⟩
  rw [TauCeti.eZero_iff, eventualEqSetoid_iff]
  refine eventually_congr (Eventually.of_forall fun n ↦ ?_)
  exact hι_inj.eq_iff.symm

/-- Whenever `X` is nontrivial, `Descriptive.eventualEqSetoid X` is not smooth. -/
theorem not_isSmooth_eventualEqSetoid (X : Type*) [MeasurableSpace X] [Nontrivial X] :
    ¬ (eventualEqSetoid X).IsSmooth := fun h ↦
  TauCeti.not_isSmooth_eZero ((borelEmbeddable_eZero_eventualEqSetoid X).isSmooth h)

/-- Sharpness witness for `[Nontrivial X]`: on `Unit`, `Descriptive.eventualEqSetoid Unit` is
smooth (indeed, all sequences are equal). -/
lemma isSmooth_eventualEqSetoid_unit : (eventualEqSetoid Unit).IsSmooth := by
  refine Setoid.isSmooth_iff.mpr ⟨fun _ _ ↦ false, measurable_const, fun x y ↦ ?_⟩
  have hxy : x = y := funext fun _ ↦ Subsingleton.elim _ _
  simp [hxy]

/-- Negative witness on `ℝ`: `Descriptive.eventualEqSetoid ℝ` is not countable Borel. -/
lemma not_isCountableBorel_eventualEqSetoid_real :
    ¬ (eventualEqSetoid ℝ).IsCountableBorel := by
  intro h
  let x₀ : ℕ → ℝ := fun _ ↦ 0
  let ι : ℝ → (ℕ → ℝ) := fun r n ↦ if n = 0 then r else 0
  have hι_inj : Function.Injective ι := fun r₁ r₂ h ↦ by simpa [ι] using congr_fun h 0
  have hsub : Set.range ι ⊆ {y : ℕ → ℝ | eventualEqSetoid ℝ x₀ y} := by
    rintro _ ⟨r, rfl⟩
    rw [mem_ofPred_eq, eventualEqSetoid_iff_exists]
    exact ⟨1, fun n hn ↦ by simp [ι, x₀, show n ≠ 0 by omega]⟩
  have hcnt_rng : (Set.range ι).Countable := (h.countable_equivClass x₀).mono hsub
  have hcnt_univ : (Set.univ : Set ℝ).Countable := by
    simpa [Set.preimage_range] using hcnt_rng.preimage hι_inj
  exact Cardinal.not_countable_real hcnt_univ

end EventualEqSetoid

end Descriptive
