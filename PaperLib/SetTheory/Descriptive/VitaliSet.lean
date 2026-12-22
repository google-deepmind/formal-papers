module

public import PaperLib.SetTheory.Descriptive.BernsteinSet
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.SetTheory.Descriptive.Vitali

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Partial Vitali Sets, Vitali Sets, Non-Measurability, and Michalski's Bernstein–Vitali Theorem

This module develops partial Vitali sets (`Descriptive.IsPartialVitaliSet`) and full Vitali sets
(`Descriptive.IsVitaliSet`) on `ℝ` as partial and full transversals for `TauCeti.vitaliRel` and the
additive quotient `ℝ ⧸ (Rat.castHom ℝ).toAddMonoidHom.range`, proves both canonical selector
extension (`Descriptive.partialVitaliExtend`) and Zorn maximal extension
(`Descriptive.IsPartialVitaliSet.exists_isVitaliSet_superset_zorn`), constructs a bounded Vitali
transversal `Descriptive.vitaliSetIco ⊆ [0, 1)`, establishes continuum cardinality and Vitali's
Lebesgue non-null-measurability theorem (`¬ NullMeasurableSet`) for positive-outer-measure partial
Vitali sets and all Vitali sets, and formalizes Michalski's transfinite construction
`Descriptive.michalskiVitaliSet : Set ℝ` of a subset that is simultaneously a Vitali set and a
Bernstein set.

## Main declarations

- `Descriptive.IsPartialVitaliSet`, `Descriptive.isPartialVitaliSet_def`,
  `Descriptive.isPartialVitaliSet_iff`, `Descriptive.isPartialVitaliSet_iff_vitaliRel`,
  `Descriptive.isPartialVitaliSet_iff_injOn_vitaliRel`,
  `Descriptive.isPartialVitaliSet_iff_injOn_quotient`, `Descriptive.isPartialVitaliSet_tfae`:
  partial Vitali sets, bridges to `TauCeti.vitaliRel`, and quotient/translate characterizations.
- `Descriptive.IsVitaliSet`, `Descriptive.isVitaliSet_def`, `Descriptive.isVitaliSet_iff`,
  `Descriptive.isVitaliSet_iff_bijOn_vitaliRel`, `Descriptive.isVitaliSet_iff_bijOn_quotient`,
  `Descriptive.isVitaliSet_tfae`: Vitali sets and `TauCeti.vitaliRel` transversal equivalences.
- `Descriptive.partialVitaliSelector`, `Descriptive.partialVitaliExtend`,
  `Descriptive.IsPartialVitaliSet.exists_isVitaliSet_superset`,
  `Descriptive.IsPartialVitaliSet.exists_isVitaliSet_superset_zorn`,
  `Descriptive.vitaliSetIco`: canonical selector extension, Zorn maximal extension, and bounded
  Vitali set in `[0, 1)`.
- `Descriptive.IsVitaliSet.card_eq_continuum`,
  `Descriptive.IsPartialVitaliSet.volume_eq_zero_of_nullMeasurableSet`,
  `Descriptive.IsPartialVitaliSet.not_nullMeasurableSet_of_volume_pos`,
  `Descriptive.IsVitaliSet.not_nullMeasurableSet`, `Descriptive.IsVitaliSet.not_measurableSet`:
  continuum cardinality and Lebesgue non-null-measurability.
- `Descriptive.michalskiPrevSat`, `Descriptive.michalskiStep`, `Descriptive.michalskiPairs`,
  `Descriptive.michalskiSeedPt`, `Descriptive.michalskiVitaliSet`,
  `Descriptive.isVitaliSet_michalskiVitaliSet`, `Descriptive.isBernsteinSet_michalskiVitaliSet`,
  `Descriptive.exists_isVitaliSet_and_isBernsteinSet`: Michalski's Bernstein–Vitali theorem and
  `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace Descriptive

section PartialVitaliSets

open Set

/-- A subset `P ⊆ ℝ` is a **partial Vitali set** (`Descriptive.IsPartialVitaliSet P`) if any two
elements of `P` whose difference is rational are equal, equivalently `P` contains at most one
representative from each `TauCeti.vitaliRel` class in `ℝ`. -/
def IsPartialVitaliSet (P : Set ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, x ∈ P → ∀ ⦃y : ℝ⦄, y ∈ P → (∃ q : ℚ, x - y = q) → x = y

lemma isPartialVitaliSet_def (P : Set ℝ) :
    IsPartialVitaliSet P =
      ∀ ⦃x : ℝ⦄, x ∈ P → ∀ ⦃y : ℝ⦄, y ∈ P → (∃ q : ℚ, x - y = q) → x = y :=
  rfl

@[simp, grind =]
theorem isPartialVitaliSet_iff {P : Set ℝ} :
    IsPartialVitaliSet P ↔
      ∀ ⦃x : ℝ⦄, x ∈ P → ∀ ⦃y : ℝ⦄, y ∈ P → (∃ q : ℚ, x - y = q) → x = y :=
  Iff.rfl

/-- Bridge to `TauCeti.vitaliRel`: `P` is a partial Vitali set iff distinct points of `P` are
inequivalent under `TauCeti.vitaliRel`. -/
theorem isPartialVitaliSet_iff_vitaliRel {P : Set ℝ} :
    IsPartialVitaliSet P ↔ ∀ ⦃x : ℝ⦄, x ∈ P → ∀ ⦃y : ℝ⦄, y ∈ P → TauCeti.vitaliRel x y → x = y := by
  refine ⟨fun hP x hx y hy hrel ↦ ?_, fun h x hx y hy ⟨q, hq⟩ ↦ h hx hy ?_⟩
  · obtain ⟨q, hq⟩ := TauCeti.vitaliRel_iff.mp hrel
    exact hP hx hy ⟨-q, by push_cast; linarith⟩
  · exact TauCeti.vitaliRel_iff.mpr ⟨-q, by push_cast; linarith⟩

/-- Quotient-injectivity bridge to `TauCeti.vitaliRel`: `P` is a partial Vitali set iff
`Quotient.mk TauCeti.vitaliRel` is injective on `P`. -/
theorem isPartialVitaliSet_iff_injOn_vitaliRel {P : Set ℝ} :
    IsPartialVitaliSet P ↔ Set.InjOn (Quotient.mk TauCeti.vitaliRel) P := by
  rw [isPartialVitaliSet_iff_vitaliRel]
  exact ⟨fun h x hx y hy hq ↦ h hx hy (Quotient.exact hq),
    fun h x hx y hy hrel ↦ h hx hy (Quotient.sound hrel)⟩

/-- Two elements of a partial Vitali set whose difference is rational are equal. -/
theorem IsPartialVitaliSet.eq_of_sub_eq_rat {P : Set ℝ} (hP : IsPartialVitaliSet P) {x y : ℝ}
    (hx : x ∈ P) (hy : y ∈ P) {q : ℚ} (hq : x - y = q) : x = y :=
  hP hx hy ⟨q, hq⟩

/-- Distinct elements of a partial Vitali set never differ by a rational number. -/
theorem IsPartialVitaliSet.sub_ne_rat {P : Set ℝ} (hP : IsPartialVitaliSet P) {x y : ℝ}
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (q : ℚ) : x - y ≠ q :=
  fun hq ↦ hxy (hP.eq_of_sub_eq_rat hx hy hq)

/-- Shifting an element of a partial Vitali set by a nonzero rational leaves the set. -/
theorem IsPartialVitaliSet.add_rat_notMem {P : Set ℝ} (hP : IsPartialVitaliSet P) {x : ℝ}
    (hx : x ∈ P) {q : ℚ} (hq : q ≠ 0) : x + (q : ℝ) ∉ P := by
  intro hxq
  have heq : x + (q : ℝ) = x := hP.eq_of_sub_eq_rat hxq hx (add_sub_cancel_left x (q : ℝ))
  have hq0 : (q : ℝ) = 0 := by linarith
  exact hq (Rat.cast_injective (hq0.trans Rat.cast_zero.symm))

/-- Every nonzero rational translate of a partial Vitali set `P` is disjoint from `P`. -/
theorem IsPartialVitaliSet.disjoint_image_add_rat {P : Set ℝ} (hP : IsPartialVitaliSet P)
    {q : ℚ} (hq : q ≠ 0) : Disjoint ((· + (q : ℝ)) '' P) P := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩
  exact hP.add_rat_notMem hx hq

/-- Characterization of `IsPartialVitaliSet` by disjointness from nonzero rational translates. -/
theorem isPartialVitaliSet_iff_disjoint_translate {P : Set ℝ} :
    IsPartialVitaliSet P ↔ ∀ q : ℚ, q ≠ 0 → Disjoint ((· + (q : ℝ)) '' P) P := by
  refine ⟨fun hP q hq ↦ hP.disjoint_image_add_rat hq, fun h x hx y hy ⟨q, hq⟩ ↦ ?_⟩
  by_contra hxy
  have hq0 : q ≠ 0 := fun h0 ↦ hxy (sub_eq_zero.mp (by simpa [h0] using hq))
  exact Set.disjoint_left.mp (h q hq0) ⟨y, hy, by linarith⟩ hx

/-- Characterization of `IsPartialVitaliSet` by disjointness from positive rational translates. -/
theorem isPartialVitaliSet_iff_disjoint_translate_pos {P : Set ℝ} :
    IsPartialVitaliSet P ↔ ∀ q : ℚ, 0 < q → Disjoint ((· + (q : ℝ)) '' P) P := by
  rw [isPartialVitaliSet_iff_disjoint_translate]
  refine ⟨fun h q hq ↦ h q hq.ne', fun h q hq ↦ ?_⟩
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxq
    have hmem : x + (q : ℝ) + ((-q : ℚ) : ℝ) = x := by push_cast; ring
    exact Set.disjoint_left.mp (h (-q) (neg_pos.mpr hneg)) ⟨x + (q : ℝ), hxq, hmem⟩ hx
  · exact h q hpos

/-- All rational translates `(P + q)_{q : ℚ}` of a partial Vitali set `P` are pairwise disjoint. -/
theorem IsPartialVitaliSet.pairwise_disjoint_image_add_rat {P : Set ℝ}
    (hP : IsPartialVitaliSet P) :
    Pairwise fun q₁ q₂ : ℚ ↦ Disjoint ((· + (q₁ : ℝ)) '' P) ((· + (q₂ : ℝ)) '' P) := by
  intro q₁ q₂ hne
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hy_eq⟩
  have hxy : x - y = ((q₂ - q₁ : ℚ) : ℝ) := by push_cast; linarith
  cases hP.eq_of_sub_eq_rat hx hy hxy
  exact hne (Rat.cast_injective (add_left_cancel hy_eq.symm))

/-- Characterization of `IsPartialVitaliSet` by pairwise disjointness of rational translates. -/
theorem isPartialVitaliSet_iff_pairwise_disjoint_translate {P : Set ℝ} :
    IsPartialVitaliSet P ↔
      Pairwise fun q₁ q₂ : ℚ ↦ Disjoint ((· + (q₁ : ℝ)) '' P) ((· + (q₂ : ℝ)) '' P) :=
  ⟨IsPartialVitaliSet.pairwise_disjoint_image_add_rat,
    fun h ↦ isPartialVitaliSet_iff_disjoint_translate.mpr fun q hq ↦ by simpa using h hq⟩

/-- Additive-quotient injectivity characterization of `IsPartialVitaliSet`. -/
theorem isPartialVitaliSet_iff_injOn_quotient {P : Set ℝ} :
    IsPartialVitaliSet P ↔
      Set.InjOn (QuotientAddGroup.mk : ℝ → ℝ ⧸ (Rat.castHom ℝ).toAddMonoidHom.range) P := by
  refine ⟨fun hP x hx y hy hquot ↦ ?_, fun hinj x hx y hy ⟨q, hq⟩ ↦ hinj hx hy ?_⟩
  · rw [QuotientAddGroup.eq, AddMonoidHom.mem_range] at hquot
    obtain ⟨q, hq⟩ := hquot
    have hcast : (q : ℝ) = -x + y := by simpa using hq
    exact hP.eq_of_sub_eq_rat hx hy (q := -q) (by push_cast; linarith)
  · rw [QuotientAddGroup.eq, AddMonoidHom.mem_range]
    exact ⟨-q, by simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      Rat.coe_castHom, Rat.cast_neg]; linarith⟩

/-- Six-way `TFAE` equivalence for `Descriptive.IsPartialVitaliSet`. -/
theorem isPartialVitaliSet_tfae (P : Set ℝ) :
    List.TFAE
      [IsPartialVitaliSet P,
        ∀ q : ℚ, q ≠ 0 → Disjoint ((· + (q : ℝ)) '' P) P,
        ∀ q : ℚ, 0 < q → Disjoint ((· + (q : ℝ)) '' P) P,
        Pairwise fun q₁ q₂ : ℚ ↦ Disjoint ((· + (q₁ : ℝ)) '' P) ((· + (q₂ : ℝ)) '' P),
        Set.InjOn (QuotientAddGroup.mk : ℝ → ℝ ⧸ (Rat.castHom ℝ).toAddMonoidHom.range) P,
        Set.InjOn (Quotient.mk TauCeti.vitaliRel) P] := by
  tfae_have 1 ↔ 2 := isPartialVitaliSet_iff_disjoint_translate
  tfae_have 1 ↔ 3 := isPartialVitaliSet_iff_disjoint_translate_pos
  tfae_have 1 ↔ 4 := isPartialVitaliSet_iff_pairwise_disjoint_translate
  tfae_have 1 ↔ 5 := isPartialVitaliSet_iff_injOn_quotient
  tfae_have 1 ↔ 6 := isPartialVitaliSet_iff_injOn_vitaliRel
  tfae_finish

/-- Any subset of a partial Vitali set is a partial Vitali set. -/
theorem IsPartialVitaliSet.mono {P₁ P₂ : Set ℝ} (hP₂ : IsPartialVitaliSet P₂) (hsub : P₁ ⊆ P₂) :
    IsPartialVitaliSet P₁ :=
  fun _ hx _ hy hq ↦ hP₂ (hsub hx) (hsub hy) hq

/-- The empty set is a partial Vitali set. -/
theorem isPartialVitaliSet_empty : IsPartialVitaliSet ∅ := by simp

/-- Every singleton `{x} ⊆ ℝ` is a partial Vitali set. -/
theorem isPartialVitaliSet_singleton (x : ℝ) : IsPartialVitaliSet {x} :=
  fun _ ha _ hb _ ↦ (mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm

/-- Right real translation preserves partial Vitali sets. -/
theorem IsPartialVitaliSet.image_add_right {P : Set ℝ} (hP : IsPartialVitaliSet P) (c : ℝ) :
    IsPartialVitaliSet ((· + c) '' P) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨q, hq⟩
  rw [hP.eq_of_sub_eq_rat hx hy (q := q) (by linarith)]

/-- Right translation invariance equivalence for `IsPartialVitaliSet`. -/
theorem isPartialVitaliSet_image_add_right_iff {P : Set ℝ} (c : ℝ) :
    IsPartialVitaliSet ((· + c) '' P) ↔ IsPartialVitaliSet P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_add_right c⟩
  have himg : (· + -c) '' ((· + c) '' P) = P := by ext x; simp [add_assoc]
  exact himg ▸ h.image_add_right (-c)

/-- Negation preserves partial Vitali sets. -/
theorem IsPartialVitaliSet.image_neg {P : Set ℝ} (hP : IsPartialVitaliSet P) :
    IsPartialVitaliSet (Neg.neg '' P) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨q, hq⟩
  rw [hP.eq_of_sub_eq_rat hx hy (q := -q) (by push_cast; linarith)]

/-- Negation invariance equivalence for `IsPartialVitaliSet`. -/
theorem isPartialVitaliSet_image_neg_iff {P : Set ℝ} :
    IsPartialVitaliSet (Neg.neg '' P) ↔ IsPartialVitaliSet P := by
  refine ⟨fun h ↦ ?_, IsPartialVitaliSet.image_neg⟩
  have himg : Neg.neg '' (Neg.neg '' P) = P := by ext x; simp
  exact himg ▸ h.image_neg

/-- `{0, 1} ⊆ ℝ` is not a partial Vitali set since `1 - 0 = 1 ∈ ℚ`. -/
theorem not_isPartialVitaliSet_insert_zero_one : ¬ IsPartialVitaliSet ({0, 1} : Set ℝ) :=
  fun h ↦ one_ne_zero (h.eq_of_sub_eq_rat (by simp) (by simp) (q := 1) (by norm_num))

/-- The entire real line `ℝ` is not a partial Vitali set. -/
theorem not_isPartialVitaliSet_univ : ¬ IsPartialVitaliSet (univ : Set ℝ) :=
  fun h ↦ not_isPartialVitaliSet_insert_zero_one (h.mono (subset_univ _))

end PartialVitaliSets

section VitaliSetsAndExtension

open Set

/-- A subset `V ⊆ ℝ` is a **Vitali set** (`Descriptive.IsVitaliSet V`) if it is a partial Vitali
set that meets every additive coset of `ℚ` in `ℝ` (i.e., a full transversal for
`TauCeti.vitaliRel`). -/
def IsVitaliSet (V : Set ℝ) : Prop :=
  IsPartialVitaliSet V ∧ ∀ x : ℝ, ∃ y ∈ V, ∃ q : ℚ, x - y = q

lemma isVitaliSet_def (V : Set ℝ) :
    IsVitaliSet V = (IsPartialVitaliSet V ∧ ∀ x : ℝ, ∃ y ∈ V, ∃ q : ℚ, x - y = q) :=
  rfl

@[simp, grind =]
theorem isVitaliSet_iff {V : Set ℝ} :
    IsVitaliSet V ↔ IsPartialVitaliSet V ∧ ∀ x : ℝ, ∃ y ∈ V, ∃ q : ℚ, x - y = q :=
  Iff.rfl

/-- Every Vitali set is a partial Vitali set. -/
theorem IsVitaliSet.isPartialVitaliSet {V : Set ℝ} (hV : IsVitaliSet V) : IsPartialVitaliSet V :=
  hV.1

/-- Every real number `x` differs by a rational from some `y ∈ V`. -/
theorem IsVitaliSet.exists_rep {V : Set ℝ} (hV : IsVitaliSet V) (x : ℝ) :
    ∃ y ∈ V, ∃ q : ℚ, x - y = q :=
  hV.2 x

/-- Every real number `x` admits a unique representative `y ∈ V` with `x - y ∈ ℚ`. -/
theorem IsVitaliSet.existsUnique_rep {V : Set ℝ} (hV : IsVitaliSet V) (x : ℝ) :
    ∃! y : ℝ, y ∈ V ∧ ∃ q : ℚ, x - y = q := by
  obtain ⟨y, hyV, q, hq⟩ := hV.exists_rep x
  refine ⟨y, ⟨hyV, q, hq⟩, ?_⟩
  rintro y' ⟨hy'V, q', hq'⟩
  exact hV.isPartialVitaliSet.eq_of_sub_eq_rat hy'V hyV (q := q - q') (by push_cast; linarith)

/-- Unique-representative characterization of `IsVitaliSet`. -/
theorem isVitaliSet_iff_existsUnique_rep {V : Set ℝ} :
    IsVitaliSet V ↔ ∀ x : ℝ, ∃! y : ℝ, y ∈ V ∧ ∃ q : ℚ, x - y = q :=
  ⟨IsVitaliSet.existsUnique_rep, fun h ↦ ⟨fun x hx y hy ⟨q, hq⟩ ↦
    (h x).unique ⟨hx, 0, by simp⟩ ⟨hy, q, hq⟩,
    fun x ↦ let ⟨y, ⟨hyV, hq⟩, _⟩ := h x; ⟨y, hyV, hq⟩⟩⟩

/-- **Transversal bridge to `TauCeti.vitaliRel`**: `V` is a Vitali set if and only if every `x : ℝ`
is `TauCeti.vitaliRel`-equivalent to a unique `y ∈ V`. -/
theorem isVitaliSet_iff_existsUnique_vitaliRel {V : Set ℝ} :
    IsVitaliSet V ↔ ∀ x : ℝ, ∃! y : ℝ, y ∈ V ∧ TauCeti.vitaliRel x y := by
  rw [isVitaliSet_iff_existsUnique_rep]
  refine forall_congr' fun x ↦ existsUnique_congr fun y ↦ and_congr_right fun _ ↦ ?_
  rw [TauCeti.vitaliRel_iff]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩, fun ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩⟩

/-- **Quotient-bijection bridge to `TauCeti.vitaliRel`**: `V` is a Vitali set if and only if
`Quotient.mk TauCeti.vitaliRel` maps `V` bijectively onto `Quotient TauCeti.vitaliRel`. -/
theorem isVitaliSet_iff_bijOn_vitaliRel {V : Set ℝ} :
    IsVitaliSet V ↔ Set.BijOn (Quotient.mk TauCeti.vitaliRel) V univ := by
  refine ⟨fun hV ↦ ⟨mapsTo_univ _ _, isPartialVitaliSet_iff_injOn_vitaliRel.mp
    hV.isPartialVitaliSet, fun c _ ↦ ?_⟩, fun hbij ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨y, ⟨hyV, hrel⟩, -⟩ := (isVitaliSet_iff_existsUnique_vitaliRel.mp hV) x
    exact ⟨y, hyV, Quotient.sound (TauCeti.vitaliRel.symm hrel)⟩
  · refine ⟨isPartialVitaliSet_iff_injOn_vitaliRel.mpr hbij.injOn, fun x ↦ ?_⟩
    obtain ⟨y, hyV, hEq⟩ := hbij.surjOn (mem_univ (Quotient.mk TauCeti.vitaliRel x))
    obtain ⟨q, hq⟩ := TauCeti.vitaliRel_iff.mp (Quotient.exact hEq)
    exact ⟨y, hyV, q, hq.symm⟩

/-- Additive-quotient bijection characterization of `IsVitaliSet`. -/
theorem isVitaliSet_iff_bijOn_quotient {V : Set ℝ} :
    IsVitaliSet V ↔
      Set.BijOn (QuotientAddGroup.mk : ℝ → ℝ ⧸ (Rat.castHom ℝ).toAddMonoidHom.range) V univ := by
  refine ⟨fun hV ↦ ⟨mapsTo_univ _ _,
    isPartialVitaliSet_iff_injOn_quotient.mp hV.isPartialVitaliSet, fun c _ ↦ ?_⟩, fun hbij ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨y, hyV, q, hq⟩ := hV.exists_rep x
    refine ⟨y, hyV, ?_⟩
    rw [QuotientAddGroup.eq, AddMonoidHom.mem_range]
    exact ⟨q, by simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      Rat.coe_castHom]; linarith⟩
  · refine ⟨isPartialVitaliSet_iff_injOn_quotient.mpr hbij.injOn, fun x ↦ ?_⟩
    obtain ⟨y, hyV, hy_eq⟩ := hbij.surjOn (mem_univ (QuotientAddGroup.mk x))
    rw [QuotientAddGroup.eq, AddMonoidHom.mem_range] at hy_eq
    obtain ⟨q, hq⟩ := hy_eq
    have hcast : (q : ℝ) = -y + x := by simpa using hq
    exact ⟨y, hyV, q, by linarith⟩

/-- Every Vitali set is nonempty. -/
theorem IsVitaliSet.nonempty {V : Set ℝ} (hV : IsVitaliSet V) : V.Nonempty :=
  let ⟨y, hyV, _⟩ := hV.exists_rep 0; ⟨y, hyV⟩

/-- The empty set is not a Vitali set. -/
theorem not_isVitaliSet_empty : ¬ IsVitaliSet (∅ : Set ℝ) :=
  fun h ↦ not_nonempty_empty h.nonempty

/-- The entire real line `ℝ` is not a Vitali set. -/
theorem not_isVitaliSet_univ : ¬ IsVitaliSet (univ : Set ℝ) :=
  fun h ↦ not_isPartialVitaliSet_univ h.isPartialVitaliSet

/-- Right real translation preserves Vitali sets. -/
theorem IsVitaliSet.image_add_right {V : Set ℝ} (hV : IsVitaliSet V) (c : ℝ) :
    IsVitaliSet ((· + c) '' V) := by
  refine ⟨hV.isPartialVitaliSet.image_add_right c, fun x ↦ ?_⟩
  obtain ⟨y, hyV, q, hq⟩ := hV.exists_rep (x - c)
  exact ⟨y + c, ⟨y, hyV, rfl⟩, q, by linarith⟩

/-- Right translation invariance equivalence for `IsVitaliSet`. -/
theorem isVitaliSet_image_add_right_iff {V : Set ℝ} (c : ℝ) :
    IsVitaliSet ((· + c) '' V) ↔ IsVitaliSet V := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_add_right c⟩
  have himg : (· + -c) '' ((· + c) '' V) = V := by ext x; simp [add_assoc]
  exact himg ▸ h.image_add_right (-c)

/-- Negation preserves Vitali sets. -/
theorem IsVitaliSet.image_neg {V : Set ℝ} (hV : IsVitaliSet V) :
    IsVitaliSet (Neg.neg '' V) := by
  refine ⟨hV.isPartialVitaliSet.image_neg, fun x ↦ ?_⟩
  obtain ⟨y, hyV, q, hq⟩ := hV.exists_rep (-x)
  exact ⟨-y, ⟨y, hyV, rfl⟩, -q, by push_cast; linarith⟩

/-- Negation invariance equivalence for `IsVitaliSet`. -/
theorem isVitaliSet_image_neg_iff {V : Set ℝ} :
    IsVitaliSet (Neg.neg '' V) ↔ IsVitaliSet V := by
  refine ⟨fun h ↦ ?_, IsVitaliSet.image_neg⟩
  have himg : Neg.neg '' (Neg.neg '' V) = V := by ext x; simp
  exact himg ▸ h.image_neg

/-- Nonzero rational translates of a Vitali set `V` are disjoint from `V`. -/
theorem IsVitaliSet.disjoint_image_add_rat {V : Set ℝ} (hV : IsVitaliSet V) {q : ℚ}
    (hq : q ≠ 0) : Disjoint ((· + (q : ℝ)) '' V) V :=
  hV.isPartialVitaliSet.disjoint_image_add_rat hq

/-- Rational translates `(V + q)_{q : ℚ}` of a Vitali set `V` are pairwise disjoint. -/
theorem IsVitaliSet.pairwise_disjoint_image_add_rat {V : Set ℝ} (hV : IsVitaliSet V) :
    Pairwise fun q₁ q₂ : ℚ ↦ Disjoint ((· + (q₁ : ℝ)) '' V) ((· + (q₂ : ℝ)) '' V) :=
  hV.isPartialVitaliSet.pairwise_disjoint_image_add_rat

/-- The countable union of all rational translates of a Vitali set covers `ℝ`. -/
theorem IsVitaliSet.iUnion_image_add_rat {V : Set ℝ} (hV : IsVitaliSet V) :
    (⋃ q : ℚ, (· + (q : ℝ)) '' V) = univ := by
  ext x
  simp only [mem_iUnion, mem_image, mem_univ, iff_true]
  obtain ⟨y, hyV, q, hq⟩ := hV.exists_rep x
  exact ⟨q, y, hyV, by linarith⟩

/-- Disjoint-partition characterization of `IsVitaliSet`. -/
theorem isVitaliSet_iff_disjoint_and_iUnion {V : Set ℝ} :
    IsVitaliSet V ↔
      (∀ q : ℚ, q ≠ 0 → Disjoint ((· + (q : ℝ)) '' V) V) ∧
        (⋃ q : ℚ, (· + (q : ℝ)) '' V) = univ := by
  refine ⟨fun hV ↦ ⟨fun _ hq ↦ hV.disjoint_image_add_rat hq, hV.iUnion_image_add_rat⟩, ?_⟩
  rintro ⟨hdisj, hcov⟩
  refine ⟨isPartialVitaliSet_iff_disjoint_translate.mpr hdisj, fun x ↦ ?_⟩
  have hx : x ∈ ⋃ q : ℚ, (· + (q : ℝ)) '' V := hcov ▸ mem_univ x
  rcases mem_iUnion.mp hx with ⟨q, y, hyV, rfl⟩
  exact ⟨y, hyV, q, add_sub_cancel_left y (q : ℝ)⟩

/-- Five-way `TFAE` equivalence for `Descriptive.IsVitaliSet`. -/
theorem isVitaliSet_tfae (V : Set ℝ) :
    List.TFAE
      [IsVitaliSet V,
        ∀ x : ℝ, ∃! y : ℝ, y ∈ V ∧ ∃ q : ℚ, x - y = q,
        Set.BijOn (QuotientAddGroup.mk : ℝ → ℝ ⧸ (Rat.castHom ℝ).toAddMonoidHom.range) V univ,
        Set.BijOn (Quotient.mk TauCeti.vitaliRel) V univ,
        (∀ q : ℚ, q ≠ 0 → Disjoint ((· + (q : ℝ)) '' V) V) ∧
          (⋃ q : ℚ, (· + (q : ℝ)) '' V) = univ] := by
  tfae_have 1 ↔ 2 := isVitaliSet_iff_existsUnique_rep
  tfae_have 1 ↔ 3 := isVitaliSet_iff_bijOn_quotient
  tfae_have 1 ↔ 4 := isVitaliSet_iff_bijOn_vitaliRel
  tfae_have 1 ↔ 5 := isVitaliSet_iff_disjoint_and_iUnion
  tfae_finish

/-- Choice selector assigning to each `TauCeti.vitaliRel` coset `c : Quotient TauCeti.vitaliRel` an
element of `P` representing `c` when `P` meets `c`, and `Quotient.out c` otherwise. -/
noncomputable def partialVitaliSelector (P : Set ℝ) (c : Quotient TauCeti.vitaliRel) : ℝ :=
  let _ := Classical.propDecidable (∃ y ∈ P, Quotient.mk TauCeti.vitaliRel y = c)
  if h : ∃ y ∈ P, Quotient.mk TauCeti.vitaliRel y = c then h.choose else Quotient.out c

lemma partialVitaliSelector_def (P : Set ℝ) (c : Quotient TauCeti.vitaliRel) :
    partialVitaliSelector P c =
      (let _ := Classical.propDecidable (∃ y ∈ P, Quotient.mk TauCeti.vitaliRel y = c)
       if h : ∃ y ∈ P, Quotient.mk TauCeti.vitaliRel y = c then h.choose else Quotient.out c) :=
  rfl

/-- `partialVitaliSelector P c` always represents the coset `c`. -/
@[simp, grind =]
theorem mk_partialVitaliSelector (P : Set ℝ) (c : Quotient TauCeti.vitaliRel) :
    Quotient.mk TauCeti.vitaliRel (partialVitaliSelector P c) = c := by
  classical
  dsimp [partialVitaliSelector]
  split_ifs with h
  · exact h.choose_spec.2
  · exact Quotient.out_eq c

/-- On the coset of `x ∈ P` for a partial Vitali set `P`, `partialVitaliSelector` returns `x`. -/
theorem IsPartialVitaliSet.partialVitaliSelector_mk_eq {P : Set ℝ} (hP : IsPartialVitaliSet P)
    {x : ℝ} (hx : x ∈ P) :
    partialVitaliSelector P (Quotient.mk TauCeti.vitaliRel x) = x := by
  classical
  let c := Quotient.mk TauCeti.vitaliRel x
  have hex : ∃ y ∈ P, Quotient.mk TauCeti.vitaliRel y = c := ⟨x, hx, rfl⟩
  have hsel : partialVitaliSelector P c = hex.choose := by
    dsimp [partialVitaliSelector]
    simp only [hex, ↓reduceDIte]
  rw [hsel]
  exact (isPartialVitaliSet_iff_injOn_vitaliRel.mp hP) hex.choose_spec.1 hx hex.choose_spec.2

/-- Canonical Vitali transversal extending `P ⊆ ℝ`, defined as `range (partialVitaliSelector P)`. -/
noncomputable def partialVitaliExtend (P : Set ℝ) : Set ℝ :=
  range (partialVitaliSelector P)

lemma partialVitaliExtend_def (P : Set ℝ) :
    partialVitaliExtend P = range (partialVitaliSelector P) :=
  rfl

@[simp, grind =]
theorem mem_partialVitaliExtend_iff {P : Set ℝ} {x : ℝ} :
    x ∈ partialVitaliExtend P ↔
      ∃ c : Quotient TauCeti.vitaliRel, partialVitaliSelector P c = x :=
  Iff.rfl

/-- For every subset `P ⊆ ℝ`, `partialVitaliExtend P` is a Vitali set. -/
theorem isVitaliSet_partialVitaliExtend (P : Set ℝ) : IsVitaliSet (partialVitaliExtend P) := by
  rw [isVitaliSet_iff_bijOn_vitaliRel]
  refine ⟨mapsTo_univ _ _, ?_, fun c _ ↦ ⟨partialVitaliSelector P c, ⟨c, rfl⟩,
    mk_partialVitaliSelector P c⟩⟩
  rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ heq
  rw [mk_partialVitaliSelector, mk_partialVitaliSelector] at heq
  rw [heq]

/-- When `P` is a partial Vitali set, `P ⊆ partialVitaliExtend P`. -/
theorem subset_partialVitaliExtend {P : Set ℝ} (hP : IsPartialVitaliSet P) :
    P ⊆ partialVitaliExtend P :=
  fun x hx ↦ ⟨Quotient.mk TauCeti.vitaliRel x, hP.partialVitaliSelector_mk_eq hx⟩

/-- Every partial Vitali set extends to a Vitali set containing it. -/
theorem IsPartialVitaliSet.exists_isVitaliSet_superset {P : Set ℝ} (hP : IsPartialVitaliSet P) :
    ∃ V : Set ℝ, P ⊆ V ∧ IsVitaliSet V :=
  ⟨partialVitaliExtend P, subset_partialVitaliExtend hP, isVitaliSet_partialVitaliExtend P⟩

/-- **Zorn maximal characterization**: a subset `V ⊆ ℝ` is a Vitali set if and only if it is a
maximal partial Vitali set under `⊆`, and Zorn's lemma (`zorn_subset_nonempty`) extends every
partial Vitali set `P` to a maximal partial Vitali set `V ⊇ P` that is a Vitali set. -/
theorem IsPartialVitaliSet.exists_isVitaliSet_superset_zorn {P : Set ℝ}
    (hP : IsPartialVitaliSet P) :
    ∃ V : Set ℝ, P ⊆ V ∧ Maximal IsPartialVitaliSet V ∧ IsVitaliSet V := by
  obtain ⟨V, hPV, hmax⟩ := zorn_subset_nonempty {Q : Set ℝ | IsPartialVitaliSet Q}
    (fun c hcS hchain hne ↦ ⟨⋃₀ c, fun x ⟨Q₁, h₁, hx₁⟩ y ⟨Q₂, h₂, hy₂⟩ hq ↦ by
      rcases hchain.total h₁ h₂ with hle | hle
      · exact hcS h₂ (hle hx₁) hy₂ hq
      · exact hcS h₁ hx₁ (hle hy₂) hq,
      fun Q hQ ↦ subset_sUnion_of_mem hQ⟩) P hP
  refine ⟨V, hPV, hmax, hmax.prop, fun x ↦ ?_⟩
  by_contra! hnone
  have hins : IsPartialVitaliSet (insert x V) := by
    intro u hu v hv ⟨q, hq⟩
    rcases mem_insert_iff.mp hu with rfl | huV <;> rcases mem_insert_iff.mp hv with rfl | hvV
    · rfl
    · exact (hnone v hvV q hq).elim
    · exact (hnone u huV (-q) (by push_cast; linarith)).elim
    · exact hmax.prop huV hvV ⟨q, hq⟩
  have hxV : x ∈ V := hmax.le_of_ge hins (subset_insert x V) (mem_insert x V)
  exact hnone x hxV 0 (by simp)

/-- Canonical bounded Vitali transversal `Descriptive.vitaliSetIco ⊆ [0, 1)`, obtained as the
fractional parts `Int.fract (Quotient.out c)` of coset representatives of `TauCeti.vitaliRel`. -/
noncomputable def vitaliSetIco : Set ℝ :=
  range fun c : Quotient TauCeti.vitaliRel ↦ Int.fract (Quotient.out c)

lemma vitaliSetIco_def :
    vitaliSetIco = range fun c : Quotient TauCeti.vitaliRel ↦ Int.fract (Quotient.out c) :=
  rfl

@[simp, grind =]
theorem mem_vitaliSetIco_iff {x : ℝ} :
    x ∈ vitaliSetIco ↔ ∃ c : Quotient TauCeti.vitaliRel, Int.fract (Quotient.out c) = x :=
  Iff.rfl

/-- `Descriptive.vitaliSetIco` is contained in `[0, 1)`. -/
theorem vitaliSetIco_subset_Ico : vitaliSetIco ⊆ Ico 0 1 := by
  rintro _ ⟨c, rfl⟩
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private lemma mk_fract_out_vitaliRel (c : Quotient TauCeti.vitaliRel) :
    Quotient.mk TauCeti.vitaliRel (Int.fract (Quotient.out c)) = c := by
  have hrel : TauCeti.vitaliRel (Int.fract (Quotient.out c)) (Quotient.out c) :=
    TauCeti.vitaliRel_iff.mpr ⟨⌊Quotient.out c⌋, by
      push_cast; linarith [Int.self_sub_fract (Quotient.out c)]⟩
  exact (Quotient.sound hrel).trans (Quotient.out_eq c)

/-- `Descriptive.vitaliSetIco` is a Vitali set in `[0, 1)`. -/
theorem isVitaliSet_vitaliSetIco : IsVitaliSet vitaliSetIco := by
  rw [isVitaliSet_iff_bijOn_vitaliRel]
  refine ⟨mapsTo_univ _ _, ?_, fun c _ ↦
    ⟨Int.fract (Quotient.out c), ⟨c, rfl⟩, mk_fract_out_vitaliRel c⟩⟩
  rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ heq
  rw [mk_fract_out_vitaliRel, mk_fract_out_vitaliRel] at heq
  rw [heq]

/-- Existence of a Vitali set contained in `[0, 1)`. -/
theorem exists_isVitaliSet_subset_Ico : ∃ V : Set ℝ, V ⊆ Ico 0 1 ∧ IsVitaliSet V :=
  ⟨vitaliSetIco, vitaliSetIco_subset_Ico, isVitaliSet_vitaliSetIco⟩

end VitaliSetsAndExtension

section CardinalityAndNonMeasurability

open Set Cardinal MeasureTheory

/-- Every Vitali set `V ⊆ ℝ` has cardinality `𝔠` (immediately via `TauCeti.mk_quotient_vitaliRel`
and `isVitaliSet_iff_bijOn_vitaliRel`). -/
theorem IsVitaliSet.card_eq_continuum {V : Set ℝ} (hV : IsVitaliSet V) : #V = 𝔠 := by
  rw [Cardinal.mk_congr ((isVitaliSet_iff_bijOn_vitaliRel.mp hV).equiv _),
    Cardinal.mk_univ, TauCeti.mk_quotient_vitaliRel]

/-- Every Vitali set `V ⊆ ℝ` is uncountable. -/
theorem IsVitaliSet.not_countable {V : Set ℝ} (hV : IsVitaliSet V) : ¬ V.Countable :=
  fun hcnt ↦ not_lt_of_ge (hV.card_eq_continuum ▸ hcnt.le_aleph0) Cardinal.aleph0_lt_continuum

/-- Every Vitali set `V ⊆ ℝ` has a `[Nontrivial]` subtype carrier. -/
theorem IsVitaliSet.nontrivial_coe {V : Set ℝ} (hV : IsVitaliSet V) : Nontrivial V := by
  rw [← Cardinal.one_lt_iff_nontrivial, hV.card_eq_continuum]
  exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum

/-- Every Lebesgue null-measurable partial Vitali set contained in `[a, b]` has measure zero. -/
theorem IsPartialVitaliSet.volume_eq_zero_of_subset_Icc {P : Set ℝ} (hP : IsPartialVitaliSet P)
    (hPm : NullMeasurableSet P volume) {a b : ℝ} (hsub : P ⊆ Icc a b) : volume P = 0 := by
  by_contra hP0
  let qSeq : ℕ → ℚ := fun k ↦ 1 / ((k : ℚ) + 1)
  have hq_inj : Function.Injective qSeq := fun k₁ k₂ hk ↦ by
    have hp₁ : ((k₁ : ℚ) + 1) ≠ 0 := by positivity
    have hp₂ : ((k₂ : ℚ) + 1) ≠ 0 := by positivity
    have heq : (k₁ : ℚ) + 1 = (k₂ : ℚ) + 1 := by simpa [qSeq, div_eq_div_iff hp₁ hp₂] using hk
    exact Nat.cast_injective (add_right_cancel heq)
  let S : ℕ → Set ℝ := fun k ↦ (· + (qSeq k : ℝ)) '' P
  have hS_disj : Pairwise (Function.onFun (AEDisjoint volume) S) := fun k₁ k₂ hne ↦
    Disjoint.aedisjoint (hP.pairwise_disjoint_image_add_rat (hq_inj.ne hne))
  have hS_meas : ∀ k : ℕ, NullMeasurableSet (S k) volume := fun k ↦ by
    dsimp [S]
    rw [Set.image_add_right]
    exact hPm.preimage (quasiMeasurePreserving_add_right volume (-(qSeq k : ℝ)))
  have hS_sub : (⋃ k : ℕ, S k) ⊆ Icc a (b + 1) := by
    rintro _ ⟨_, ⟨k, rfl⟩, x, hxP, rfl⟩
    obtain ⟨hxa, hxb⟩ := hsub hxP
    have hk0 : (0 : ℚ) ≤ (k : ℚ) + 1 := by positivity
    have hq0 : (0 : ℝ) ≤ (qSeq k : ℝ) :=
      (Rat.cast_nonneg (K := ℝ)).mpr (div_nonneg zero_le_one hk0)
    have hq1 : (qSeq k : ℝ) ≤ 1 := by
      simpa [qSeq] using (Rat.cast_le (K := ℝ)).mpr
        (div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg k)) hk0)
    exact ⟨by linarith, by linarith⟩
  have htop : volume (⋃ k : ℕ, S k) = ⊤ := by
    rw [measure_iUnion₀ hS_disj hS_meas]
    simp_rw [S, Set.image_add_right, measure_preimage_add_right]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hP0
  have hfin : volume (⋃ k : ℕ, S k) < ⊤ :=
    (measure_mono hS_sub).trans_lt (Real.volume_Icc.trans_lt ENNReal.ofReal_lt_top)
  exact hfin.ne htop

/-- Every Lebesgue null-measurable partial Vitali set `P ⊆ ℝ` has Lebesgue measure zero. -/
theorem IsPartialVitaliSet.volume_eq_zero_of_nullMeasurableSet {P : Set ℝ}
    (hP : IsPartialVitaliSet P) (hPm : NullMeasurableSet P volume) : volume P = 0 := by
  have hcov : P = ⋃ N : ℕ, P ∩ Icc (-(N : ℝ)) N := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    exact ⟨N, hx, neg_le.mp ((neg_le_abs x).trans hN), (le_abs_self x).trans hN⟩
  rw [hcov, measure_iUnion_null_iff]
  exact fun N ↦ (hP.mono inter_subset_left).volume_eq_zero_of_subset_Icc
    (hPm.inter measurableSet_Icc.nullMeasurableSet) inter_subset_right

/-- **Non-measurability of positive-outer-measure partial Vitali sets**: if `P ⊆ ℝ` is a partial
Vitali set with `0 < volume P`, then `P` is not Lebesgue null-measurable (`¬ NullMeasurableSet P
volume`). -/
theorem IsPartialVitaliSet.not_nullMeasurableSet_of_volume_pos {P : Set ℝ}
    (hP : IsPartialVitaliSet P) (hpos : 0 < volume P) : ¬ NullMeasurableSet P volume :=
  fun hPm ↦ hpos.ne' (hP.volume_eq_zero_of_nullMeasurableSet hPm)

/-- If `P ⊆ ℝ` is a partial Vitali set with `0 < volume P`, then `P` is not Borel measurable. -/
theorem IsPartialVitaliSet.not_measurableSet_of_volume_pos {P : Set ℝ}
    (hP : IsPartialVitaliSet P) (hpos : 0 < volume P) : ¬ MeasurableSet P :=
  fun hm ↦ hP.not_nullMeasurableSet_of_volume_pos hpos hm.nullMeasurableSet

/-- Every Vitali set `V ⊆ ℝ` has strictly positive Lebesgue outer measure `0 < volume V`. -/
theorem IsVitaliSet.volume_pos {V : Set ℝ} (hV : IsVitaliSet V) : 0 < volume V := by
  rw [pos_iff_ne_zero]
  intro hV0
  have huniv0 : volume (univ : Set ℝ) = 0 := by
    rw [← hV.iUnion_image_add_rat, measure_iUnion_null_iff]
    intro q
    rw [Set.image_add_right, measure_preimage_add_right, hV0]
  have h1 : volume (Icc (0 : ℝ) 1) ≤ volume (univ : Set ℝ) := measure_mono (subset_univ _)
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, huniv0] at h1
  exact one_ne_zero (le_bot_iff.mp h1)

/-- **Vitali's non-measurability theorem** (`NullMeasurableSet` strength): no Vitali set `V ⊆ ℝ` is
Lebesgue null-measurable. -/
theorem IsVitaliSet.not_nullMeasurableSet {V : Set ℝ} (hV : IsVitaliSet V) :
    ¬ NullMeasurableSet V volume :=
  hV.isPartialVitaliSet.not_nullMeasurableSet_of_volume_pos hV.volume_pos

/-- **Vitali's non-measurability theorem**: no Vitali set `V ⊆ ℝ` is Borel measurable. -/
theorem IsVitaliSet.not_measurableSet {V : Set ℝ} (hV : IsVitaliSet V) : ¬ MeasurableSet V :=
  fun hm ↦ hV.not_nullMeasurableSet hm.nullMeasurableSet

end CardinalityAndNonMeasurability

section MichalskiBernsteinVitali

open Set Cardinal

private lemma nonempty_sdiff_of_card_lt_continuum {F S : Set ℝ} (hF : #F = 𝔠) (hS : #S < 𝔠) :
    (F \ S).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
  exact not_lt_of_ge (hF.symm.le.trans (Cardinal.mk_le_mk_of_subset hne)) hS

/-- Union of all `ℚ`-cosets of coordinates chosen strictly prior to stage `α < 𝔠.ord`. -/
def michalskiPrevSat (α : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ β : Cardinal.continuum.{0}.ord.ToType, β < α → ℝ × ℝ) : Set ℝ :=
  range fun p : ({β : Cardinal.continuum.{0}.ord.ToType // β < α} × ℚ) × Bool ↦
    (if p.2 then (prev p.1.1.val p.1.1.property).1 else (prev p.1.1.val p.1.1.property).2) +
        (p.1.2 : ℝ)

lemma michalskiPrevSat_def (α : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ β : Cardinal.continuum.{0}.ord.ToType, β < α → ℝ × ℝ) :
    michalskiPrevSat α prev =
      range fun p : ({β : Cardinal.continuum.{0}.ord.ToType // β < α} × ℚ) × Bool ↦
        (if p.2 then (prev p.1.1.val p.1.1.property).1 else (prev p.1.1.val p.1.1.property).2) +
            (p.1.2 : ℝ) :=
  rfl

/-- Existence of a coset-disjoint pair inside `(bernsteinEnumClosed α).carrier` outside prior
cosets. -/
lemma michalskiStep_exists (α : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ β : Cardinal.continuum.{0}.ord.ToType, β < α → ℝ × ℝ) :
    ∃ p : ℝ × ℝ, p.1 ∈ (bernsteinEnumClosed α).carrier ∧
      p.2 ∈ (bernsteinEnumClosed α).carrier ∧ p.1 ∉ michalskiPrevSat α prev ∧
      p.2 ∉ michalskiPrevSat α prev ∧ ∀ q : ℚ, p.2 ≠ p.1 + (q : ℝ) := by
  let F := (bernsteinEnumClosed α).carrier
  have hF : #F = 𝔠 := card_eq_continuum_of_isClosed_not_countable_real
    (bernsteinEnumClosed α).isClosed (bernsteinEnumClosed α).not_countable
  have hι : #{β : Cardinal.continuum.{0}.ord.ToType // β < α} < 𝔠 :=
    card_Iio_continuum_ord_toType_lt α
  have hrat : #ℚ < 𝔠 := Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum
  have hbool : #Bool < 𝔠 :=
    (mk_lt_aleph0 Bool).trans Cardinal.aleph0_lt_continuum
  have hU : #(michalskiPrevSat α prev) < 𝔠 := by
    calc #(michalskiPrevSat α prev)
        ≤ #(({β : Cardinal.continuum.{0}.ord.ToType // β < α} × ℚ) × Bool) :=
          Cardinal.mk_range_le
      _ = (#{β : Cardinal.continuum.{0}.ord.ToType // β < α} * #ℚ) * #Bool := by
          simp [Cardinal.mk_prod]
      _ < 𝔠 := Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum
          (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hι hrat) hbool
  obtain ⟨x, hxF, hxU⟩ := nonempty_sdiff_of_card_lt_continuum hF hU
  let S : Set ℝ := michalskiPrevSat α prev ∪ range fun q : ℚ ↦ x + (q : ℝ)
  have hS : #S < 𝔠 := (Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hU (Cardinal.mk_range_le.trans_lt hrat))
  obtain ⟨y, hyF, hyS⟩ := nonempty_sdiff_of_card_lt_continuum hF hS
  exact ⟨(x, y), hxF, hyF, hxU, fun hyU ↦ hyS (Or.inl hyU),
    fun q hyeq ↦ hyS (Or.inr ⟨q, hyeq.symm⟩)⟩

/-- Transfinite step selecting `(x_α, y_α)` in distinct `ℚ`-cosets inside `(bernsteinEnumClosed
α).carrier` outside all prior `ℚ`-cosets. -/
noncomputable def michalskiStep (α : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ β : Cardinal.continuum.{0}.ord.ToType, β < α → ℝ × ℝ) : ℝ × ℝ :=
  (michalskiStep_exists α prev).choose

lemma michalskiStep_def (α : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ β : Cardinal.continuum.{0}.ord.ToType, β < α → ℝ × ℝ) :
    michalskiStep α prev = (michalskiStep_exists α prev).choose :=
  rfl

/-- Transfinite sequence of pairs `(x_α, y_α) ∈ ℝ × ℝ` defined by well-founded recursion along
`Cardinal.continuum.{0}.ord.ToType`. -/
noncomputable def michalskiPairs : Cardinal.continuum.{0}.ord.ToType → ℝ × ℝ :=
  WellFoundedLT.fix michalskiStep

lemma michalskiPairs_def : michalskiPairs = WellFoundedLT.fix michalskiStep :=
  rfl

/-- Well-founded recursion unfolding equation for `michalskiPairs` (intentionally not `@[simp]`). -/
theorem michalskiPairs_eq (α : Cardinal.continuum.{0}.ord.ToType) :
    michalskiPairs α = michalskiStep α (fun β _ ↦ michalskiPairs β) :=
  WellFoundedLT.fix_eq michalskiStep α

private lemma michalskiPairs_spec (α : Cardinal.continuum.{0}.ord.ToType) :
    (michalskiPairs α).1 ∈ (bernsteinEnumClosed α).carrier ∧
      (michalskiPairs α).2 ∈ (bernsteinEnumClosed α).carrier ∧
      (michalskiPairs α).1 ∉ michalskiPrevSat α (fun β _ ↦ michalskiPairs β) ∧
      (michalskiPairs α).2 ∉ michalskiPrevSat α (fun β _ ↦ michalskiPairs β) ∧
      ∀ q : ℚ, (michalskiPairs α).2 ≠ (michalskiPairs α).1 + (q : ℝ) := by
  rw [michalskiPairs_eq, michalskiStep_def]
  exact (michalskiStep_exists α (fun β _ ↦ michalskiPairs β)).choose_spec

theorem michalskiPairs_fst_mem_carrier (α : Cardinal.continuum.{0}.ord.ToType) :
    (michalskiPairs α).1 ∈ (bernsteinEnumClosed α).carrier :=
  (michalskiPairs_spec α).1

theorem michalskiPairs_snd_mem_carrier (α : Cardinal.continuum.{0}.ord.ToType) :
    (michalskiPairs α).2 ∈ (bernsteinEnumClosed α).carrier :=
  (michalskiPairs_spec α).2.1

theorem michalskiPairs_fst_notMem_michalskiPrevSat (α : Cardinal.continuum.{0}.ord.ToType) :
    (michalskiPairs α).1 ∉ michalskiPrevSat α (fun β _ ↦ michalskiPairs β) :=
  (michalskiPairs_spec α).2.2.1

theorem michalskiPairs_snd_notMem_michalskiPrevSat (α : Cardinal.continuum.{0}.ord.ToType) :
    (michalskiPairs α).2 ∉ michalskiPrevSat α (fun β _ ↦ michalskiPairs β) :=
  (michalskiPairs_spec α).2.2.2.1

theorem michalskiPairs_snd_ne_fst_add_rat (α : Cardinal.continuum.{0}.ord.ToType) (q : ℚ) :
    (michalskiPairs α).2 ≠ (michalskiPairs α).1 + (q : ℝ) :=
  (michalskiPairs_spec α).2.2.2.2 q

/-- Michalski's seed map sending `(α, true)` to `x_α` and `(α, false)` to `y_α + 1`. -/
noncomputable def michalskiSeedPt (p : Cardinal.continuum.{0}.ord.ToType × Bool) : ℝ :=
  if p.2 then (michalskiPairs p.1).1 else (michalskiPairs p.1).2 + 1

lemma michalskiSeedPt_def (p : Cardinal.continuum.{0}.ord.ToType × Bool) :
    michalskiSeedPt p = if p.2 then (michalskiPairs p.1).1 else (michalskiPairs p.1).2 + 1 :=
  rfl

@[simp, grind =]
theorem michalskiSeedPt_true (α : Cardinal.continuum.{0}.ord.ToType) :
    michalskiSeedPt (α, true) = (michalskiPairs α).1 :=
  rfl

@[simp, grind =]
theorem michalskiSeedPt_false (α : Cardinal.continuum.{0}.ord.ToType) :
    michalskiSeedPt (α, false) = (michalskiPairs α).2 + 1 :=
  rfl

private lemma michalskiPairs_coord_ne_add_rat_of_lt {α β : Cardinal.continuum.{0}.ord.ToType}
    (hβ : β < α) (b₁ b₂ : Bool) (q : ℚ) :
    (if b₁ then (michalskiPairs α).1 else (michalskiPairs α).2) ≠
      (if b₂ then (michalskiPairs β).1 else (michalskiPairs β).2) + (q : ℝ) := by
  intro heq
  have hmem : (if b₁ then (michalskiPairs α).1 else (michalskiPairs α).2) ∈
      michalskiPrevSat α (fun γ _ ↦ michalskiPairs γ) :=
    ⟨((⟨β, hβ⟩, q), b₂), heq.symm⟩
  cases b₁
  · exact michalskiPairs_snd_notMem_michalskiPrevSat α hmem
  · exact michalskiPairs_fst_notMem_michalskiPrevSat α hmem

/-- Michalski's seed set `range michalskiSeedPt` is a partial Vitali set. -/
theorem isPartialVitaliSet_range_michalskiSeedPt : IsPartialVitaliSet (range michalskiSeedPt) := by
  rintro _ ⟨⟨α, b₁⟩, rfl⟩ _ ⟨⟨β, b₂⟩, rfl⟩ ⟨q, hq⟩
  let r₁ : ℚ := if b₁ then 0 else 1
  let r₂ : ℚ := if b₂ then 0 else 1
  have hshift : (if b₁ then (michalskiPairs α).1 else (michalskiPairs α).2) =
      (if b₂ then (michalskiPairs β).1 else (michalskiPairs β).2) +
        ((q + r₂ - r₁ : ℚ) : ℝ) := by
    have h1 : michalskiSeedPt (α, b₁) =
        (if b₁ then (michalskiPairs α).1 else (michalskiPairs α).2) + (r₁ : ℝ) := by
      cases b₁ <;> simp [r₁]
    have h2 : michalskiSeedPt (β, b₂) =
        (if b₂ then (michalskiPairs β).1 else (michalskiPairs β).2) + (r₂ : ℝ) := by
      cases b₂ <;> simp [r₂]
    push_cast
    linarith
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exfalso
    have hsymm : (if b₂ then (michalskiPairs β).1 else (michalskiPairs β).2) =
        (if b₁ then (michalskiPairs α).1 else (michalskiPairs α).2) +
          ((-(q + r₂ - r₁) : ℚ) : ℝ) := by rw [Rat.cast_neg]; linarith [hshift]
    exact michalskiPairs_coord_ne_add_rat_of_lt hlt b₂ b₁ (-(q + r₂ - r₁)) hsymm
  · by_cases hb : b₁ = b₂
    · subst hb; rfl
    · exfalso
      cases b₁ <;> cases b₂
      · exact hb rfl
      · exact michalskiPairs_snd_ne_fst_add_rat α (q + r₂ - r₁) hshift
      · dsimp at hshift
        have hsymm : (michalskiPairs α).2 =
            (michalskiPairs α).1 + ((-(q + r₂ - r₁) : ℚ) : ℝ) := by
          rw [Rat.cast_neg]; linarith [hshift]
        exact michalskiPairs_snd_ne_fst_add_rat α (-(q + r₂ - r₁)) hsymm
      · exact hb rfl
  · exact False.elim (michalskiPairs_coord_ne_add_rat_of_lt hgt b₁ b₂ (q + r₂ - r₁) hshift)

/-- **Michalski's Bernstein–Vitali set** `Descriptive.michalskiVitaliSet : Set ℝ`, obtained by
extending `range michalskiSeedPt` via `Descriptive.partialVitaliExtend`. -/
noncomputable def michalskiVitaliSet : Set ℝ :=
  partialVitaliExtend (range michalskiSeedPt)

lemma michalskiVitaliSet_def : michalskiVitaliSet = partialVitaliExtend (range michalskiSeedPt) :=
  rfl

/-- `Descriptive.michalskiVitaliSet` is a Vitali set. -/
theorem isVitaliSet_michalskiVitaliSet : IsVitaliSet michalskiVitaliSet :=
  isVitaliSet_partialVitaliExtend _

/-- `Descriptive.michalskiVitaliSet` is a Bernstein set in `ℝ`. -/
theorem isBernsteinSet_michalskiVitaliSet : IsBernsteinSet michalskiVitaliSet := by
  rw [isBernsteinSet_iff]
  intro F hF hnc
  obtain ⟨α, hα⟩ := surjective_bernsteinEnumClosed ⟨F, hF, hnc⟩
  have hF_eq : (bernsteinEnumClosed α).carrier = F := congrArg UncountableClosedReal.carrier hα
  have hsub : range michalskiSeedPt ⊆ michalskiVitaliSet :=
    subset_partialVitaliExtend isPartialVitaliSet_range_michalskiSeedPt
  have hxV : (michalskiPairs α).1 ∈ michalskiVitaliSet := hsub ⟨(α, true), rfl⟩
  have hy1V : (michalskiPairs α).2 + 1 ∈ michalskiVitaliSet := hsub ⟨(α, false), rfl⟩
  refine ⟨⟨(michalskiPairs α).1, hF_eq ▸ michalskiPairs_fst_mem_carrier α, hxV⟩,
    ⟨(michalskiPairs α).2, hF_eq ▸ michalskiPairs_snd_mem_carrier α, fun hyV ↦ ?_⟩⟩
  have hnot : (michalskiPairs α).2 + ((1 : ℚ) : ℝ) ∉ michalskiVitaliSet :=
    isVitaliSet_michalskiVitaliSet.isPartialVitaliSet.add_rat_notMem hyV one_ne_zero
  exact hnot (by simpa using hy1V)

/-- **Michalski's Bernstein–Vitali theorem**: there exists `V : Set ℝ` that is simultaneously a
Vitali set and a Bernstein set (and hence has cardinality `𝔠` and is not Lebesgue
null-measurable). -/
theorem exists_isVitaliSet_and_isBernsteinSet :
    ∃ V : Set ℝ, IsVitaliSet V ∧ IsBernsteinSet V :=
  ⟨michalskiVitaliSet, isVitaliSet_michalskiVitaliSet, isBernsteinSet_michalskiVitaliSet⟩

/-- Positive `[Nontrivial]` witness for `Descriptive.IsPartialVitaliSet`. -/
theorem exists_nontrivial_isPartialVitaliSet :
    ∃ (P : Set ℝ) (_ : Nontrivial P), IsPartialVitaliSet P :=
  ⟨vitaliSetIco, isVitaliSet_vitaliSetIco.nontrivial_coe,
    isVitaliSet_vitaliSetIco.isPartialVitaliSet⟩

/-- Negative `[Nontrivial]` witness for `Descriptive.IsPartialVitaliSet`. -/
theorem exists_nontrivial_not_isPartialVitaliSet :
    ∃ (P : Set ℝ) (_ : Nontrivial P), ¬ IsPartialVitaliSet P :=
  ⟨{0, 1}, ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by simp⟩, not_isPartialVitaliSet_insert_zero_one⟩

/-- Positive `[Nontrivial]` witness for `Descriptive.IsVitaliSet`. -/
theorem exists_nontrivial_isVitaliSet :
    ∃ (V : Set ℝ) (_ : Nontrivial V), IsVitaliSet V :=
  ⟨michalskiVitaliSet, isVitaliSet_michalskiVitaliSet.nontrivial_coe,
    isVitaliSet_michalskiVitaliSet⟩

/-- Negative `[Nontrivial]` witness for `Descriptive.IsVitaliSet`. -/
theorem exists_nontrivial_not_isVitaliSet :
    ∃ (V : Set ℝ) (_ : Nontrivial V), ¬ IsVitaliSet V :=
  ⟨{0, 1}, ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by simp⟩,
    fun h ↦ not_isPartialVitaliSet_insert_zero_one h.isPartialVitaliSet⟩

end MichalskiBernsteinVitali

end Descriptive
