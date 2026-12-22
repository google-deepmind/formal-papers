module

public import PaperLib.SetTheory.Forcing.GenericUltrafilter
public import PaperLib.SetTheory.Forcing.ChainCondition
public import PaperLib.SetTheory.Cardinal.IdealSaturation
public import PaperLib.Order.Filter.Stationary
public import PaperLib.SetTheory.IteratedProperForcing.ForcingProps

/-!
# Boolean-Valued Ultrafilters, Relativized Filters, and Wimmers's Lemma

This module develops ground-model filters induced by forcing names for ultrafilters, internal
filters/ideals/ultrafilters inside transitive `ZFC` models `M : ZFClass.{u}`, and **Wimmers's
Lemma** showing that any ultrafilter in a $\kappa$-cc forcing extension contains a
$\kappa$-saturated ground-model filter:

1. **Boolean-valued generic filters (`Forcing.GenericUltrafilter.groundFilter` and
   `groundFilterBelow`)**:
   the ground-model filter `{A : Set Ω | t.val A = ⊤}` (and `{A | t.ForcesMem p₀ A}` below a
   condition `p₀`), its identification with `(t.hopelessIdeal p₀).complFilter`, non-principality,
   and **Wimmers's Lemma** (`isSaturated_groundFilter_of_hasChainCondition` and
   `isSaturated_groundFilterBelow_of_hasChainCondition`), plus positive (`BinaryTreeCond`) and
   negative (non-ccc powerset forcing) sharpness witnesses.
2. **Internal filters, ideals, saturation, Katětov reducibility, and suitability in `ZFClass`**:
   relativized predicates `ZFClass.IsModelIdealOn`, `ZFClass.IsModelProperIdealOn`,
   `ZFClass.IsModelFilterOn`, `ZFClass.IsModelProperFilterOn`, `ZFClass.IsModelFreeFilterOn`,
   `ZFClass.IsModelUltrafilterOn`, `ZFClass.IsModelModAntichainOn`,
   `ZFClass.IsModelIdealSaturated`, `ZFClass.IsModelFilterSaturated`, `ZFClass.IsModelKatetovLe`,
   and `ZFClass.IsModelSuitableFilter`.
3. **Model-theoretic Wimmers's Lemma
   (`ZFClass.IsZFCModel.isModelFilterSaturated_forcedGroundFilter`)**:
   if `(pSet, leSet, one) ∈ M` has the `κ`-chain condition inside a transitive `ZFC` model `M`
   and forces `uDot` to be an ultrafilter on `X̌`, then `M.forcedGroundFilter pSet leSet one X uDot`
   belongs to `M`, is an `M`-proper filter on `X` forced to lie inside `uDot`, and is internally
   `κ`-saturated in `M`.

## Main declarations

- `Forcing.GenericUltrafilter.groundFilter`, `Forcing.GenericUltrafilter.groundFilterBelow`:
  ground-model filters extracted from a Boolean-valued generic ultrafilter.
- `Forcing.GenericUltrafilter.lift_card_lt_of_isModAntichain_groundFilter`,
  `Forcing.GenericUltrafilter.isSaturated_groundFilter_of_hasChainCondition`,
  `Forcing.GenericUltrafilter.isSaturated_groundFilterBelow_of_hasChainCondition`:
  Boolean-valued Wimmers's Lemma.
- `Forcing.GenericUltrafilter.isSaturated_aleph_one_groundFilter_binarySplit`,
  `Forcing.GenericUltrafilter.nonemptyPowerset`,
  `Forcing.GenericUltrafilter.not_isSaturated_aleph_one_groundFilter_nonemptyPowerset_set_nat`:
  positive and negative sharpness witnesses.
- `ZFClass.IsModelIdealOn`, `ZFClass.IsModelProperIdealOn`, `ZFClass.negIdealM`,
  `ZFClass.IsModelFilterOn`, `ZFClass.IsModelProperFilterOn`, `ZFClass.IsModelFreeFilterOn`,
  `ZFClass.IsModelUltrafilterOn`, `ZFClass.IsModelModAntichainOn`,
  `ZFClass.IsModelIdealSaturated`, `ZFClass.IsModelFilterSaturated`, `ZFClass.IsModelKatetovLe`,
  `ZFClass.IsModelSuitableFilter`.
- `ZFClass.forcedGroundFilter`, `ZFClass.IsZFModel.forcedGroundFilter_mem`,
  `ZFClass.IsZFCModel.isModelFilterSaturated_forcedGroundFilter`:
  internal ground-model filter extraction and Wimmers's Lemma in `M.IsZFCModel`.
-/

public section

open scoped Cardinal Ordinal
open Cardinal Filter Order Set

universe u w

namespace Forcing

namespace GenericUltrafilter

/-! ### 1. Boolean-Valued Ground Filters and Wimmers's Lemma -/

section GroundFilter

variable {P : Type w} [Preorder P] {Ω : Type u}

/-- The ground-model filter `{A : Set Ω | t.val A = ⊤}` of sets forced to belong to `t` with
Boolean truth value `⊤`. -/
def groundFilter (t : GenericUltrafilter P Ω) : Filter Ω where
  sets := {A : Set Ω | t.val A = ⊤}
  univ_sets := t.val_univ
  sets_of_superset {A B} hA hAB := top_unique <| hA ▸ t.val_mono hAB
  inter_sets {A B} hA hB := by
    change t.val (A ∩ B) = ⊤
    rw [t.val_inter, hA, hB, top_inf_eq]

theorem groundFilter_def (t : GenericUltrafilter P Ω) :
    t.groundFilter.sets = {A : Set Ω | t.val A = ⊤} := by
  rfl

@[simp]
theorem mem_groundFilter_iff {t : GenericUltrafilter P Ω} {A : Set Ω} :
    A ∈ t.groundFilter ↔ t.val A = ⊤ := by
  rfl

theorem mem_groundFilter_iff_forall_forcesMem {t : GenericUltrafilter P Ω} {A : Set Ω} :
    A ∈ t.groundFilter ↔ ∀ p : P, t.ForcesMem p A :=
  t.val_eq_top_iff_forall_forcesMem

/-- Whenever `P` is nonempty, `t.groundFilter` is a proper filter (`NeBot`). -/
theorem neBot_groundFilter [Nonempty P] (t : GenericUltrafilter P Ω) : t.groundFilter.NeBot := by
  refine ⟨fun hbot ↦ ?_⟩
  have hemp : (∅ : Set Ω) ∈ t.groundFilter := hbot ▸ Filter.mem_bot
  rw [mem_groundFilter_iff, t.val_empty] at hemp
  obtain ⟨p⟩ := ‹Nonempty P›
  exact toRegularOpen_ne_bot p (le_bot_iff.mp (hemp.symm ▸ le_top))

/-- If every singleton `{x}` has Boolean truth value `⊥`, then `t.groundFilter` is free. -/
theorem isFree_groundFilter_of_forall_val_singleton_eq_bot [Nonempty P]
    (t : GenericUltrafilter P Ω) (h : ∀ x : Ω, t.val {x} = ⊥) : t.groundFilter.IsFree := by
  refine Filter.isFree_iff.mpr ⟨t.neBot_groundFilter, fun A hA ↦ ?_⟩
  have hfin : Aᶜ.Finite := hA
  rw [← compl_compl A]
  refine Set.Finite.induction_on (motive := fun s _ ↦ sᶜ ∈ t.groundFilter) Aᶜ hfin
    (by simp) fun {x s} _ _ hs ↦ ?_
  have hx : ({x}ᶜ : Set Ω) ∈ t.groundFilter := by
    rw [mem_groundFilter_iff, t.val_compl, h x, compl_bot]
  have hEq : (insert x s)ᶜ = {x}ᶜ ∩ sᶜ := by
    ext y
    simp [not_or]
  exact hEq ▸ Filter.inter_mem hx hs

/-- The ground-model filter `{A : Set Ω | t.ForcesMem p₀ A}` of sets forced to belong to `t`
below condition `p₀ : P`. -/
def groundFilterBelow (t : GenericUltrafilter P Ω) (p₀ : P) : Filter Ω where
  sets := {A : Set Ω | t.ForcesMem p₀ A}
  univ_sets := t.forcesMem_univ p₀
  sets_of_superset {_ _} hA hAB := hA.mono hAB
  inter_sets {_ _} hA hB := hA.inter hB

theorem groundFilterBelow_def (t : GenericUltrafilter P Ω) (p₀ : P) :
    (t.groundFilterBelow p₀).sets = {A : Set Ω | t.ForcesMem p₀ A} := by
  rfl

@[simp]
theorem mem_groundFilterBelow_iff {t : GenericUltrafilter P Ω} {p₀ : P} {A : Set Ω} :
    A ∈ t.groundFilterBelow p₀ ↔ t.ForcesMem p₀ A := by
  rfl

theorem groundFilterBelow_eq_complFilter_hopelessIdeal (t : GenericUltrafilter P Ω) (p₀ : P) :
    t.groundFilterBelow p₀ = (t.hopelessIdeal p₀).complFilter := by
  ext A
  simp [Order.Ideal.mem_complFilter_iff, t.mem_hopelessIdeal_iff,
    t.forcesNotMem_iff_forcesMem_compl]

theorem groundFilterBelow_le_groundFilter (t : GenericUltrafilter P Ω) (p₀ : P) :
    t.groundFilterBelow p₀ ≤ t.groundFilter := by
  intro A hA
  exact (t.mem_groundFilter_iff_forall_forcesMem.mp hA) p₀

theorem neBot_groundFilterBelow (t : GenericUltrafilter P Ω) (p₀ : P) :
    (t.groundFilterBelow p₀).NeBot := by
  refine ⟨fun hbot ↦ ?_⟩
  have hemp : (∅ : Set Ω) ∈ t.groundFilterBelow p₀ := hbot ▸ Filter.mem_bot
  exact t.not_forcesMem_empty p₀ (mem_groundFilterBelow_iff.mp hemp)

private theorem modAntichain_groundFilterBelow_card_lt {κ : Cardinal.{w}}
    [HasChainCondition P κ] (t : GenericUltrafilter P Ω) (p₀ : P) {𝒜 : Set (Set Ω)}
    (h𝒜 : (t.groundFilterBelow p₀).negligibleIdeal.IsModAntichain 𝒜) :
    Cardinal.lift.{w} #𝒜 < Cardinal.lift.{u} κ := by
  classical
  have hpos : ∀ A : 𝒜, ∃ q : P, q ≤ p₀ ∧ t.ForcesMem q A.val := fun A ↦ by
    have hnot : A.val ∉ (t.groundFilterBelow p₀).negligibleIdeal := h𝒜.1 A.val A.property
    rw [Filter.mem_negligibleIdeal_iff, mem_groundFilterBelow_iff,
      ← t.forcesNotMem_iff_forcesMem_compl, ← t.mem_hopelessIdeal_iff,
      t.notMem_hopelessIdeal_iff_exists_le_forcesMem] at hnot
    exact hnot
  let q : 𝒜 → P := fun A ↦ Classical.choose (hpos A)
  have hq_le : ∀ A : 𝒜, q A ≤ p₀ := fun A ↦ (Classical.choose_spec (hpos A)).1
  have hq_for : ∀ A : 𝒜, t.ForcesMem (q A) A.val := fun A ↦ (Classical.choose_spec (hpos A)).2
  have hincomp : ∀ ⦃A B : 𝒜⦄, A ≠ B → ¬ Compat (q A) (q B) := by
    intro A B hne ⟨r, hrA, hrB⟩
    have hAB_neg : A.val ∩ B.val ∈ (t.groundFilterBelow p₀).negligibleIdeal :=
      h𝒜.2 A.property B.property (Subtype.coe_ne_coe.mpr hne)
    rw [Filter.mem_negligibleIdeal_iff, mem_groundFilterBelow_iff,
      ← t.forcesNotMem_iff_forcesMem_compl] at hAB_neg
    have hr_not : t.ForcesNotMem r (A.val ∩ B.val) := hAB_neg.mono_cond (hrA.trans (hq_le A))
    have hr_mem : t.ForcesMem r (A.val ∩ B.val) :=
      ((hq_for A).mono_cond hrA).inter ((hq_for B).mono_cond hrB)
    exact hr_mem.not_forcesNotMem hr_not
  have hq_inj : Function.Injective q := fun A B hab ↦ by
    by_contra hne
    exact hincomp hne (hab ▸ Compat.refl (q A))
  have hanti : IsAntichain Compat (Set.range q) := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hne
    exact hincomp (fun h ↦ hne (congrArg q h))
  have hlt : #(Set.range q) < κ := HasChainCondition.card_lt hanti
  have hmk : Cardinal.lift.{w} #𝒜 = Cardinal.lift.{u} #(Set.range q) :=
    Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofInjective q hq_inj⟩
  rw [hmk]
  exact Cardinal.lift_lt.mpr hlt

/-- **Wimmers's Lemma** (cross-universe form below `p₀`): if `P` satisfies the `κ`-chain condition,
then every mod-`(t.groundFilterBelow p₀)^*` antichain `𝒜` satisfies
`Cardinal.lift.{w} #𝒜 < Cardinal.lift.{u} κ`. -/
theorem lift_card_lt_of_isModAntichain_groundFilterBelow {κ : Cardinal.{w}}
    [HasChainCondition P κ] (t : GenericUltrafilter P Ω) (p₀ : P) {𝒜 : Set (Set Ω)}
    (h𝒜 : (t.groundFilterBelow p₀).negligibleIdeal.IsModAntichain 𝒜) :
    Cardinal.lift.{w} #𝒜 < Cardinal.lift.{u} κ :=
  modAntichain_groundFilterBelow_card_lt t p₀ h𝒜

/-- **Wimmers's Lemma** (cross-universe form): if `P` satisfies the `κ`-chain condition,
then every mod-`t.groundFilter^*` antichain `𝒜` satisfies
`Cardinal.lift.{w} #𝒜 < Cardinal.lift.{u} κ`. -/
theorem lift_card_lt_of_isModAntichain_groundFilter {κ : Cardinal.{w}}
    [HasChainCondition P κ] (t : GenericUltrafilter P Ω) {𝒜 : Set (Set Ω)}
    (h𝒜 : t.groundFilter.negligibleIdeal.IsModAntichain 𝒜) :
    Cardinal.lift.{w} #𝒜 < Cardinal.lift.{u} κ := by
  classical
  have hpos : ∀ A : 𝒜, ∃ q : P, toRegularOpen q ≤ t.val A.val := fun A ↦ by
    apply exists_toRegularOpen_le
    intro hbot
    apply h𝒜.1 A.val A.property
    rw [Filter.mem_negligibleIdeal_iff, mem_groundFilter_iff, t.val_compl, hbot, compl_bot]
  let q : 𝒜 → P := fun A ↦ Classical.choose (hpos A)
  have hq_val : ∀ A : 𝒜, toRegularOpen (q A) ≤ t.val A.val :=
    fun A ↦ Classical.choose_spec (hpos A)
  have hincomp : ∀ ⦃A B : 𝒜⦄, A ≠ B → ¬ Compat (q A) (q B) := by
    intro A B hne ⟨r, hrA, hrB⟩
    have hAB_neg : A.val ∩ B.val ∈ t.groundFilter.negligibleIdeal :=
      h𝒜.2 A.property B.property (Subtype.coe_ne_coe.mpr hne)
    rw [Filter.mem_negligibleIdeal_iff, mem_groundFilter_iff, t.val_compl, compl_eq_top] at hAB_neg
    have hle : toRegularOpen r ≤ t.val (A.val ∩ B.val) := by
      rw [t.val_inter, le_inf_iff]
      exact ⟨(toRegularOpen.mono hrA).trans (hq_val A),
        (toRegularOpen.mono hrB).trans (hq_val B)⟩
    rw [hAB_neg, le_bot_iff] at hle
    exact toRegularOpen_ne_bot r hle
  have hq_inj : Function.Injective q := fun A B hab ↦ by
    by_contra hne
    exact hincomp hne (hab ▸ Compat.refl (q A))
  have hanti : IsAntichain Compat (Set.range q) := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hne
    exact hincomp (fun h ↦ hne (congrArg q h))
  have hlt : #(Set.range q) < κ := HasChainCondition.card_lt hanti
  have hmk : Cardinal.lift.{w} #𝒜 = Cardinal.lift.{u} #(Set.range q) :=
    Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofInjective q hq_inj⟩
  rw [hmk]
  exact Cardinal.lift_lt.mpr hlt

/-- Specialization of Wimmers's Lemma to `ccc` posets (`HasCCC P`) and arbitrary `Ω : Type u`. -/
theorem isSaturated_aleph_one_groundFilter [HasCCC P] (t : GenericUltrafilter P Ω) :
    t.groundFilter.negligibleIdeal.IsSaturated (Cardinal.aleph 1) := by
  intro 𝒜 h𝒜
  have hlt := t.lift_card_lt_of_isModAntichain_groundFilter (κ := Cardinal.aleph 1) h𝒜
  simpa using hlt

/-- Specialization of Wimmers's Lemma to `Ω = ℕ` (`2^ω`-saturated ground-model filter). -/
theorem isSaturated_nat_groundFilter_of_hasChainCondition (κ : Cardinal.{0})
    [HasChainCondition P (Cardinal.lift.{w} κ)] (t : GenericUltrafilter P ℕ) :
    t.groundFilter.negligibleIdeal.IsSaturated κ := by
  intro 𝒜 h𝒜
  have hlt := t.lift_card_lt_of_isModAntichain_groundFilter
    (κ := Cardinal.lift.{w} κ) h𝒜
  simpa using hlt

end GroundFilter

section SameUniverse

variable {P Ω : Type u} [Preorder P]

/-- **Wimmers's Lemma** (same-universe form below `p₀`): if `P` satisfies the `κ`-chain condition
and `P, Ω : Type u`, then `t.groundFilterBelow p₀` is `κ`-saturated. -/
theorem isSaturated_groundFilterBelow_of_hasChainCondition
    {κ : Cardinal.{u}} [HasChainCondition P κ] (t : GenericUltrafilter P Ω) (p₀ : P) :
    (t.groundFilterBelow p₀).negligibleIdeal.IsSaturated κ := by
  intro 𝒜 h𝒜
  simpa using t.lift_card_lt_of_isModAntichain_groundFilterBelow p₀ h𝒜

/-- **Wimmers's Lemma** (same-universe form): if `P` satisfies the `κ`-chain condition with
`P, Ω : Type u`, then `t.groundFilter` is `κ`-saturated. -/
theorem isSaturated_groundFilter_of_hasChainCondition
    {κ : Cardinal.{u}} [HasChainCondition P κ] (t : GenericUltrafilter P Ω) :
    t.groundFilter.negligibleIdeal.IsSaturated κ := by
  intro 𝒜 h𝒜
  simpa using t.lift_card_lt_of_isModAntichain_groundFilter h𝒜

end SameUniverse

section Witnesses

/-- Positive witness for Wimmers's Lemma: the Cohen generic filter name `binarySplit` yields an
`ℵ₁`-saturated ground-model filter. -/
theorem isSaturated_aleph_one_groundFilter_binarySplit :
    (binarySplit.groundFilter).negligibleIdeal.IsSaturated (Cardinal.aleph 1) :=
  binarySplit.isSaturated_aleph_one_groundFilter

private def nonemptyPowersetVal {α : Type u} (A : Set α) :
    RegularOpenAlgebra {s : Set α // s.Nonempty} :=
  Heyting.Regular.toRegular
    { carrier := {p : {s : Set α // s.Nonempty} | p.val ⊆ A}
      lower' := fun {_ _} hpq hp ↦ Subset.trans hpq hp }

private theorem mem_nonemptyPowersetVal_iff {α : Type u} {A : Set α}
    {p : {s : Set α // s.Nonempty}} :
    p ∈ ((nonemptyPowersetVal A : RegularOpenAlgebra {s : Set α // s.Nonempty}) :
      LowerSet {s : Set α // s.Nonempty}) ↔ p.val ⊆ A := by
  rw [nonemptyPowersetVal, Heyting.Regular.coe_toRegular]
  rw [LowerSet.mem_compl_compl_iff_forall]
  refine ⟨fun h x hx ↦ ?_, fun hp q hqp ↦ ⟨q, le_rfl, Subset.trans hqp hp⟩⟩
  have hne : ({x} : Set α).Nonempty := ⟨x, rfl⟩
  obtain ⟨r, hrle, hrsub⟩ := h ⟨{x}, hne⟩ (fun _ hy ↦ (mem_singleton_iff.mp hy) ▸ hx)
  obtain ⟨y, hy⟩ := r.property
  have hyx : y = x := mem_singleton_iff.mp (hrle hy)
  exact hyx ▸ hrsub hy

/-- Concrete Boolean-valued generic ultrafilter on `{s : Set α // s.Nonempty}` mapping `A ⊆ α`
to the regular open set `{p | p.1 ⊆ A}`. -/
noncomputable def nonemptyPowerset (α : Type u) :
    GenericUltrafilter {s : Set α // s.Nonempty} α :=
  ofVal (nonemptyPowersetVal (α := α))
    (by
      refine Heyting.Regular.coe_injective (SetLike.ext fun p ↦ ?_)
      simp [mem_nonemptyPowersetVal_iff, p.property.ne_empty])
    (by
      refine Heyting.Regular.coe_injective (SetLike.ext fun p ↦ ?_)
      simp [mem_nonemptyPowersetVal_iff])
    (fun A B ↦ by
      refine Heyting.Regular.coe_injective (SetLike.ext fun p ↦ ?_)
      simp [mem_nonemptyPowersetVal_iff])
    (fun A ↦ by
      refine Heyting.Regular.coe_injective (SetLike.ext fun p ↦ ?_)
      simp only [Heyting.Regular.coe_compl, LowerSet.mem_compl, mem_nonemptyPowersetVal_iff]
      refine ⟨fun h q hqp hsub ↦ ?_, fun h x hx hmem ↦ ?_⟩
      · obtain ⟨y, hy⟩ := q.property
        exact h (hqp hy) (hsub hy)
      · exact h ⟨{x}, ⟨x, rfl⟩⟩ (fun _ hy ↦ (mem_singleton_iff.mp hy) ▸ hx)
          (fun _ hy ↦ (mem_singleton_iff.mp hy) ▸ hmem))

@[simp]
theorem mem_val_nonemptyPowerset_iff {α : Type u} {A : Set α}
    {p : {s : Set α // s.Nonempty}} :
    p ∈ (((nonemptyPowerset α).val A :
      RegularOpenAlgebra {s : Set α // s.Nonempty}) :
      LowerSet {s : Set α // s.Nonempty}) ↔ p.val ⊆ A := by
  rw [nonemptyPowerset, val_ofVal, mem_nonemptyPowersetVal_iff]

@[simp]
theorem forcesMem_nonemptyPowerset_iff {α : Type u} {A : Set α}
    {p : {s : Set α // s.Nonempty}} :
    (nonemptyPowerset α).ForcesMem p A ↔ p.val ⊆ A := by
  rw [forcesMem_iff, toRegularOpen_le_iff_mem, mem_val_nonemptyPowerset_iff]

@[simp]
theorem groundFilter_nonemptyPowerset (α : Type u) :
    (nonemptyPowerset α).groundFilter = ⊤ := by
  ext A
  simp only [mem_groundFilter_iff, Filter.mem_top]
  constructor
  · intro hA
    ext x
    simp only [mem_univ, iff_true]
    have hx : (⟨{x}, ⟨x, rfl⟩⟩ : {s : Set α // s.Nonempty}) ∈
        ((⊤ : RegularOpenAlgebra {s : Set α // s.Nonempty}) :
          LowerSet {s : Set α // s.Nonempty}) := trivial
    rw [← hA] at hx
    change _ ∈ ((nonemptyPowersetVal A : RegularOpenAlgebra {s : Set α // s.Nonempty}) :
      LowerSet {s : Set α // s.Nonempty}) at hx
    rw [mem_nonemptyPowersetVal_iff] at hx
    exact hx rfl
  · rintro rfl
    exact (nonemptyPowerset α).val_univ

/-- Negative sharpness witness: on `{s : Set (Set ℕ) // s.Nonempty}` (which fails `ccc`),
`(nonemptyPowerset (Set ℕ)).groundFilter` fails `ℵ₁`-saturation. -/
theorem not_isSaturated_aleph_one_groundFilter_nonemptyPowerset_set_nat :
    ¬ (nonemptyPowerset (Set ℕ)).groundFilter.negligibleIdeal.IsSaturated
      (Cardinal.aleph 1) := by
  rw [groundFilter_nonemptyPowerset]
  intro hsat
  let 𝒜 : Set (Set (Set ℕ)) := Set.range fun s : Set ℕ ↦ ({s} : Set (Set ℕ))
  have hanti : (⊤ : Filter (Set ℕ)).negligibleIdeal.IsModAntichain 𝒜 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨s, rfl⟩ hmem
      rw [Filter.mem_negligibleIdeal_iff, Filter.mem_top, compl_univ_iff] at hmem
      exact (Set.singleton_nonempty s).ne_empty hmem
    · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
      have hst : s ≠ t := fun h ↦ hne (congrArg _ h)
      rw [Filter.mem_negligibleIdeal_iff, Filter.mem_top, compl_univ_iff]
      ext x
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, rfl⟩
      exact hst rfl
  have hlt := hsat 𝒜 hanti
  have hcard : #(Set ℕ) = #𝒜 :=
    (Cardinal.mk_range_eq _ (fun _ _ h ↦ singleton_eq_singleton_iff.mp h)).symm
  rw [← hcard, Cardinal.mk_set] at hlt
  exact not_lt_of_ge Cardinal.aleph_one_le_continuum (by simpa using hlt)

end Witnesses

end GenericUltrafilter

end Forcing

namespace ZFClass

/-! ### 2. Relativized Ideals, Filters, Saturation, Katětov Order, and Suitability -/

section InternalFilters

variable {u}

/-- Internal ideal `I ⊆ powerset X` inside a transitive class `M`. -/
@[expose] def IsModelIdealOn (M : ZFClass.{u}) (I X : ZFSet.{u}) : Prop :=
  I ∈ M ∧ X ∈ M ∧ I ⊆ M.powersetM X ∧ (∅ : ZFSet.{u}) ∈ I ∧
  (∀ a ∈ I, ∀ b ∈ M.powersetM X, b ⊆ a → b ∈ I) ∧
  ∀ a ∈ I, ∀ b ∈ I, a ∪ b ∈ I

theorem isModelIdealOn_def (M : ZFClass.{u}) (I X : ZFSet.{u}) :
    M.IsModelIdealOn I X = (I ∈ M ∧ X ∈ M ∧ I ⊆ M.powersetM X ∧ (∅ : ZFSet.{u}) ∈ I ∧
      (∀ a ∈ I, ∀ b ∈ M.powersetM X, b ⊆ a → b ∈ I) ∧ ∀ a ∈ I, ∀ b ∈ I, a ∪ b ∈ I) :=
  rfl

@[simp]
theorem isModelIdealOn_iff {M : ZFClass.{u}} {I X : ZFSet.{u}} :
    M.IsModelIdealOn I X ↔ I ∈ M ∧ X ∈ M ∧ I ⊆ M.powersetM X ∧ (∅ : ZFSet.{u}) ∈ I ∧
      (∀ a ∈ I, ∀ b ∈ M.powersetM X, b ⊆ a → b ∈ I) ∧ ∀ a ∈ I, ∀ b ∈ I, a ∪ b ∈ I :=
  Iff.rfl

/-- Internal proper ideal on `X` inside `M`. -/
@[expose] def IsModelProperIdealOn (M : ZFClass.{u}) (I X : ZFSet.{u}) : Prop :=
  M.IsModelIdealOn I X ∧ X ∉ I

theorem isModelProperIdealOn_def (M : ZFClass.{u}) (I X : ZFSet.{u}) :
    M.IsModelProperIdealOn I X = (M.IsModelIdealOn I X ∧ X ∉ I) :=
  rfl

@[simp]
theorem isModelProperIdealOn_iff {M : ZFClass.{u}} {I X : ZFSet.{u}} :
    M.IsModelProperIdealOn I X ↔ M.IsModelIdealOn I X ∧ X ∉ I :=
  Iff.rfl

/-- Internal filter `F ⊆ powerset^M(X)` on `X` inside a transitive class `M`. -/
@[expose] def IsModelFilterOn (M : ZFClass.{u}) (F X : ZFSet.{u}) : Prop :=
  F ∈ M ∧ X ∈ M ∧ F ⊆ M.powersetM X ∧ X ∈ F ∧
  (∀ a ∈ F, ∀ b ∈ M.powersetM X, a ⊆ b → b ∈ F) ∧
  ∀ a ∈ F, ∀ b ∈ F, a ∩ b ∈ F

theorem isModelFilterOn_def (M : ZFClass.{u}) (F X : ZFSet.{u}) :
    M.IsModelFilterOn F X = (F ∈ M ∧ X ∈ M ∧ F ⊆ M.powersetM X ∧ X ∈ F ∧
      (∀ a ∈ F, ∀ b ∈ M.powersetM X, a ⊆ b → b ∈ F) ∧ ∀ a ∈ F, ∀ b ∈ F, a ∩ b ∈ F) :=
  rfl

@[simp]
theorem isModelFilterOn_iff {M : ZFClass.{u}} {F X : ZFSet.{u}} :
    M.IsModelFilterOn F X ↔ F ∈ M ∧ X ∈ M ∧ F ⊆ M.powersetM X ∧ X ∈ F ∧
      (∀ a ∈ F, ∀ b ∈ M.powersetM X, a ⊆ b → b ∈ F) ∧ ∀ a ∈ F, ∀ b ∈ F, a ∩ b ∈ F :=
  Iff.rfl

/-- Internal proper filter (`∅ ∉ F`) on `X` inside `M`. -/
@[expose] def IsModelProperFilterOn (M : ZFClass.{u}) (F X : ZFSet.{u}) : Prop :=
  M.IsModelFilterOn F X ∧ (∅ : ZFSet.{u}) ∉ F

theorem isModelProperFilterOn_def (M : ZFClass.{u}) (F X : ZFSet.{u}) :
    M.IsModelProperFilterOn F X = (M.IsModelFilterOn F X ∧ (∅ : ZFSet.{u}) ∉ F) :=
  rfl

@[simp]
theorem isModelProperFilterOn_iff {M : ZFClass.{u}} {F X : ZFSet.{u}} :
    M.IsModelProperFilterOn F X ↔ M.IsModelFilterOn F X ∧ (∅ : ZFSet.{u}) ∉ F :=
  Iff.rfl

/-- Internal free (non-principal) proper filter on `X` inside `M`. -/
@[expose] def IsModelFreeFilterOn (M : ZFClass.{u}) (F X : ZFSet.{u}) : Prop :=
  M.IsModelProperFilterOn F X ∧ ∀ x ∈ X, X \ {x} ∈ F

theorem isModelFreeFilterOn_def (M : ZFClass.{u}) (F X : ZFSet.{u}) :
    M.IsModelFreeFilterOn F X = (M.IsModelProperFilterOn F X ∧ ∀ x ∈ X, X \ {x} ∈ F) :=
  rfl

@[simp]
theorem isModelFreeFilterOn_iff {M : ZFClass.{u}} {F X : ZFSet.{u}} :
    M.IsModelFreeFilterOn F X ↔ M.IsModelProperFilterOn F X ∧ ∀ x ∈ X, X \ {x} ∈ F :=
  Iff.rfl

/-- Internal ultrafilter on `X` inside `M`. -/
@[expose] def IsModelUltrafilterOn (M : ZFClass.{u}) (U X : ZFSet.{u}) : Prop :=
  M.IsModelProperFilterOn U X ∧ ∀ a ∈ M.powersetM X, a ∈ U ∨ X \ a ∈ U

theorem isModelUltrafilterOn_def (M : ZFClass.{u}) (U X : ZFSet.{u}) :
    M.IsModelUltrafilterOn U X =
      (M.IsModelProperFilterOn U X ∧ ∀ a ∈ M.powersetM X, a ∈ U ∨ X \ a ∈ U) :=
  rfl

@[simp]
theorem isModelUltrafilterOn_iff {M : ZFClass.{u}} {U X : ZFSet.{u}} :
    M.IsModelUltrafilterOn U X ↔
      M.IsModelProperFilterOn U X ∧ ∀ a ∈ M.powersetM X, a ∈ U ∨ X \ a ∈ U :=
  Iff.rfl

/-- The dual ideal `F^* = {a ∈ powerset^M(X) | X \ a ∈ F}` of a filter `F` on `X` in `M`. -/
noncomputable def negIdealM (M : ZFClass.{u}) (X F : ZFSet.{u}) : ZFSet.{u} :=
  (M.powersetM X).sep fun a ↦ X \ a ∈ F

theorem negIdealM_def (M : ZFClass.{u}) (X F : ZFSet.{u}) :
    M.negIdealM X F = (M.powersetM X).sep fun a ↦ X \ a ∈ F := by
  rfl

theorem mem_negIdealM_iff {M : ZFClass.{u}} {X F a : ZFSet.{u}} :
    a ∈ M.negIdealM X F ↔ a ∈ M.powersetM X ∧ X \ a ∈ F := by
  simp [negIdealM]

theorem IsZFModel.negIdealM_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {X F : ZFSet.{u}}
    (hXM : X ∈ M) (hFM : F ∈ M) : M.negIdealM X F ∈ M := by
  have hdef : M.ModelDef 1 (fun xs ↦ X \ (xs 0).val ∈ F) := by
    refine ModelDef.congr (fun xs ↦ ?_) <|
      ModelDef.ex ((((uDef_isSdiff.toModelDef hM.isTransitiveClass).fix ⟨X, hXM⟩).relabel
        ![1, 0]).and (ModelDef.of_mem_const 0 ⟨F, hFM⟩))
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun h ↦ ⟨⟨X \ (xs 0).val, hM.isRudimentaryClosed.sdiff_mem hXM
        (xs 0).property⟩, rfl, h⟩,
      fun ⟨d, hd, hmem⟩ ↦ hd ▸ hmem⟩
  exact hdef.sep_mem hM.isTransitiveClass hM.satisfiesComprehension (hM.powersetM_mem hXM)

/-- Internal antichain modulo an ideal `I` on `X`. -/
@[expose] def IsModelModAntichainOn (I X 𝒜 : ZFSet.{u}) : Prop :=
  𝒜 ⊆ X.powerset ∧ (∀ a ∈ 𝒜, a ∉ I) ∧ ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ≠ b → a ∩ b ∈ I

theorem isModelModAntichainOn_def (I X 𝒜 : ZFSet.{u}) :
    IsModelModAntichainOn I X 𝒜 =
      (𝒜 ⊆ X.powerset ∧ (∀ a ∈ 𝒜, a ∉ I) ∧ ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ≠ b → a ∩ b ∈ I) :=
  rfl

@[simp]
theorem isModelModAntichainOn_iff {I X 𝒜 : ZFSet.{u}} :
    IsModelModAntichainOn I X 𝒜 ↔
      𝒜 ⊆ X.powerset ∧ (∀ a ∈ 𝒜, a ∉ I) ∧ ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ≠ b → a ∩ b ∈ I :=
  Iff.rfl

/-- Internal `κ`-saturation of an ideal `I` on `X` inside `M`: every mod-`I` antichain `𝒜 ∈ M`
injects in `M` into some ordinal `α < κ`. -/
@[expose] def IsModelIdealSaturated (M : ZFClass.{u}) (I X : ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  I ∈ M ∧ X ∈ M ∧ M.IsInnerModelCardinal κ ∧
  ∀ 𝒜 ∈ M, IsModelModAntichainOn I X 𝒜 → ∃ α < κ, ∃ f ∈ M, ZFSet.IsZFInjection 𝒜 α.toZFSet f

theorem isModelIdealSaturated_def (M : ZFClass.{u}) (I X : ZFSet.{u}) (κ : Ordinal.{u}) :
    M.IsModelIdealSaturated I X κ =
      (I ∈ M ∧ X ∈ M ∧ M.IsInnerModelCardinal κ ∧
        ∀ 𝒜 ∈ M, IsModelModAntichainOn I X 𝒜 →
          ∃ α < κ, ∃ f ∈ M, ZFSet.IsZFInjection 𝒜 α.toZFSet f) :=
  rfl

@[simp]
theorem isModelIdealSaturated_iff {M : ZFClass.{u}} {I X : ZFSet.{u}} {κ : Ordinal.{u}} :
    M.IsModelIdealSaturated I X κ ↔
      I ∈ M ∧ X ∈ M ∧ M.IsInnerModelCardinal κ ∧
      ∀ 𝒜 ∈ M, IsModelModAntichainOn I X 𝒜 → ∃ α < κ, ∃ f ∈ M, ZFSet.IsZFInjection 𝒜 α.toZFSet f :=
  Iff.rfl

/-- Internal `κ`-saturation of a filter `F` on `X` inside `M`: its dual ideal `M.negIdealM X F`
is `κ`-saturated in `M`. -/
@[expose] def IsModelFilterSaturated (M : ZFClass.{u}) (F X : ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  M.IsModelIdealSaturated (M.negIdealM X F) X κ

theorem isModelFilterSaturated_def (M : ZFClass.{u}) (F X : ZFSet.{u}) (κ : Ordinal.{u}) :
    M.IsModelFilterSaturated F X κ = M.IsModelIdealSaturated (M.negIdealM X F) X κ :=
  rfl

@[simp]
theorem isModelFilterSaturated_iff {M : ZFClass.{u}} {F X : ZFSet.{u}} {κ : Ordinal.{u}} :
    M.IsModelFilterSaturated F X κ ↔ M.IsModelIdealSaturated (M.negIdealM X F) X κ :=
  Iff.rfl

/-- Internal Katětov reducibility `I ≤_K J` between ideals on `X` and `Y` inside `M`. -/
@[expose] def IsModelKatetovLe (M : ZFClass.{u}) (I X J Y : ZFSet.{u}) : Prop :=
  I ∈ M ∧ X ∈ M ∧ J ∈ M ∧ Y ∈ M ∧
  ∃ f ∈ M, ZFSet.IsFunc Y X f ∧ ∀ A ∈ I, Y.sep (fun y ↦ ZFSet.zfApp f y ∈ A) ∈ J

theorem isModelKatetovLe_def (M : ZFClass.{u}) (I X J Y : ZFSet.{u}) :
    M.IsModelKatetovLe I X J Y =
      (I ∈ M ∧ X ∈ M ∧ J ∈ M ∧ Y ∈ M ∧
        ∃ f ∈ M, ZFSet.IsFunc Y X f ∧ ∀ A ∈ I, Y.sep (fun y ↦ ZFSet.zfApp f y ∈ A) ∈ J) :=
  rfl

@[simp]
theorem isModelKatetovLe_iff {M : ZFClass.{u}} {I X J Y : ZFSet.{u}} :
    M.IsModelKatetovLe I X J Y ↔
      I ∈ M ∧ X ∈ M ∧ J ∈ M ∧ Y ∈ M ∧
      ∃ f ∈ M, ZFSet.IsFunc Y X f ∧ ∀ A ∈ I, Y.sep (fun y ↦ ZFSet.zfApp f y ∈ A) ∈ J :=
  Iff.rfl

/-- Internal suitability of a filter `F` on `X` inside a transitive class `M`: every internal
binary tree of `F`-large sets with empty global intersection admits a branch `f ∈ M` whose
branch-zero union belongs to `F`. -/
@[expose] def IsModelSuitableFilter (M : ZFClass.{u}) (F X : ZFSet.{u}) : Prop :=
  M.IsModelProperFilterOn F X ∧
    ∀ W₀ W₁ : ZFSet.{u}, W₀ ∈ M → W₁ ∈ M →
      let words := (Ordinal.omega0.toZFSet.prod ({∅, {∅}} : ZFSet.{u})).powerset.sep fun σ ↦
        ∃ n : ℕ, 0 < n ∧ ZFSet.IsFunc (n : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u}) σ
      (ZFSet.IsFunc words F W₀ ∧ ZFSet.IsFunc words F W₁) →
      (∀ σ ∈ words, ZFSet.zfApp W₁ σ ⊆ ZFSet.zfApp W₀ σ) →
      (∀ (k l : ℕ), 0 < k → 0 < l → ∀ (σ τ : ZFSet.{u}),
        ZFSet.IsFunc (k : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u}) σ →
        ZFSet.IsFunc (l : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u}) τ →
        (k < l ∨ (k = l ∧ ∃ i < k, ZFSet.zfApp σ (i : Ordinal.{u}).toZFSet = ∅ ∧
          ZFSet.zfApp τ (i : Ordinal.{u}).toZFSet = ({∅} : ZFSet.{u}) ∧
          ∀ j < i, ZFSet.zfApp σ (j : Ordinal.{u}).toZFSet =
            ZFSet.zfApp τ (j : Ordinal.{u}).toZFSet)) →
        ZFSet.zfApp W₀ τ ⊆ ZFSet.zfApp W₁ σ) →
      (∀ x ∈ X, ∃ σ ∈ words, x ∉ ZFSet.zfApp W₀ σ) →
      ∃ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet ({∅, {∅}} : ZFSet.{u}) f ∧
        X.sep (fun x ↦ ∃ n : ℕ, 0 < n ∧
          x ∈ ZFSet.zfApp W₁ (ZFSet.zfRestrict f (n : Ordinal.{u}).toZFSet) ∧
          x ∉ ZFSet.zfApp W₀ (ZFSet.zfRestrict f ((n + 1 : ℕ) : Ordinal.{u}).toZFSet)) ∈ F

theorem isModelSuitableFilter_def (M : ZFClass.{u}) (F X : ZFSet.{u}) :
    M.IsModelSuitableFilter F X =
      (M.IsModelProperFilterOn F X ∧
        ∀ W₀ W₁ : ZFSet.{u}, W₀ ∈ M → W₁ ∈ M →
          let words := (Ordinal.omega0.toZFSet.prod ({∅, {∅}} : ZFSet.{u})).powerset.sep fun σ ↦
            ∃ n : ℕ, 0 < n ∧ ZFSet.IsFunc (n : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u}) σ
          (ZFSet.IsFunc words F W₀ ∧ ZFSet.IsFunc words F W₁) →
          (∀ σ ∈ words, ZFSet.zfApp W₁ σ ⊆ ZFSet.zfApp W₀ σ) →
          (∀ (k l : ℕ), 0 < k → 0 < l → ∀ (σ τ : ZFSet.{u}),
            ZFSet.IsFunc (k : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u}) σ →
            ZFSet.IsFunc (l : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u}) τ →
            (k < l ∨ (k = l ∧ ∃ i < k, ZFSet.zfApp σ (i : Ordinal.{u}).toZFSet = ∅ ∧
              ZFSet.zfApp τ (i : Ordinal.{u}).toZFSet = ({∅} : ZFSet.{u}) ∧
              ∀ j < i, ZFSet.zfApp σ (j : Ordinal.{u}).toZFSet =
                ZFSet.zfApp τ (j : Ordinal.{u}).toZFSet)) →
            ZFSet.zfApp W₀ τ ⊆ ZFSet.zfApp W₁ σ) →
          (∀ x ∈ X, ∃ σ ∈ words, x ∉ ZFSet.zfApp W₀ σ) →
          ∃ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet ({∅, {∅}} : ZFSet.{u}) f ∧
            X.sep (fun x ↦ ∃ n : ℕ, 0 < n ∧
              x ∈ ZFSet.zfApp W₁ (ZFSet.zfRestrict f (n : Ordinal.{u}).toZFSet) ∧
              x ∉ ZFSet.zfApp W₀ (ZFSet.zfRestrict f ((n + 1 : ℕ) : Ordinal.{u}).toZFSet)) ∈ F) :=
  rfl

@[simp]
theorem isModelSuitableFilter_iff {M : ZFClass.{u}} {F X : ZFSet.{u}} :
    M.IsModelSuitableFilter F X ↔
      M.IsModelProperFilterOn F X ∧
        ∀ W₀ W₁ : ZFSet.{u}, W₀ ∈ M → W₁ ∈ M →
          let words := (Ordinal.omega0.toZFSet.prod ({∅, {∅}} : ZFSet.{u})).powerset.sep fun σ ↦
            ∃ n : ℕ, 0 < n ∧ ZFSet.IsFunc (n : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u}) σ
          (ZFSet.IsFunc words F W₀ ∧ ZFSet.IsFunc words F W₁) →
          (∀ σ ∈ words, ZFSet.zfApp W₁ σ ⊆ ZFSet.zfApp W₀ σ) →
          (∀ (k l : ℕ), 0 < k → 0 < l → ∀ (σ τ : ZFSet.{u}),
            ZFSet.IsFunc (k : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u}) σ →
            ZFSet.IsFunc (l : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u}) τ →
            (k < l ∨ (k = l ∧ ∃ i < k, ZFSet.zfApp σ (i : Ordinal.{u}).toZFSet = ∅ ∧
              ZFSet.zfApp τ (i : Ordinal.{u}).toZFSet = ({∅} : ZFSet.{u}) ∧
              ∀ j < i, ZFSet.zfApp σ (j : Ordinal.{u}).toZFSet =
                ZFSet.zfApp τ (j : Ordinal.{u}).toZFSet)) →
            ZFSet.zfApp W₀ τ ⊆ ZFSet.zfApp W₁ σ) →
          (∀ x ∈ X, ∃ σ ∈ words, x ∉ ZFSet.zfApp W₀ σ) →
          ∃ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet ({∅, {∅}} : ZFSet.{u}) f ∧
            X.sep (fun x ↦ ∃ n : ℕ, 0 < n ∧
              x ∈ ZFSet.zfApp W₁ (ZFSet.zfRestrict f (n : Ordinal.{u}).toZFSet) ∧
              x ∉ ZFSet.zfApp W₀ (ZFSet.zfRestrict f ((n + 1 : ℕ) : Ordinal.{u}).toZFSet)) ∈ F :=
  Iff.rfl

end InternalFilters

/-! ### 3. Ground-Model Filter Extraction and Model-Theoretic Wimmers's Lemma -/

section ModelWimmers

variable {u}

/-- The ground-model filter `forcedGroundFilter M pSet leSet one X uDot` consisting of all sets
`A ∈ powerset^M(X)` such that `one ⊩ Ǎ ∈ uDot`. -/
noncomputable def forcedGroundFilter (M : ZFClass.{u})
    (pSet leSet one X uDot : ZFSet.{u}) : ZFSet.{u} :=
  (M.powersetM X).sep fun A ↦ ForcesMem pSet leSet one (ZFSet.checkName one A) uDot

theorem forcedGroundFilter_def (M : ZFClass.{u}) (pSet leSet one X uDot : ZFSet.{u}) :
    M.forcedGroundFilter pSet leSet one X uDot =
      (M.powersetM X).sep fun A ↦ ForcesMem pSet leSet one (ZFSet.checkName one A) uDot := by
  rfl

theorem mem_forcedGroundFilter_iff {M : ZFClass.{u}} {pSet leSet one X uDot A : ZFSet.{u}} :
    A ∈ M.forcedGroundFilter pSet leSet one X uDot ↔
      A ∈ M.powersetM X ∧ ForcesMem pSet leSet one (ZFSet.checkName one A) uDot := by
  simp [forcedGroundFilter]

theorem forcedGroundFilter_subset_powersetM (M : ZFClass.{u})
    (pSet leSet one X uDot : ZFSet.{u}) :
    M.forcedGroundFilter pSet leSet one X uDot ⊆ M.powersetM X :=
  ZFSet.sep_subset

/-- Inside any `ZF` model `M` containing `pSet, leSet, one, X, uDot`, the extracted ground-model
filter `M.forcedGroundFilter pSet leSet one X uDot` is an element of `M`. -/
theorem IsZFModel.forcedGroundFilter_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one X uDot : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M) (hXM : X ∈ M) (huM : uDot ∈ M) :
    M.forcedGroundFilter pSet leSet one X uDot ∈ M := by
  have htr := hM.isTransitiveClass
  have hpowM : M.powersetM X ∈ M := hM.powersetM_mem hXM
  obtain ⟨fChk, hfChkM, hfChkPart, _, hfChkSpec⟩ := hM.exists_checkName_func honeM hpowM
  have hfm : ModelDef M 1 (fun xs ↦ ForcesMem pSet leSet one (xs 0).val uDot) :=
    (((((uDef_forcesMem.toModelDef hM).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).fix ⟨one, honeM⟩).relabel
      ![1, 0]).fix ⟨uDot, huM⟩
  have hdef : M.ModelDef 1 (fun xs ↦
      (xs 0).val ∈ M.powersetM X ∧
          ForcesMem pSet leSet one (ZFSet.checkName one (xs 0).val) uDot) := by
    refine ModelDef.congr (fun xs ↦ ?_) <|
      (ModelDef.of_mem_const 0 ⟨M.powersetM X, hpowM⟩).and <|
        ModelDef.ex ((mDef_pairMem_const htr ⟨fChk, hfChkM⟩ 1 0).and (hfm.relabel ![0]))
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun ⟨hA, hfor⟩ ↦ ⟨hA, ⟨⟨ZFSet.checkName one (xs 0).val,
        pfa_pairR_mem htr (htr.mem_of_mem hfChkM (hfChkSpec (xs 0).val hA))⟩,
      hfChkSpec (xs 0).val hA, hfor⟩⟩,
      fun ⟨hA, c, hpair, hfor⟩ ↦ ⟨hA, ?_⟩⟩
    have hcEq : c.val = ZFSet.checkName one (xs 0).val :=
      hfChkPart.2 (xs 0).val c.val (ZFSet.checkName one (xs 0).val) hpair (hfChkSpec (xs 0).val hA)
    exact hcEq ▸ hfor
  have hEq : M.forcedGroundFilter pSet leSet one X uDot =
      (M.powersetM X).sep (fun A ↦
        A ∈ M.powersetM X ∧ ForcesMem pSet leSet one (ZFSet.checkName one A) uDot) := by
    ext A
    simp only [mem_forcedGroundFilter_iff, ZFSet.mem_sep]
    exact ⟨fun ⟨hA, hf⟩ ↦ ⟨hA, hA, hf⟩, fun ⟨hA, _, hf⟩ ↦ ⟨hA, hf⟩⟩
  rw [hEq]
  exact hdef.sep_mem htr hM.satisfiesComprehension hpowM

/-- Syntactic forcing condition that `uDot` is forced to be a proper filter on ground subsets
of `X̌` inside `(pSet, leSet, one)`. -/
@[expose] def IsForcedProperFilterOn (M : ZFClass.{u}) (pSet leSet one X uDot : ZFSet.{u}) : Prop :=
  ZFSet.IsZFForcingPoset pSet leSet one ∧
  ForcesMem pSet leSet one (ZFSet.checkName one X) uDot ∧
  (∀ p ∈ pSet, ¬ ForcesMem pSet leSet p (ZFSet.checkName one ∅) uDot) ∧
  (∀ p ∈ pSet, ∀ a ∈ M.powersetM X, ∀ b ∈ M.powersetM X, a ⊆ b →
    ForcesMem pSet leSet p (ZFSet.checkName one a) uDot →
    ForcesMem pSet leSet p (ZFSet.checkName one b) uDot) ∧
  (∀ p ∈ pSet, ∀ a ∈ M.powersetM X, ∀ b ∈ M.powersetM X,
    ForcesMem pSet leSet p (ZFSet.checkName one a) uDot →
    ForcesMem pSet leSet p (ZFSet.checkName one b) uDot →
    ForcesMem pSet leSet p (ZFSet.checkName one (a ∩ b)) uDot)

theorem isForcedProperFilterOn_def (M : ZFClass.{u}) (pSet leSet one X uDot : ZFSet.{u}) :
    M.IsForcedProperFilterOn pSet leSet one X uDot =
      (ZFSet.IsZFForcingPoset pSet leSet one ∧
        ForcesMem pSet leSet one (ZFSet.checkName one X) uDot ∧
        (∀ p ∈ pSet, ¬ ForcesMem pSet leSet p (ZFSet.checkName one ∅) uDot) ∧
        (∀ p ∈ pSet, ∀ a ∈ M.powersetM X, ∀ b ∈ M.powersetM X, a ⊆ b →
          ForcesMem pSet leSet p (ZFSet.checkName one a) uDot →
          ForcesMem pSet leSet p (ZFSet.checkName one b) uDot) ∧
        (∀ p ∈ pSet, ∀ a ∈ M.powersetM X, ∀ b ∈ M.powersetM X,
          ForcesMem pSet leSet p (ZFSet.checkName one a) uDot →
          ForcesMem pSet leSet p (ZFSet.checkName one b) uDot →
          ForcesMem pSet leSet p (ZFSet.checkName one (a ∩ b)) uDot)) :=
  rfl

@[simp]
theorem isForcedProperFilterOn_iff {M : ZFClass.{u}} {pSet leSet one X uDot : ZFSet.{u}} :
    M.IsForcedProperFilterOn pSet leSet one X uDot ↔
      ZFSet.IsZFForcingPoset pSet leSet one ∧
      ForcesMem pSet leSet one (ZFSet.checkName one X) uDot ∧
      (∀ p ∈ pSet, ¬ ForcesMem pSet leSet p (ZFSet.checkName one ∅) uDot) ∧
      (∀ p ∈ pSet, ∀ a ∈ M.powersetM X, ∀ b ∈ M.powersetM X, a ⊆ b →
        ForcesMem pSet leSet p (ZFSet.checkName one a) uDot →
        ForcesMem pSet leSet p (ZFSet.checkName one b) uDot) ∧
      (∀ p ∈ pSet, ∀ a ∈ M.powersetM X, ∀ b ∈ M.powersetM X,
        ForcesMem pSet leSet p (ZFSet.checkName one a) uDot →
        ForcesMem pSet leSet p (ZFSet.checkName one b) uDot →
        ForcesMem pSet leSet p (ZFSet.checkName one (a ∩ b)) uDot) :=
  Iff.rfl

/-- Syntactic forcing condition that `uDot` is forced to decide every ground subset `ǎ` of `X̌`
and thus extend a proper ground-filter structure to a forced ultrafilter. -/
@[expose] def IsForcedUltrafilterOn (M : ZFClass.{u}) (pSet leSet one X uDot : ZFSet.{u}) : Prop :=
  M.IsForcedProperFilterOn pSet leSet one X uDot ∧
  ∀ p ∈ pSet, ∀ a ∈ M.powersetM X, ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
    (ForcesMem pSet leSet q (ZFSet.checkName one a) uDot ∨
      ForcesMem pSet leSet q (ZFSet.checkName one (X \ a)) uDot)

theorem isForcedUltrafilterOn_def (M : ZFClass.{u}) (pSet leSet one X uDot : ZFSet.{u}) :
    M.IsForcedUltrafilterOn pSet leSet one X uDot =
      (M.IsForcedProperFilterOn pSet leSet one X uDot ∧
        ∀ p ∈ pSet, ∀ a ∈ M.powersetM X, ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
          (ForcesMem pSet leSet q (ZFSet.checkName one a) uDot ∨
            ForcesMem pSet leSet q (ZFSet.checkName one (X \ a)) uDot)) :=
  rfl

@[simp]
theorem isForcedUltrafilterOn_iff {M : ZFClass.{u}} {pSet leSet one X uDot : ZFSet.{u}} :
    M.IsForcedUltrafilterOn pSet leSet one X uDot ↔
      M.IsForcedProperFilterOn pSet leSet one X uDot ∧
      ∀ p ∈ pSet, ∀ a ∈ M.powersetM X, ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
        (ForcesMem pSet leSet q (ZFSet.checkName one a) uDot ∨
          ForcesMem pSet leSet q (ZFSet.checkName one (X \ a)) uDot) :=
  Iff.rfl

theorem IsForcedUltrafilterOn.exists_forcesMem_of_not_forcesMem {M : ZFClass.{u}}
    (hM : M.IsZFModel) {pSet leSet one X uDot a : ZFSet.{u}}
    (hu : M.IsForcedUltrafilterOn pSet leSet one X uDot)
    (hXM : X ∈ M) (ha : a ∈ M.powersetM X)
    (hnot : ¬ ForcesMem pSet leSet one (ZFSet.checkName one (X \ a)) uDot) :
    ∃ q ∈ pSet, ForcesMem pSet leSet q (ZFSet.checkName one a) uDot := by
  have hP := hu.1.1
  have hcompM : X \ a ∈ M.powersetM X :=
    (mem_powersetM_iff).mpr
      ⟨fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1,
        hM.isRudimentaryClosed.sdiff_mem hXM (mem_powersetM_iff.mp ha).2⟩
  have hnotdense : ¬ ∀ p ∈ pSet, ZFSet.pair p one ∈ leSet →
      ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
        ForcesMem pSet leSet q (ZFSet.checkName one (X \ a)) uDot := fun hd ↦
    hnot (forcesMem_of_dense hP hP.1 hd)
  push Not at hnotdense
  obtain ⟨p, hp, _, hpno⟩ := hnotdense
  obtain ⟨q, hq, hqp, hqa | hqc⟩ := hu.2 p hp a ha
  · exact ⟨q, hq, hqa⟩
  · exact (hpno q hq hqp hqc).elim

/-- The extracted ground-model filter `M.forcedGroundFilter pSet leSet one X uDot` is an
internal proper filter on `X` in `M`. -/
theorem IsZFModel.isModelProperFilterOn_forcedGroundFilter {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one X uDot : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M) (hXM : X ∈ M) (huM : uDot ∈ M)
    (hu : M.IsForcedProperFilterOn pSet leSet one X uDot) :
    M.IsModelProperFilterOn (M.forcedGroundFilter pSet leSet one X uDot) X := by
  have hP := hu.1
  have hmem : M.forcedGroundFilter pSet leSet one X uDot ∈ M :=
    hM.forcedGroundFilter_mem hpM hleM honeM hXM huM
  refine ⟨⟨hmem, hXM, ZFSet.sep_subset, ?_, ?_, ?_⟩, ?_⟩
  · exact mem_forcedGroundFilter_iff.mpr ⟨(mem_powersetM_iff).mpr ⟨Subset.rfl, hXM⟩, hu.2.1⟩
  · intro a ha b hb hab
    rw [mem_forcedGroundFilter_iff] at ha ⊢
    exact ⟨hb, hu.2.2.2.1 one hP.1 a ha.1 b hb hab ha.2⟩
  · intro a ha b hb
    rw [mem_forcedGroundFilter_iff] at ha hb ⊢
    have habM : a ∩ b ∈ M.powersetM X :=
      (mem_powersetM_iff).mpr
        ⟨fun z hz ↦ (mem_powersetM_iff.mp ha.1).1 (ZFSet.mem_inter.mp hz).1,
          hM.isRudimentaryClosed.inter_mem
            (mem_powersetM_iff.mp ha.1).2 (mem_powersetM_iff.mp hb.1).2⟩
    exact ⟨habM, hu.2.2.2.2 one hP.1 a ha.1 b hb.1 ha.2 hb.2⟩
  · intro h0
    exact hu.2.2.1 one hP.1 (mem_forcedGroundFilter_iff.mp h0).2

/-- If `G` is `M`-generic with `one ∈ G`, then `M.forcedGroundFilter pSet leSet one X uDot` is a
subset of `ZFSet.nameVal G uDot`. -/
theorem IsZFModel.forcedGroundFilter_subset_nameVal {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one X uDot : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M) (huM : uDot ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    M.forcedGroundFilter pSet leSet one X uDot ⊆ ZFSet.nameVal G uDot := by
  intro A hA
  obtain ⟨hApow, hfor⟩ := mem_forcedGroundFilter_iff.mp hA
  have hAM : A ∈ M := (mem_powersetM_iff.mp hApow).2
  have hchkM : ZFSet.checkName one A ∈ M := hM.pfa_check_mem honeM hAM
  have hval := (pfaMem_truth_iff hM hP hpM hleM hG hchkM huM).mpr ⟨one, hG.2.1, hfor⟩
  rwa [ZFSet.nameVal_checkName hG.2.1] at hval

/-- **Model-theoretic Wimmers's Lemma**: inside a transitive `ZFC` model `M`, if
`(pSet, leSet, one) ∈ M` satisfies the `κ`-chain condition and forces `uDot` to be an ultrafilter
on `X̌`, then `M.forcedGroundFilter pSet leSet one X uDot` is an `M`-proper, internally
`κ`-saturated filter on `X` in `M`. -/
theorem IsZFCModel.isModelFilterSaturated_forcedGroundFilter {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {pSet leSet one X uDot : ZFSet.{u}} {κ : Ordinal.{u}}
    (hXM : X ∈ M) (huM : uDot ∈ M)
    (hcc : M.HasModelChainCondition pSet leSet one κ)
    (hu : M.IsForcedUltrafilterOn pSet leSet one X uDot) :
    M.IsModelFilterSaturated (M.forcedGroundFilter pSet leSet one X uDot) X κ := by
  have hZF := hM.isZFModel
  have htr := hZF.isTransitiveClass
  rcases hcc with ⟨hP, hpM, hleM, honeM, hκ, hantiCC⟩
  let F := M.forcedGroundFilter pSet leSet one X uDot
  have hFM : F ∈ M := hZF.forcedGroundFilter_mem hpM hleM honeM hXM huM
  have hIM : M.negIdealM X F ∈ M := hZF.negIdealM_mem hXM hFM
  refine ⟨hIM, hXM, hκ, fun 𝒜 h𝒜M h𝒜 ↦ ?_⟩
  have hpowM : M.powersetM X ∈ M := hZF.powersetM_mem hXM
  obtain ⟨fChk, hfChkM, hfChkPart, _, hfChkSpec⟩ := hZF.exists_checkName_func honeM hpowM
  have hfm : ModelDef M 2 (fun xs ↦ ForcesMem pSet leSet (xs 1).val (xs 0).val uDot) :=
    ((((uDef_forcesMem.toModelDef hZF).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel
      ![2, 1, 0]).fix ⟨uDot, huM⟩
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun a q ↦
    ∃ c : ZFSet.{u}, ZFSet.pair a c ∈ fChk ∧ ForcesMem pSet leSet q c uDot
  have hR : ModelDef M 2 (fun xs ↦ R (xs 0).val (xs 1).val) := by
    refine ModelDef.congr (fun xs ↦ ?_) <|
      ModelDef.ex ((mDef_pairMem_const htr ⟨fChk, hfChkM⟩ 1 0).and (hfm.relabel ![0, 2]))
    simp only [R, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨c, hpair, hf⟩ ↦ ⟨⟨c, pfa_pairR_mem htr (htr.mem_of_mem hfChkM hpair)⟩, hpair, hf⟩,
      fun ⟨c, hpair, hf⟩ ↦ ⟨c.val, hpair, hf⟩⟩
  have htot : ∀ a ∈ 𝒜, ∃ q ∈ pSet, R a q := by
    intro a ha𝒜
    have haSub : a ⊆ X := ZFSet.mem_powerset.mp (h𝒜.1 ha𝒜)
    have haM : a ∈ M := htr.mem_of_mem h𝒜M ha𝒜
    have haPow : a ∈ M.powersetM X := (mem_powersetM_iff).mpr ⟨haSub, haM⟩
    have haNotI : a ∉ M.negIdealM X F := h𝒜.2.1 a ha𝒜
    have hnotFor : ¬ ForcesMem pSet leSet one (ZFSet.checkName one (X \ a)) uDot := by
      intro hfor
      apply haNotI
      refine mem_negIdealM_iff.mpr ⟨haPow, mem_forcedGroundFilter_iff.mpr ⟨?_, hfor⟩⟩
      exact (mem_powersetM_iff).mpr ⟨fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1,
        hZF.isRudimentaryClosed.sdiff_mem hXM haM⟩
    obtain ⟨q, hq, hqfor⟩ := hu.exists_forcesMem_of_not_forcesMem hZF hXM haPow hnotFor
    exact ⟨q, hq, ZFSet.checkName one a, hfChkSpec a haPow, hqfor⟩
  obtain ⟨g, hgM, hgFunc, hgSpec⟩ := hM.pfa_exists_choice h𝒜M hpM hR htot
  have hgForce : ∀ a ∈ 𝒜, ∀ q : ZFSet.{u}, ZFSet.pair a q ∈ g →
      ForcesMem pSet leSet q (ZFSet.checkName one a) uDot := by
    intro a ha𝒜 q hpair
    have haPow : a ∈ M.powersetM X :=
      (mem_powersetM_iff).mpr ⟨ZFSet.mem_powerset.mp (h𝒜.1 ha𝒜), htr.mem_of_mem h𝒜M ha𝒜⟩
    obtain ⟨c, hcf, hcfor⟩ := hgSpec a ha𝒜 q hpair
    have hcEq : c = ZFSet.checkName one a :=
      hfChkPart.2 a c (ZFSet.checkName one a) hcf (hfChkSpec a haPow)
    exact hcEq ▸ hcfor
  let A' := ZFSet.pfaRn g
  have hA'M : A' ∈ M := hZF.zfRan_mem hgM
  have hA'sub : A' ⊆ pSet := fun q hq ↦ by
    obtain ⟨a, haq⟩ := ZFSet.pfa_mem_ran_i.mp hq
    exact (ZFSet.pair_mem_prod.mp (hgFunc.1 haq)).2
  have hA'anti : ∀ q₁ ∈ A', ∀ q₂ ∈ A', q₁ ≠ q₂ →
      ¬ ∃ r ∈ pSet, ZFSet.pair r q₁ ∈ leSet ∧ ZFSet.pair r q₂ ∈ leSet := by
    intro q₁ hq₁ q₂ hq₂ hne ⟨r, hr, hrq₁, hrq₂⟩
    obtain ⟨a₁, ha₁q₁⟩ := ZFSet.pfa_mem_ran_i.mp hq₁
    obtain ⟨a₂, ha₂q₂⟩ := ZFSet.pfa_mem_ran_i.mp hq₂
    have ha₁𝒜 : a₁ ∈ 𝒜 := (ZFSet.pair_mem_prod.mp (hgFunc.1 ha₁q₁)).1
    have ha₂𝒜 : a₂ ∈ 𝒜 := (ZFSet.pair_mem_prod.mp (hgFunc.1 ha₂q₂)).1
    have ha₁₂ : a₁ ≠ a₂ := by
      intro heq
      subst heq
      exact hne ((hgFunc.2 a₁ ha₁𝒜).unique ha₁q₁ ha₂q₂)
    have hinterI : a₁ ∩ a₂ ∈ M.negIdealM X F := h𝒜.2.2 a₁ ha₁𝒜 a₂ ha₂𝒜 ha₁₂
    obtain ⟨hinterPow, hcompMem⟩ := mem_negIdealM_iff.mp hinterI
    have hcompFor : ForcesMem pSet leSet one (ZFSet.checkName one (X \ (a₁ ∩ a₂))) uDot :=
      (mem_forcedGroundFilter_iff.mp hcompMem).2
    have ha₁Pow : a₁ ∈ M.powersetM X :=
      (mem_powersetM_iff).mpr ⟨ZFSet.mem_powerset.mp (h𝒜.1 ha₁𝒜), htr.mem_of_mem h𝒜M ha₁𝒜⟩
    have ha₂Pow : a₂ ∈ M.powersetM X :=
      (mem_powersetM_iff).mpr ⟨ZFSet.mem_powerset.mp (h𝒜.1 ha₂𝒜), htr.mem_of_mem h𝒜M ha₂𝒜⟩
    have hcompPow : X \ (a₁ ∩ a₂) ∈ M.powersetM X :=
      (mem_powersetM_iff).mpr
        ⟨fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1,
          hZF.isRudimentaryClosed.sdiff_mem hXM (mem_powersetM_iff.mp hinterPow).2⟩
    have hr1 : ForcesMem pSet leSet r (ZFSet.checkName one a₁) uDot :=
      (hgForce a₁ ha₁𝒜 q₁ ha₁q₁).mono hP hr hrq₁
    have hr2 : ForcesMem pSet leSet r (ZFSet.checkName one a₂) uDot :=
      (hgForce a₂ ha₂𝒜 q₂ ha₂q₂).mono hP hr hrq₂
    have hr12 : ForcesMem pSet leSet r (ZFSet.checkName one (a₁ ∩ a₂)) uDot :=
      hu.1.2.2.2.2 r hr a₁ ha₁Pow a₂ ha₂Pow hr1 hr2
    have hrComp : ForcesMem pSet leSet r (ZFSet.checkName one (X \ (a₁ ∩ a₂))) uDot :=
      hcompFor.mono hP hr (hP.2.2.2.2 r hr)
    have hrBot := hu.1.2.2.2.2 r hr (a₁ ∩ a₂) hinterPow (X \ (a₁ ∩ a₂)) hcompPow hr12 hrComp
    have hinterEmpty : (a₁ ∩ a₂) ∩ (X \ (a₁ ∩ a₂)) = ∅ := by
      ext z
      simp only [ZFSet.mem_inter, ZFSet.mem_sdiff, ZFSet.notMem_empty, iff_false]
      rintro ⟨hz, _, hnotz⟩
      exact hnotz hz
    rw [hinterEmpty] at hrBot
    exact hu.1.2.2.1 r hr hrBot
  have hgInj : ZFSet.IsZFInjection 𝒜 A' g := by
    refine ⟨⟨fun p hp ↦ ?_, hgFunc.2⟩, fun a₁ ha₁𝒜 a₂ ha₂𝒜 q ha₁q ha₂q ↦ ?_⟩
    · obtain ⟨a, b, rfl⟩ : ∃ a b, p = ZFSet.pair a b := by
        rcases ZFSet.mem_prod.mp (hgFunc.1 hp) with ⟨a, _, b, _, hab⟩
        exact ⟨a, b, hab⟩
      exact ZFSet.pair_mem_prod.mpr ⟨(ZFSet.pair_mem_prod.mp (hgFunc.1 hp)).1,
        ZFSet.pfa_mem_ran_i.mpr ⟨a, hp⟩⟩
    · by_contra ha₁₂
      have hinterI : a₁ ∩ a₂ ∈ M.negIdealM X F := h𝒜.2.2 a₁ ha₁𝒜 a₂ ha₂𝒜 ha₁₂
      obtain ⟨hinterPow, hcompMem⟩ := mem_negIdealM_iff.mp hinterI
      have hcompFor : ForcesMem pSet leSet one (ZFSet.checkName one (X \ (a₁ ∩ a₂))) uDot :=
        (mem_forcedGroundFilter_iff.mp hcompMem).2
      have hqP : q ∈ pSet := (ZFSet.pair_mem_prod.mp (hgFunc.1 ha₁q)).2
      have ha₁Pow : a₁ ∈ M.powersetM X :=
        (mem_powersetM_iff).mpr ⟨ZFSet.mem_powerset.mp (h𝒜.1 ha₁𝒜), htr.mem_of_mem h𝒜M ha₁𝒜⟩
      have ha₂Pow : a₂ ∈ M.powersetM X :=
        (mem_powersetM_iff).mpr ⟨ZFSet.mem_powerset.mp (h𝒜.1 ha₂𝒜), htr.mem_of_mem h𝒜M ha₂𝒜⟩
      have hcompPow : X \ (a₁ ∩ a₂) ∈ M.powersetM X :=
        (mem_powersetM_iff).mpr
          ⟨fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1,
            hZF.isRudimentaryClosed.sdiff_mem hXM (mem_powersetM_iff.mp hinterPow).2⟩
      have hq12 := hu.1.2.2.2.2 q hqP a₁ ha₁Pow a₂ ha₂Pow
        (hgForce a₁ ha₁𝒜 q ha₁q) (hgForce a₂ ha₂𝒜 q ha₂q)
      have hqComp := hcompFor.mono hP hqP (hP.2.2.2.2 q hqP)
      have hqBot := hu.1.2.2.2.2 q hqP (a₁ ∩ a₂) hinterPow (X \ (a₁ ∩ a₂)) hcompPow hq12 hqComp
      have hinterEmpty : (a₁ ∩ a₂) ∩ (X \ (a₁ ∩ a₂)) = ∅ := by
        ext z
        simp only [ZFSet.mem_inter, ZFSet.mem_sdiff, ZFSet.notMem_empty, iff_false]
        rintro ⟨hz, _, hnotz⟩
        exact hnotz hz
      rw [hinterEmpty] at hqBot
      exact hu.1.2.2.1 q hqP hqBot
  obtain ⟨α, hακ, h, hhM, hhInj⟩ := hantiCC A' hA'M hA'sub hA'anti
  have hαM : α.toZFSet ∈ M := hZF.ord_mem_of_lt hακ hκ.1
  exact ⟨α, hακ, ZFSet.pfaCmp 𝒜 α.toZFSet g h, hZF.pfaComp_mem h𝒜M hαM hgM hhM,
    ZFSet.pfaCmp_isZFInj hgInj hhInj⟩

/-- Countable-model generic-extension version of Wimmers's Lemma: if `M` is a countable
transitive `ZFC` model, `(pSet, leSet, one) ∈ M` has the `κ`-chain condition in `M`, and
`nameVal G uDot` is an internal ultrafilter on `X` in `M[G]` for every `M`-generic `G`, then
`M.forcedGroundFilter pSet leSet one X uDot` is an `M`-proper, internally `κ`-saturated filter
in `M` contained in `nameVal G uDot` for every `M`-generic `G`. -/
theorem IsZFCModel.isForcedUltrafilterOn_of_countable {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hMcnt : M.Countable) {pSet leSet one X uDot : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (hXM : X ∈ M) (huM : uDot ∈ M)
    (hgen : ∀ G : Set ZFSet.{u}, M.IsGenericFilter pSet leSet one G →
      (M.genericExtension G).IsModelUltrafilterOn (ZFSet.nameVal G uDot) X) :
    M.IsForcedUltrafilterOn pSet leSet one X uDot := by
  have hZF := hM.isZFModel
  have honeM : one ∈ M := hZF.isTransitiveClass.mem_of_mem hpM hP.1
  have hmemTruth : ∀ p ∈ pSet, ∀ a ∈ M,
      (∀ G : Set ZFSet.{u}, M.IsGenericFilter pSet leSet one G → p ∈ G →
        a ∈ ZFSet.nameVal G uDot) →
      ForcesMem pSet leSet p (ZFSet.checkName one a) uDot := by
    intro p hp a haM hall
    refine forcesMem_of_dense hP hp fun q hq hqp ↦ ?_
    obtain ⟨G, hqG, hG⟩ := exists_isGenericFilter_of_countable hMcnt hP hq
    have haVal : a ∈ ZFSet.nameVal G uDot := hall G hG (hG.2.2.1 q hqG p hp hqp)
    have hchkM : ZFSet.checkName one a ∈ M := hZF.pfa_check_mem honeM haM
    rw [← ZFSet.nameVal_checkName hG.2.1 a] at haVal
    obtain ⟨r, hrG, hrfor⟩ := (pfaMem_truth_iff hZF hP hpM hleM hG hchkM huM).mp haVal
    obtain ⟨s, hsG, hsr, hsq⟩ := hG.2.2.2.1 r hrG q hqG
    exact ⟨s, hG.1 s hsG, hsq, hrfor.mono hP (hG.1 s hsG) hsr⟩
  refine ⟨⟨hP, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hmemTruth one hP.1 X hXM fun G hG _ ↦ (hgen G hG).1.1.2.2.2.1
  · intro p hp hfor
    obtain ⟨G, hpG, hG⟩ := exists_isGenericFilter_of_countable hMcnt hP hp
    have hchkM : ZFSet.checkName one ∅ ∈ M :=
      hZF.pfa_check_mem honeM hZF.isRudimentaryClosed.empty_mem
    have h0mem := (pfaMem_truth_iff hZF hP hpM hleM hG hchkM huM).mpr ⟨p, hpG, hfor⟩
    rw [ZFSet.nameVal_checkName hG.2.1] at h0mem
    exact (hgen G hG).1.2 h0mem
  · intro p hp a haPow b hbPow hab haFor
    have haM : a ∈ M := (mem_powersetM_iff.mp haPow).2
    have hbM : b ∈ M := (mem_powersetM_iff.mp hbPow).2
    refine hmemTruth p hp b hbM fun G hG hpG ↦ ?_
    have haVal : a ∈ ZFSet.nameVal G uDot := by
      rw [← ZFSet.nameVal_checkName hG.2.1 a]
      exact (pfaMem_truth_iff hZF hP hpM hleM hG
        (hZF.pfa_check_mem honeM haM) huM).mpr ⟨p, hpG, haFor⟩
    have hbPowExt : b ∈ (M.genericExtension G).powersetM X :=
      mem_powersetM_iff.mpr ⟨(mem_powersetM_iff.mp hbPow).1,
        pfa_subset_genExt hZF honeM hG hbM⟩
    exact (hgen G hG).1.1.2.2.2.2.1 a haVal b hbPowExt hab
  · intro p hp a haPow b hbPow haFor hbFor
    have haM : a ∈ M := (mem_powersetM_iff.mp haPow).2
    have hbM : b ∈ M := (mem_powersetM_iff.mp hbPow).2
    have habM : a ∩ b ∈ M := hZF.isRudimentaryClosed.inter_mem haM hbM
    refine hmemTruth p hp (a ∩ b) habM fun G hG hpG ↦ ?_
    have haVal : a ∈ ZFSet.nameVal G uDot := by
      rw [← ZFSet.nameVal_checkName hG.2.1 a]
      exact (pfaMem_truth_iff hZF hP hpM hleM hG
        (hZF.pfa_check_mem honeM haM) huM).mpr ⟨p, hpG, haFor⟩
    have hbVal : b ∈ ZFSet.nameVal G uDot := by
      rw [← ZFSet.nameVal_checkName hG.2.1 b]
      exact (pfaMem_truth_iff hZF hP hpM hleM hG
        (hZF.pfa_check_mem honeM hbM) huM).mpr ⟨p, hpG, hbFor⟩
    exact (hgen G hG).1.1.2.2.2.2.2 a haVal b hbVal
  · intro p hp a haPow
    obtain ⟨G, hpG, hG⟩ := exists_isGenericFilter_of_countable hMcnt hP hp
    have haM : a ∈ M := (mem_powersetM_iff.mp haPow).2
    have hcompM : X \ a ∈ M := hZF.isRudimentaryClosed.sdiff_mem hXM haM
    have haPowExt : a ∈ (M.genericExtension G).powersetM X :=
      mem_powersetM_iff.mpr ⟨(mem_powersetM_iff.mp haPow).1,
        pfa_subset_genExt hZF honeM hG haM⟩
    rcases (hgen G hG).2 a haPowExt with haVal | hcVal
    · rw [← ZFSet.nameVal_checkName hG.2.1 a] at haVal
      obtain ⟨r, hrG, hrfor⟩ := (pfaMem_truth_iff hZF hP hpM hleM hG
        (hZF.pfa_check_mem honeM haM) huM).mp haVal
      obtain ⟨q, hqG, hqr, hqp⟩ := hG.2.2.2.1 r hrG p hpG
      exact ⟨q, hG.1 q hqG, hqp, .inl (hrfor.mono hP (hG.1 q hqG) hqr)⟩
    · rw [← ZFSet.nameVal_checkName hG.2.1 (X \ a)] at hcVal
      obtain ⟨r, hrG, hrfor⟩ := (pfaMem_truth_iff hZF hP hpM hleM hG
        (hZF.pfa_check_mem honeM hcompM) huM).mp hcVal
      obtain ⟨q, hqG, hqr, hqp⟩ := hG.2.2.2.1 r hrG p hpG
      exact ⟨q, hG.1 q hqG, hqp, .inr (hrfor.mono hP (hG.1 q hqG) hqr)⟩

theorem IsZFCModel.wimmers_lemma_of_countable {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hMcnt : M.Countable) {pSet leSet one X uDot : ZFSet.{u}} {κ : Ordinal.{u}}
    (hXM : X ∈ M) (huM : uDot ∈ M)
    (hcc : M.HasModelChainCondition pSet leSet one κ)
    (hgen : ∀ G : Set ZFSet.{u}, M.IsGenericFilter pSet leSet one G →
      (M.genericExtension G).IsModelUltrafilterOn (ZFSet.nameVal G uDot) X) :
    let F := M.forcedGroundFilter pSet leSet one X uDot
    F ∈ M ∧ M.IsModelProperFilterOn F X ∧ M.IsModelFilterSaturated F X κ ∧
      ∀ G : Set ZFSet.{u}, M.IsGenericFilter pSet leSet one G → F ⊆ ZFSet.nameVal G uDot := by
  have hZF := hM.isZFModel
  rcases hcc with ⟨hP, hpM, hleM, honeM, hκ, hantiCC⟩
  have hu : M.IsForcedUltrafilterOn pSet leSet one X uDot :=
    hM.isForcedUltrafilterOn_of_countable hMcnt hP hpM hleM hXM huM hgen
  have hcc' : M.HasModelChainCondition pSet leSet one κ := ⟨hP, hpM, hleM, honeM, hκ, hantiCC⟩
  exact ⟨hZF.forcedGroundFilter_mem hpM hleM honeM hXM huM,
    hZF.isModelProperFilterOn_forcedGroundFilter hpM hleM honeM hXM huM hu.1,
    hM.isModelFilterSaturated_forcedGroundFilter hXM huM hcc' hu,
    fun G hG ↦ hZF.forcedGroundFilter_subset_nameVal hP hpM hleM honeM huM hG⟩

end ModelWimmers

section ModelWitnesses

variable {u}

/-- Positive witness: in `Set.univ`, the principal ultrafilter at `∅` on `{∅}` is an internal
ultrafilter and `ℵ₁`-saturated filter. -/
theorem isModelUltrafilterOn_principal_singleton :
    IsModelUltrafilterOn (Set.univ : ZFClass.{u}) ({{∅}} : ZFSet.{u}) {∅} := by
  refine ⟨⟨⟨trivial, trivial, fun a ha ↦ ?_, ?_, fun a ha b hb hab ↦ ?_, fun a ha b hb ↦ ?_⟩, ?_⟩,
    fun a ha ↦ ?_⟩
  · rw [ZFSet.mem_singleton.mp ha]
    exact mem_powersetM_iff.mpr ⟨Subset.rfl, trivial⟩
  · exact ZFSet.mem_singleton.mpr rfl
  · rw [ZFSet.mem_singleton.mp ha] at hab
    have hbEq : b = {∅} :=
      ZFSet.ext fun z ↦ ⟨fun hz ↦ (mem_powersetM_iff.mp hb).1 hz, fun hz ↦ hab hz⟩
    exact ZFSet.mem_singleton.mpr hbEq
  · rw [ZFSet.mem_singleton.mp ha, ZFSet.mem_singleton.mp hb]
    exact ZFSet.mem_singleton.mpr (ZFSet.ext fun z ↦ by simp)
  · intro h0
    have hEq : (∅ : ZFSet.{u}) = {∅} := ZFSet.mem_singleton.mp h0
    have hmem : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [← hEq] at hmem
    exact ZFSet.notMem_empty ∅ hmem
  · by_cases hmem : (∅ : ZFSet.{u}) ∈ a
    · left
      have haEq : a = {∅} := ZFSet.ext fun z ↦
        ⟨fun hz ↦ (mem_powersetM_iff.mp ha).1 hz, fun hz ↦ ZFSet.mem_singleton.mp hz ▸ hmem⟩
      exact ZFSet.mem_singleton.mpr haEq
    · right
      have hcomp : ({∅} : ZFSet.{u}) \ a = {∅} := ZFSet.ext fun z ↦ by
        simp only [ZFSet.mem_sdiff, ZFSet.mem_singleton]
        exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, hz ▸ hmem⟩⟩
      rw [hcomp]
      exact ZFSet.mem_singleton.mpr rfl

/-- Negative witness: `∅` is never an internal proper filter on any set `X` in any class `M`. -/
theorem not_isModelProperFilterOn_empty (M : ZFClass.{u}) (X : ZFSet.{u}) :
    ¬ M.IsModelProperFilterOn ∅ X := fun h ↦
  ZFSet.notMem_empty X h.1.2.2.2.1

/-- Negative witness: no filter on `X` is internally `0`-saturated in `M`. -/
theorem not_isModelFilterSaturated_zero (M : ZFClass.{u}) (F X : ZFSet.{u}) :
    ¬ M.IsModelFilterSaturated F X 0 := by
  intro ⟨_, _, h0card, hsat⟩
  have hemp : (∅ : ZFSet.{u}) ∈ M := Ordinal.toZFSet_zero ▸ h0card.1
  obtain ⟨α, hα0, _⟩ := hsat ∅ hemp ⟨ZFSet.empty_subset _, fun _ h ↦ (ZFSet.notMem_empty _ h).elim,
    fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩
  exact not_lt_of_ge (zero_le (a := α)) hα0

end ModelWitnesses

end ZFClass
