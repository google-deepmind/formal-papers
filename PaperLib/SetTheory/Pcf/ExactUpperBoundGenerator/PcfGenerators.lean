module

public import PaperLib.SetTheory.Cardinal.PseudoPower
public import Mathlib.Order.Filter.Ultrafilter.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.SymmDiff
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Cofinal
import Mathlib.Order.Filter.Bases.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Shelah's PCF Theory: Exact Upper Bounds, Ideal Generators, Compactness, and Transitivity

This module develops foundational theorems of Shelah's possible cofinalities (PCF) theory under
standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers (`Order.Ideal`,
`Ultrafilter`, `Ordinal`, `Cardinal.IsRegular`, `Order.Ideal.IdealLe`, `Order.Ideal.IdealLt`,
`Cardinal.IsTrueCofinality`):

1. **Ultrafilter–maximal-ideal duality and progressive regular families**:
   We establish the canonical bijection between `Ultrafilter ι` and maximal ideals on `Set ι`
   (`ultrafilterDualIdeal`, `ultrafilterOfMaximalIdeal`), define progressive families of regular
   cardinals (`IsProgressiveRegularFamily`), and show that for every family of regular cardinals
   and every ultrafilter `U`, the ultraproduct order admits a unique true cofinality
   (`existsUnique_hasUltrafilterTrueCofinality`).
2. **PCF sets and Shelah's ideals `J_{<λ}` and `J_{≤λ}`**:
   We define `pcfSet`, the localized `pcfSetOn`, and Shelah's ideals `pcfLtIdeal` and
   `pcfLeIdeal`, proving equivalence with maximal ideals (`mem_pcfSet_iff_exists_isMaximal`),
   the cardinality lower bound `#ι < μ` for progressive families (`card_lt_of_mem_pcfSet`),
   `Set.range a ⊆ pcfSet a`, finite union additivity, monotonicity, and
   `pcfLeIdeal a lam = pcfLtIdeal a (Order.succ lam)`.
3. **Exact upper bounds modulo an ideal (`IsExactUpperBoundModIdeal`)**:
   We formalize `<_J`-exact upper bounds of ordinal-valued families modulo an ideal `J`, prove
   invariance under `=_J`, uniqueness modulo `J`, monotonicity in `J`, positivity `0 <_J g`, and
   the full equivalence bridging strictly `<_J`-increasing sequences with an exact upper bound
   `fun i ↦ (a i).ord` and true cofinality `Cardinal.IsTrueCofinality J (fun i ↦ (a i).ord.ToType)`.
4. **Ideal generators (`IsPcfGenerator`) and ultrafilter compactness (`max pcf`)**:
   We link exact upper bounds modulo `pcfLtIdeal a lam` to membership in `pcfLeIdeal a lam` and
   `max pcf(B) = λ` on the equality locus `{i | g i = (a i).ord}` (`mem_pcfLeIdeal_eq_ord`,
   `isGreatest_pcfSetOn_eq_ord`), formalize generators
   `pcfLeIdeal a lam = pcfLtIdeal a lam ⊔ Order.Ideal.principal B`, prove uniqueness modulo
   `pcfLtIdeal a lam`, and establish ultrafilter compactness (`exists_finset_generator_cover` and
   `max pcf(A)`).
5. **Shelah's transitivity theorem (`shelah_pcfClosure_transitive_cofinality`)**:
   Using the Fubini bind ultrafilter `U.bind D` and a Tukey/Galois comparison pair, we prove the
   localized inclusion `pcfSetOn b Y ⊆ pcfSet a` whenever `#Y < a i` for all `i`, and deduce
   `pcfSet b ⊆ pcfSet a` whenever `∀ j, b j ∈ pcfSet a` and `∀ i, #κ < a i`.
6. **Non-vacuity and sharpness witnesses**:
   We characterize `pcfSet` for finite families, exhibit concrete regular-cardinal and
   two-cardinal generator/eub witnesses, and prove sharpness failures without regularity or strict
   upper bounds.

## Main declarations

- `SetTheory.WadgeMeasurablePcfGen.ultrafilterDualIdeal`
- `SetTheory.WadgeMeasurablePcfGen.ultrafilterOfMaximalIdeal`
- `SetTheory.WadgeMeasurablePcfGen.IsProgressiveRegularFamily`
- `SetTheory.WadgeMeasurablePcfGen.IsProgressiveRegularFamily.card_lt_of_mem_pcfSet`
- `SetTheory.WadgeMeasurablePcfGen.HasUltrafilterTrueCofinality`
- `SetTheory.WadgeMeasurablePcfGen.existsUnique_hasUltrafilterTrueCofinality`
- `SetTheory.WadgeMeasurablePcfGen.pcfSet`, `SetTheory.WadgeMeasurablePcfGen.pcfSetOn`
- `SetTheory.WadgeMeasurablePcfGen.pcfLtIdeal`, `SetTheory.WadgeMeasurablePcfGen.pcfLeIdeal`
- `SetTheory.WadgeMeasurablePcfGen.IdealEq`
- `SetTheory.WadgeMeasurablePcfGen.IsExactUpperBoundModIdeal`
- `SetTheory.WadgeMeasurablePcfGen.isTrueCofinality_iff_exists_isExactUpperBoundModIdeal`
- `SetTheory.WadgeMeasurablePcfGen.IsExactUpperBoundModIdeal.mem_pcfLeIdeal_eq_ord`
- `SetTheory.WadgeMeasurablePcfGen.IsExactUpperBoundModIdeal.isGreatest_pcfSetOn_eq_ord`
- `SetTheory.WadgeMeasurablePcfGen.IsPcfGenerator`
- `SetTheory.WadgeMeasurablePcfGen.exists_finset_generator_cover`
- `SetTheory.WadgeMeasurablePcfGen.exists_isGreatest_pcfSet_of_isPcfGenerator_cover`
- `SetTheory.WadgeMeasurablePcfGen.shelah_pcfClosure_transitive_cofinality`
-/

universe u v

open Cardinal

public section

namespace SetTheory.WadgeMeasurablePcfGen

/-! ### Ultrafilter–maximal-ideal duality -/

section UltrafilterDuality

variable {ι : Type*}

/-- The dual ideal of an ultrafilter `U` on `ι`, consisting of sets whose complement lies in `U`.
-/
def ultrafilterDualIdeal (U : Ultrafilter ι) : Order.Ideal (Set ι) where
  carrier := {s : Set ι | sᶜ ∈ U}
  lower' := fun {s t} hst ht ↦ U.sets_of_superset ht (Set.compl_subset_compl.mpr hst)
  nonempty' := ⟨∅, by change (∅ : Set ι)ᶜ ∈ U; rw [Set.compl_empty]; exact U.univ_sets⟩
  directed' := fun s hs t ht ↦
    ⟨s ∪ t, by change (s ∪ t)ᶜ ∈ U; rw [Set.compl_union]; exact U.inter_sets hs ht,
      Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional unfolding of `ultrafilterDualIdeal`. -/
theorem ultrafilterDualIdeal_def (U : Ultrafilter ι) :
    (ultrafilterDualIdeal U : Set (Set ι)) = {s : Set ι | sᶜ ∈ U} := by
  ext s; rfl

/-- Membership characterization of `ultrafilterDualIdeal`. -/
@[simp, grind =]
theorem mem_ultrafilterDualIdeal_iff {U : Ultrafilter ι} {s : Set ι} :
    s ∈ ultrafilterDualIdeal U ↔ sᶜ ∈ U :=
  Iff.rfl

/-- A set belongs to the dual ideal of an ultrafilter `U` iff it does not belong to `U`. -/
theorem mem_ultrafilterDualIdeal_iff_notMem {U : Ultrafilter ι} {s : Set ι} :
    s ∈ ultrafilterDualIdeal U ↔ s ∉ U := by
  rw [mem_ultrafilterDualIdeal_iff, ← Ultrafilter.compl_notMem_iff, compl_compl]

/-- The dual ideal of any ultrafilter is proper. -/
theorem isProper_ultrafilterDualIdeal (U : Ultrafilter ι) :
    (ultrafilterDualIdeal U).IsProper :=
  Order.Ideal.isProper_iff_top_notMem.mpr fun htop ↦ U.empty_notMem <| by
    simpa only [Set.top_eq_univ, Set.compl_univ] using mem_ultrafilterDualIdeal_iff.mp htop

private lemma isMaximal_mem_or_compl_mem {J : Order.Ideal (Set ι)} (hJ : J.IsMaximal)
    (s : Set ι) : s ∈ J ∨ sᶜ ∈ J := by
  by_cases hs : s ∈ J
  · exact Or.inl hs
  have huniv : (Set.univ : Set ι) ∈ J ⊔ Order.Ideal.principal s := by
    rw [← SetLike.mem_coe, hJ.maximal_proper (Order.Ideal.lt_sup_principal_of_notMem hs)]
    exact Set.mem_univ _
  obtain ⟨a, ha, b, hb, hsub⟩ := Order.Ideal.mem_sup.mp huniv
  rw [Order.Ideal.mem_principal] at hb
  exact Or.inr <| J.lower (fun i hi ↦ (hsub (Set.mem_univ i)).resolve_right (hi <| hb ·)) ha

/-- The dual ideal of any ultrafilter is a maximal ideal on `Set ι`. -/
theorem isMaximal_ultrafilterDualIdeal (U : Ultrafilter ι) :
    (ultrafilterDualIdeal U).IsMaximal := by
  have := isProper_ultrafilterDualIdeal U
  refine ⟨fun K hlt ↦ Set.eq_univ_iff_forall.mpr fun t ↦ ?_⟩
  have hstrict : ∃ s : Set ι, s ∈ K ∧ s ∉ ultrafilterDualIdeal U := by
    by_contra! hall; exact hlt.ne (le_antisymm hlt.le fun s hs ↦ hall s hs)
  obtain ⟨s, hsK, hsNot⟩ := hstrict
  have hcompl : sᶜ ∈ ultrafilterDualIdeal U := by
    rw [mem_ultrafilterDualIdeal_iff, compl_compl]
    exact mem_ultrafilterDualIdeal_iff_notMem.not_left.mp hsNot
  have huniv : (Set.univ : Set ι) ∈ K := by
    simpa only [Set.union_compl_self] using K.sup_mem hsK (hlt.le hcompl)
  exact K.lower (Set.subset_univ t) huniv

/-- The dual ultrafilter associated to a maximal ideal `J` on `Set ι`. -/
def ultrafilterOfMaximalIdeal (J : Order.Ideal (Set ι)) (hJ : J.IsMaximal) : Ultrafilter ι :=
  Ultrafilter.ofComplNotMemIff
    { sets := {s : Set ι | sᶜ ∈ J}
      univ_sets := by change (Set.univ : Set ι)ᶜ ∈ J; rw [Set.compl_univ]; exact J.bot_mem
      sets_of_superset := fun {s t} hs hst ↦ J.lower (Set.compl_subset_compl.mpr hst) hs
      inter_sets := fun {s t} hs ht ↦ by
        change (s ∩ t)ᶜ ∈ J; rw [Set.compl_inter]; exact J.sup_mem hs ht }
    (fun s ↦ by
      change (sᶜᶜ ∉ J) ↔ sᶜ ∈ J; rw [compl_compl]
      refine ⟨fun hn ↦ (isMaximal_mem_or_compl_mem hJ s).resolve_left hn, fun hc hs ↦ ?_⟩
      have huniv : (Set.univ : Set ι) ∈ J := by
        simpa only [Set.union_compl_self] using J.sup_mem hs hc
      exact hJ.toIsProper.top_notMem huniv)

/-- Membership characterization of `ultrafilterOfMaximalIdeal`. -/
@[simp, grind =]
theorem mem_ultrafilterOfMaximalIdeal_iff {J : Order.Ideal (Set ι)} (hJ : J.IsMaximal)
    {s : Set ι} : s ∈ ultrafilterOfMaximalIdeal J hJ ↔ sᶜ ∈ J :=
  Iff.rfl

/-- Passing from a maximal ideal to its dual ultrafilter and back recovers the ideal. -/
theorem ultrafilterDualIdeal_ultrafilterOfMaximalIdeal (J : Order.Ideal (Set ι))
    (hJ : J.IsMaximal) :
    ultrafilterDualIdeal (ultrafilterOfMaximalIdeal J hJ) = J := by
  ext s; change sᶜᶜ ∈ J ↔ s ∈ J; rw [compl_compl]

/-- Passing from an ultrafilter to its dual maximal ideal and back recovers the ultrafilter. -/
theorem ultrafilterOfMaximalIdeal_ultrafilterDualIdeal (U : Ultrafilter ι) :
    ultrafilterOfMaximalIdeal (ultrafilterDualIdeal U) (isMaximal_ultrafilterDualIdeal U) = U := by
  apply Ultrafilter.ext; intro s; change sᶜᶜ ∈ U ↔ s ∈ U; rw [compl_compl]

end UltrafilterDuality

/-! ### Progressive regular families and ultrafilter true cofinality -/

section ProgressiveAndTcf

variable {ι : Type u}

/-- A family `a : ι → Cardinal.{u}` is a *progressive family of regular cardinals* if every
`a i` is a regular cardinal strictly exceeding the index cardinality `#ι`. -/
def IsProgressiveRegularFamily (a : ι → Cardinal.{u}) : Prop :=
  ∀ i : ι, (a i).IsRegular ∧ #ι < a i

/-- Definitional unfolding of `IsProgressiveRegularFamily`. -/
theorem isProgressiveRegularFamily_def (a : ι → Cardinal.{u}) :
    IsProgressiveRegularFamily a = ∀ i : ι, (a i).IsRegular ∧ #ι < a i :=
  propext Iff.rfl

/-- Characterization of `IsProgressiveRegularFamily`. -/
@[simp, grind =]
theorem isProgressiveRegularFamily_iff {a : ι → Cardinal.{u}} :
    IsProgressiveRegularFamily a ↔ ∀ i : ι, (a i).IsRegular ∧ #ι < a i :=
  Iff.rfl

/-- Every cardinal in a progressive regular family is regular. -/
theorem IsProgressiveRegularFamily.isRegular {a : ι → Cardinal.{u}}
    (ha : IsProgressiveRegularFamily a) (i : ι) : (a i).IsRegular :=
  (ha i).1

/-- Every cardinal in a progressive regular family strictly exceeds `#ι`. -/
theorem IsProgressiveRegularFamily.card_lt {a : ι → Cardinal.{u}}
    (ha : IsProgressiveRegularFamily a) (i : ι) : #ι < a i :=
  (ha i).2

/-- Every cardinal in a progressive regular family is strictly positive. -/
theorem IsProgressiveRegularFamily.pos {a : ι → Cardinal.{u}}
    (ha : IsProgressiveRegularFamily a) (i : ι) : 0 < a i :=
  (ha.isRegular i).pos

/-- True cofinality of `∏ i, (a i).ord.ToType` modulo an ultrafilter `U`, expressed via the dual
maximal ideal `ultrafilterDualIdeal U`. -/
def HasUltrafilterTrueCofinality (a : ι → Cardinal.{u}) (U : Ultrafilter ι)
    (μ : Cardinal.{u}) : Prop :=
  Cardinal.IsTrueCofinality (ultrafilterDualIdeal U) (fun i ↦ (a i).ord.ToType) μ

/-- Definitional unfolding of `HasUltrafilterTrueCofinality`. -/
theorem hasUltrafilterTrueCofinality_def (a : ι → Cardinal.{u}) (U : Ultrafilter ι)
    (μ : Cardinal.{u}) :
    HasUltrafilterTrueCofinality a U μ =
      Cardinal.IsTrueCofinality (ultrafilterDualIdeal U) (fun i ↦ (a i).ord.ToType) μ :=
  propext Iff.rfl

/-- Characterization of `HasUltrafilterTrueCofinality`. -/
@[simp, grind =]
theorem hasUltrafilterTrueCofinality_iff {a : ι → Cardinal.{u}} {U : Ultrafilter ι}
    {μ : Cardinal.{u}} :
    HasUltrafilterTrueCofinality a U μ ↔
      Cardinal.IsTrueCofinality (ultrafilterDualIdeal U) (fun i ↦ (a i).ord.ToType) μ :=
  Iff.rfl

/-- Any ultrafilter true cofinality is a regular cardinal. -/
theorem HasUltrafilterTrueCofinality.isRegular {a : ι → Cardinal.{u}} {U : Ultrafilter ι}
    {μ : Cardinal.{u}} (h : HasUltrafilterTrueCofinality a U μ) : μ.IsRegular :=
  h.2.1

/-- Uniqueness of true cofinality modulo a fixed ultrafilter `U`. -/
theorem HasUltrafilterTrueCofinality.unique {a : ι → Cardinal.{u}} {U : Ultrafilter ι}
    {μ₁ μ₂ : Cardinal.{u}} (h₁ : HasUltrafilterTrueCofinality a U μ₁)
    (h₂ : HasUltrafilterTrueCofinality a U μ₂) : μ₁ = μ₂ :=
  Cardinal.IsTrueCofinality.eq h₁ h₂

private lemma idealLt_ultrafilterDualIdeal_iff {α : ι → Type*} [∀ i, LT (α i)]
    {U : Ultrafilter ι} {f g : ∀ i, α i} :
    (ultrafilterDualIdeal U).IdealLt f g ↔ {i : ι | f i < g i} ∈ U := by
  rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff]
  rw [show {i : ι | ¬ f i < g i}ᶜ = {i : ι | f i < g i} by
    ext i; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]]

private lemma noMaxOrder_toType_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    NoMaxOrder κ.ord.ToType := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
  exact (Cardinal.isSuccLimit_ord hκ.aleph0_le).isSuccPrelimit

private lemma nonempty_toType_of_pos {κ : Cardinal.{u}} (hκ : 0 < κ) :
    Nonempty κ.ord.ToType :=
  ⟨Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr hκ⟩⟩

private lemma exists_gt_range_of_lt_cof {Q β : Type u} [LinearOrder Q]
    (f : β → Q) (hcard : #(Set.range f) < Order.cof Q) : ∃ u : Q, ∀ b : β, f b < u := by
  have hnc : ¬ IsCofinal (Set.range f) := fun hc ↦ hcard.not_ge (Order.cof_le hc)
  rw [IsCofinal, not_forall] at hnc
  obtain ⟨u, hu⟩ := hnc
  exact ⟨u, fun b ↦ lt_of_not_ge fun hle ↦ hu ⟨f b, Set.mem_range_self b, hle⟩⟩

private lemma exists_strictMono_cofinal_regular_linear {Q : Type u}
    [LinearOrder Q] [Nonempty Q] [NoMaxOrder Q] :
    ∃ (κ : Cardinal.{u}) (q : κ.ord.ToType → Q),
      κ.IsRegular ∧ StrictMono q ∧ IsCofinal (Set.range q) := by
  let κ := Order.cof Q
  obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq Q
  obtain ⟨e⟩ := Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType, hScard] : #κ.ord.ToType = #S)
  let bound : ∀ x : κ.ord.ToType, (Set.Iio x → Q) → Prop := fun x f ↦
    #(Set.range f) < Order.cof Q
  have hbound : ∀ (x : κ.ord.ToType) (f : Set.Iio x → Q), bound x f := fun x f ↦
    Cardinal.mk_range_le.trans_lt <| (Cardinal.mk_Iio_lt x (by
      rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq (Cardinal.mk_ord_toType κ)
  let step : ∀ x : κ.ord.ToType, (∀ y < x, Q) → Q := fun x ih ↦
    let hex := exists_gt_range_of_lt_cof (fun y : Set.Iio x ↦ ih y.val y.property) (hbound x _)
    Classical.choose (exists_gt (max (Classical.choose hex) (e x).val))
  let q : κ.ord.ToType → Q := WellFounded.fix wellFounded_lt step
  have hq_spec : ∀ x : κ.ord.ToType, (∀ y < x, q y < q x) ∧ (e x).val < q x := fun x ↦ by
    have hfix : q x = step x (fun y _ ↦ q y) := WellFounded.fix_eq wellFounded_lt step x
    have hex := exists_gt_range_of_lt_cof (fun y : Set.Iio x ↦ q y.val) (hbound x _)
    have hgt := Classical.choose_spec (exists_gt (max (Classical.choose hex) (e x).val))
    rw [show Classical.choose (exists_gt (max (Classical.choose hex) (e x).val)) =
        step x (fun y _ ↦ q y) from rfl, ← hfix] at hgt
    exact ⟨fun y hyx ↦ (Classical.choose_spec hex ⟨y, hyx⟩).trans
      ((le_max_left _ _).trans_lt hgt), (le_max_right _ _).trans_lt hgt⟩
  have hq_mono : StrictMono q := fun _ _ h ↦ (hq_spec _).1 _ h
  have hq_cof : IsCofinal (Set.range q) := fun z ↦ by
    obtain ⟨s, hs, hzs⟩ := hScof z
    let x := e.symm ⟨s, hs⟩
    have hxs : (e x).val = s := by simp [x]
    exact ⟨q x, Set.mem_range_self x, hzs.trans (hxs ▸ (hq_spec x).2.le)⟩
  have hκ_reg : κ.IsRegular := ⟨Order.aleph0_le_cof, by
    have hc := Order.cof_congr_of_strictMono hq_mono hq_cof
    rw [Ordinal.cof_toType] at hc; exact hc.ge⟩
  exact ⟨κ, q, hκ_reg, hq_mono, hq_cof⟩

private noncomputable def idealQuotRel {α : ι → Type u} [∀ i, LinearOrder (α i)]
    (J : Order.Ideal (Set ι)) : Setoid (∀ i, α i) where
  r f g := J.IdealLe f g ∧ J.IdealLe g f
  iseqv :=
    ⟨fun f ↦ ⟨J.idealLe_refl f, J.idealLe_refl f⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
     fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨h1.trans h3, h4.trans h2⟩⟩

private lemma exists_isTrueCofinality_of_isMaximal_ideal {α : ι → Type u}
    [∀ i, LinearOrder (α i)] [∀ i, NoMaxOrder (α i)] [∀ i, Nonempty (α i)]
    {J : Order.Ideal (Set ι)} (hJ : J.IsMaximal) :
    ∃ μ : Cardinal.{u}, Cardinal.IsTrueCofinality J α μ := by
  classical
  let rel := idealQuotRel (α := α) J
  let Q := Quotient rel
  let leQ : Q → Q → Prop := Quotient.lift₂ (fun x y ↦ J.IdealLe x y)
    fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ propext ⟨fun h ↦ h2.trans (h.trans h3),
      fun h ↦ h1.trans (h.trans h4)⟩
  let poQ : PartialOrder Q :=
    { le := leQ
      le_refl := fun q ↦ Quotient.inductionOn q fun f ↦ J.idealLe_refl f
      le_trans := fun q₁ q₂ q₃ ↦ Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ h1 h2 ↦ h1.trans h2
      le_antisymm := fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ h1 h2 ↦
        Quotient.sound ⟨h1, h2⟩ }
  let linQ : LinearOrder Q :=
    { poQ with
      le_total := fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun f g ↦
        (hJ.idealLe_or_idealLt f g).elim Or.inl (Or.inr ·.idealLe)
      toDecidableLE := Classical.decRel _ }
  let hneQ : Nonempty Q := ⟨Quotient.mk rel (fun i ↦ Classical.arbitrary (α i))⟩
  let hnomaxQ : NoMaxOrder Q := ⟨fun q ↦ Quotient.inductionOn q fun f ↦ by
    choose g hg using fun i ↦ exists_gt (f i)
    have hlt : J.IdealLt f g := J.idealLt_of_lt hg
    exact ⟨Quotient.mk rel g, hlt.idealLe, hlt.not_idealLe hJ.toIsProper⟩⟩
  obtain ⟨μ, q, hμ_reg, hq_mono, hq_cof⟩ :=
    @exists_strictMono_cofinal_regular_linear Q linQ hneQ hnomaxQ
  let f : μ.ord.ToType → ∀ i, α i := fun x ↦ Quotient.out (q x)
  have hf_inc : ∀ ⦃x y : μ.ord.ToType⦄, x < y → J.IdealLt (f x) (f y) := fun x y hxy ↦
    (hJ.idealLe_or_idealLt (f y) (f x)).resolve_left fun hle ↦
      (@not_le_of_gt Q linQ.toPreorder _ _ (hq_mono hxy)) <| by
        change leQ (q y) (q x); rwa [← Quotient.out_eq (q y), ← Quotient.out_eq (q x)]
  have hf_cof : ∀ g : ∀ i, α i, ∃ x : μ.ord.ToType, J.IdealLt g (f x) := fun g ↦ by
    obtain ⟨z, ⟨x, rfl⟩, hzx⟩ := hq_cof (Quotient.mk rel g)
    have := noMaxOrder_toType_of_isRegular hμ_reg
    obtain ⟨y, hxy⟩ := exists_gt x
    have hqy : @LT.lt Q linQ.toLT (Quotient.mk rel g) (q y) :=
      @lt_of_le_of_lt Q linQ.toPreorder _ _ _ hzx (hq_mono hxy)
    refine ⟨y, (hJ.idealLe_or_idealLt (f y) g).resolve_left fun hle ↦
      (@not_le_of_gt Q linQ.toPreorder _ _ hqy) ?_⟩
    change leQ (q y) (Quotient.mk rel g); rwa [← Quotient.out_eq (q y)]
  exact ⟨μ, hJ.toIsProper, hμ_reg, f, hf_inc, hf_cof⟩

/-- For any family of regular cardinals `a` and any ultrafilter `U` on `ι`, the reduced product
`∏ i, (a i).ord.ToType` modulo `U` admits a true cofinality. -/
theorem exists_hasUltrafilterTrueCofinality {a : ι → Cardinal.{u}}
    (ha : ∀ i : ι, (a i).IsRegular) (U : Ultrafilter ι) :
    ∃ μ : Cardinal.{u}, HasUltrafilterTrueCofinality a U μ := by
  have : ∀ i : ι, NoMaxOrder (a i).ord.ToType := fun i ↦ noMaxOrder_toType_of_isRegular (ha i)
  have : ∀ i : ι, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType_of_pos (ha i).pos
  exact exists_isTrueCofinality_of_isMaximal_ideal (isMaximal_ultrafilterDualIdeal U)

/-- Existence and uniqueness of the ultrafilter true cofinality for any family of regular
cardinals. -/
theorem existsUnique_hasUltrafilterTrueCofinality {a : ι → Cardinal.{u}}
    (ha : ∀ i : ι, (a i).IsRegular) (U : Ultrafilter ι) :
    ∃! μ : Cardinal.{u}, HasUltrafilterTrueCofinality a U μ := by
  obtain ⟨μ, hμ⟩ := exists_hasUltrafilterTrueCofinality ha U
  exact ⟨μ, hμ, fun _ hν ↦ hν.unique hμ⟩

/-- Modulo the principal ultrafilter at `i₀`, the true cofinality of `∏ i, (a i).ord.ToType` is
`a i₀` itself whenever every `a i` is positive and `a i₀` is regular. -/
theorem hasUltrafilterTrueCofinality_pure {a : ι → Cardinal.{u}}
    (hpos : ∀ i : ι, 0 < a i) {i₀ : ι} (hreg : (a i₀).IsRegular) :
    HasUltrafilterTrueCofinality a (pure i₀) (a i₀) := by
  classical
  refine ⟨isProper_ultrafilterDualIdeal (pure i₀), hreg, ?_⟩
  let f : (a i₀).ord.ToType → ∀ i : ι, (a i).ord.ToType := fun x i ↦
    if h : i = i₀ then h ▸ x else Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (hpos i)⟩
  refine ⟨f, fun x y hxy ↦ ?_, fun g ↦ ?_⟩
  · rw [idealLt_ultrafilterDualIdeal_iff]; change f x i₀ < f y i₀
    simpa only [f, ↓reduceDIte] using hxy
  · have : NoMaxOrder (a i₀).ord.ToType := noMaxOrder_toType_of_isRegular hreg
    obtain ⟨y, hy⟩ := exists_gt (g i₀)
    refine ⟨y, ?_⟩
    rw [idealLt_ultrafilterDualIdeal_iff]; change g i₀ < f y i₀
    simpa only [f, ↓reduceDIte] using hy

end ProgressiveAndTcf

/-! ### The PCF set and Shelah's ideals `J_{<λ}` and `J_{≤λ}` -/

section PcfSetAndIdeals

variable {ι : Type u}

/-- The PCF set $\mathrm{pcf}(a)$ of a cardinal family `a : ι → Cardinal.{u}`: the set of all
cardinals arising as true cofinality of $\prod_{i \in \iota} a_i$ modulo some ultrafilter on `ι`.
-/
def pcfSet (a : ι → Cardinal.{u}) : Set Cardinal.{u} :=
  {μ : Cardinal.{u} | ∃ U : Ultrafilter ι, HasUltrafilterTrueCofinality a U μ}

/-- Definitional unfolding of `pcfSet`. -/
theorem pcfSet_def (a : ι → Cardinal.{u}) :
    pcfSet a = {μ : Cardinal.{u} | ∃ U : Ultrafilter ι, HasUltrafilterTrueCofinality a U μ} := by
  ext μ
  rfl

/-- Membership characterization of `pcfSet`. -/
@[simp, grind =]
theorem mem_pcfSet_iff {a : ι → Cardinal.{u}} {μ : Cardinal.{u}} :
    μ ∈ pcfSet a ↔ ∃ U : Ultrafilter ι, HasUltrafilterTrueCofinality a U μ :=
  Iff.rfl

/-- Equivalence between the ultrafilter definition of `pcfSet` and the maximal-ideal definition via
`Order.Ideal.IsMaximal`. -/
theorem mem_pcfSet_iff_exists_isMaximal {a : ι → Cardinal.{u}} {μ : Cardinal.{u}} :
    μ ∈ pcfSet a ↔
      ∃ J : Order.Ideal (Set ι), J.IsMaximal ∧
        Cardinal.IsTrueCofinality J (fun i ↦ (a i).ord.ToType) μ := by
  constructor
  · rintro ⟨U, hU⟩
    exact ⟨ultrafilterDualIdeal U, isMaximal_ultrafilterDualIdeal U, hU⟩
  · rintro ⟨J, hJ, htcf⟩
    refine ⟨ultrafilterOfMaximalIdeal J hJ, ?_⟩
    rw [hasUltrafilterTrueCofinality_iff, ultrafilterDualIdeal_ultrafilterOfMaximalIdeal J hJ]
    exact htcf

/-- Every element of `pcfSet a` is a regular cardinal. -/
theorem isRegular_of_mem_pcfSet {a : ι → Cardinal.{u}} {μ : Cardinal.{u}}
    (hμ : μ ∈ pcfSet a) : μ.IsRegular :=
  hμ.choose_spec.isRegular

/-- For any progressive regular family `a` and any `μ ∈ pcfSet a`, `#ι < μ`. -/
theorem IsProgressiveRegularFamily.card_lt_of_mem_pcfSet {a : ι → Cardinal.{u}}
    (ha : IsProgressiveRegularFamily a) {μ : Cardinal.{u}} (hμ : μ ∈ pcfSet a) : #ι < μ := by
  obtain ⟨U, hprop, _, f, _, hf_cof⟩ := hμ
  by_contra! hle
  have hg : ∀ i : ι, ∃ u : (a i).ord.ToType, ∀ x : μ.ord.ToType, f x i < u := fun i ↦ by
    refine exists_gt_range_of_lt_cof (fun x : μ.ord.ToType ↦ f x i) ?_
    rw [Ordinal.cof_toType, (ha.isRegular i).cof_ord]
    exact Cardinal.mk_range_le.trans_lt
      (by simpa only [Cardinal.mk_ord_toType] using hle.trans_lt (ha.card_lt i))
  choose g hg using hg
  obtain ⟨x, hx⟩ := hf_cof g
  exact ((Order.Ideal.idealLt_of_lt _ (fun i ↦ hg i x)).trans hx).irrefl hprop (f x)

/-- Every regular coordinate `a i` (in a positive family) belongs to `pcfSet a`. -/
theorem apply_mem_pcfSet {a : ι → Cardinal.{u}} (hpos : ∀ i : ι, 0 < a i) {i₀ : ι}
    (hreg : (a i₀).IsRegular) : a i₀ ∈ pcfSet a :=
  ⟨pure i₀, hasUltrafilterTrueCofinality_pure hpos hreg⟩

/-- For any family of regular cardinals, `Set.range a ⊆ pcfSet a`. -/
theorem range_subset_pcfSet {a : ι → Cardinal.{u}} (ha : ∀ i : ι, (a i).IsRegular) :
    Set.range a ⊆ pcfSet a := by
  rintro _ ⟨i, rfl⟩
  exact apply_mem_pcfSet (fun j ↦ (ha j).pos) (ha i)

/-- The localized PCF set $\mathrm{pcf}(a \upharpoonright B)$ for a subset `B : Set ι`: true
cofinalities witnessed by ultrafilters concentrating on `B`. -/
def pcfSetOn (a : ι → Cardinal.{u}) (B : Set ι) : Set Cardinal.{u} :=
  {μ : Cardinal.{u} | ∃ U : Ultrafilter ι, B ∈ U ∧ HasUltrafilterTrueCofinality a U μ}

/-- Definitional unfolding of `pcfSetOn`. -/
theorem pcfSetOn_def (a : ι → Cardinal.{u}) (B : Set ι) :
    pcfSetOn a B =
      {μ : Cardinal.{u} | ∃ U : Ultrafilter ι, B ∈ U ∧ HasUltrafilterTrueCofinality a U μ} := by
  ext μ; rfl

/-- Membership characterization of `pcfSetOn`. -/
@[simp, grind =]
theorem mem_pcfSetOn_iff {a : ι → Cardinal.{u}} {B : Set ι} {μ : Cardinal.{u}} :
    μ ∈ pcfSetOn a B ↔ ∃ U : Ultrafilter ι, B ∈ U ∧ HasUltrafilterTrueCofinality a U μ :=
  Iff.rfl

/-- Localizing `pcfSetOn` to `Set.univ` recovers `pcfSet`. -/
@[simp]
theorem pcfSetOn_univ (a : ι → Cardinal.{u}) : pcfSetOn a Set.univ = pcfSet a := by
  ext μ; exact ⟨fun ⟨U, _, hU⟩ ↦ ⟨U, hU⟩, fun ⟨U, hU⟩ ↦ ⟨U, U.univ_sets, hU⟩⟩

/-- Localizing `pcfSetOn` to the empty set yields the empty set. -/
@[simp]
theorem pcfSetOn_empty (a : ι → Cardinal.{u}) : pcfSetOn a ∅ = ∅ := by
  ext μ
  simp only [mem_pcfSetOn_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun U hU ↦ False.elim (U.empty_notMem hU)

/-- Monotonicity of `pcfSetOn` under set inclusion. -/
theorem pcfSetOn_mono {a : ι → Cardinal.{u}} {B C : Set ι} (hBC : B ⊆ C) :
    pcfSetOn a B ⊆ pcfSetOn a C := fun _ ⟨U, hB, hU⟩ ↦ ⟨U, U.sets_of_superset hB hBC, hU⟩

/-- Finite union additivity: $\mathrm{pcf}(B \cup C) = \mathrm{pcf}(B) \cup \mathrm{pcf}(C)$. -/
theorem pcfSetOn_union (a : ι → Cardinal.{u}) (B C : Set ι) :
    pcfSetOn a (B ∪ C) = pcfSetOn a B ∪ pcfSetOn a C := by
  ext μ
  simp only [mem_pcfSetOn_iff, Set.mem_union, Ultrafilter.union_mem_iff]
  exact ⟨fun ⟨U, h, hU⟩ ↦ h.elim (fun hB ↦ Or.inl ⟨U, hB, hU⟩) (fun hC ↦ Or.inr ⟨U, hC, hU⟩),
    fun h ↦ h.elim (fun ⟨U, hB, hU⟩ ↦ ⟨U, Or.inl hB, hU⟩) (fun ⟨U, hC, hU⟩ ↦ ⟨U, Or.inr hC, hU⟩)⟩

/-- Finite indexed union additivity of `pcfSetOn` over a `Finset`. -/
theorem pcfSetOn_biUnion_finset {κ : Type*} (a : ι → Cardinal.{u}) (S : Finset κ)
    (B : κ → Set ι) :
    pcfSetOn a (⋃ k ∈ S, B k) = ⋃ k ∈ S, pcfSetOn a (B k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, pcfSetOn_empty]
  | insert k s _ ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, pcfSetOn_union, ih]

/-- Shelah's strict PCF ideal $J_{<\lambda}[a]$: all subsets `B ⊆ ι` whose ultrafilter true
cofinalities are strictly below `lam`. -/
def pcfLtIdeal (a : ι → Cardinal.{u}) (lam : Cardinal.{u}) : Order.Ideal (Set ι) where
  carrier := {B : Set ι | ∀ U : Ultrafilter ι, B ∈ U →
    ∀ μ : Cardinal.{u}, HasUltrafilterTrueCofinality a U μ → μ < lam}
  lower' := fun {_ _} hsub hC U hBU μ hU ↦ hC U (U.sets_of_superset hBU hsub) μ hU
  nonempty' := ⟨∅, fun U hU ↦ False.elim (U.empty_notMem hU)⟩
  directed' := fun B hB C hC ↦
    ⟨B ∪ C, fun U hBC μ hU ↦ (Ultrafilter.union_mem_iff.mp hBC).elim
      (fun hBU ↦ hB U hBU μ hU) (fun hCU ↦ hC U hCU μ hU),
      Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional unfolding of `pcfLtIdeal`. -/
theorem pcfLtIdeal_def (a : ι → Cardinal.{u}) (lam : Cardinal.{u}) :
    (pcfLtIdeal a lam : Set (Set ι)) =
      {B : Set ι | ∀ U : Ultrafilter ι, B ∈ U →
        ∀ μ : Cardinal.{u}, HasUltrafilterTrueCofinality a U μ → μ < lam} := by
  ext B; rfl

/-- Membership characterization of `pcfLtIdeal`. -/
@[simp, grind =]
theorem mem_pcfLtIdeal_iff {a : ι → Cardinal.{u}} {lam : Cardinal.{u}} {B : Set ι} :
    B ∈ pcfLtIdeal a lam ↔
      ∀ U : Ultrafilter ι, B ∈ U →
        ∀ μ : Cardinal.{u}, HasUltrafilterTrueCofinality a U μ → μ < lam :=
  Iff.rfl

/-- Characterization of `pcfLtIdeal` in terms of `pcfSetOn`. -/
theorem mem_pcfLtIdeal_iff_pcfSetOn {a : ι → Cardinal.{u}} {lam : Cardinal.{u}} {B : Set ι} :
    B ∈ pcfLtIdeal a lam ↔ ∀ μ ∈ pcfSetOn a B, μ < lam :=
  ⟨fun hB μ ⟨U, hBU, hU⟩ ↦ hB U hBU μ hU, fun h U hBU μ hU ↦ h μ ⟨U, hBU, hU⟩⟩

/-- Monotonicity of `pcfLtIdeal` in the threshold cardinal `lam`. -/
theorem pcfLtIdeal_mono {a : ι → Cardinal.{u}} {lam₁ lam₂ : Cardinal.{u}}
    (hle : lam₁ ≤ lam₂) : pcfLtIdeal a lam₁ ≤ pcfLtIdeal a lam₂ :=
  fun _ hB U hBU μ hU ↦ (hB U hBU μ hU).trans_le hle

/-- Shelah's weak PCF ideal $J_{\le\lambda}[a]$: all subsets `B ⊆ ι` whose ultrafilter true
cofinalities are at most `lam`. -/
def pcfLeIdeal (a : ι → Cardinal.{u}) (lam : Cardinal.{u}) : Order.Ideal (Set ι) where
  carrier := {B : Set ι | ∀ U : Ultrafilter ι, B ∈ U →
    ∀ μ : Cardinal.{u}, HasUltrafilterTrueCofinality a U μ → μ ≤ lam}
  lower' := fun {_ _} hsub hC U hBU μ hU ↦ hC U (U.sets_of_superset hBU hsub) μ hU
  nonempty' := ⟨∅, fun U hU ↦ False.elim (U.empty_notMem hU)⟩
  directed' := fun B hB C hC ↦
    ⟨B ∪ C, fun U hBC μ hU ↦ (Ultrafilter.union_mem_iff.mp hBC).elim
      (fun hBU ↦ hB U hBU μ hU) (fun hCU ↦ hC U hCU μ hU),
      Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional unfolding of `pcfLeIdeal`. -/
theorem pcfLeIdeal_def (a : ι → Cardinal.{u}) (lam : Cardinal.{u}) :
    (pcfLeIdeal a lam : Set (Set ι)) =
      {B : Set ι | ∀ U : Ultrafilter ι, B ∈ U →
        ∀ μ : Cardinal.{u}, HasUltrafilterTrueCofinality a U μ → μ ≤ lam} := by
  ext B; rfl

/-- Membership characterization of `pcfLeIdeal`. -/
@[simp, grind =]
theorem mem_pcfLeIdeal_iff {a : ι → Cardinal.{u}} {lam : Cardinal.{u}} {B : Set ι} :
    B ∈ pcfLeIdeal a lam ↔
      ∀ U : Ultrafilter ι, B ∈ U →
        ∀ μ : Cardinal.{u}, HasUltrafilterTrueCofinality a U μ → μ ≤ lam :=
  Iff.rfl

/-- Characterization of `pcfLeIdeal` in terms of `pcfSetOn`. -/
theorem mem_pcfLeIdeal_iff_pcfSetOn {a : ι → Cardinal.{u}} {lam : Cardinal.{u}} {B : Set ι} :
    B ∈ pcfLeIdeal a lam ↔ ∀ μ ∈ pcfSetOn a B, μ ≤ lam :=
  ⟨fun hB μ ⟨U, hBU, hU⟩ ↦ hB U hBU μ hU, fun h U hBU μ hU ↦ h μ ⟨U, hBU, hU⟩⟩

/-- Monotonicity of `pcfLeIdeal` in the threshold cardinal `lam`. -/
theorem pcfLeIdeal_mono {a : ι → Cardinal.{u}} {lam₁ lam₂ : Cardinal.{u}}
    (hle : lam₁ ≤ lam₂) : pcfLeIdeal a lam₁ ≤ pcfLeIdeal a lam₂ :=
  fun _ hB U hBU μ hU ↦ (hB U hBU μ hU).trans hle

/-- Inclusion $J_{<\lambda}[a] \subseteq J_{\le\lambda}[a]$. -/
theorem pcfLtIdeal_le_pcfLeIdeal (a : ι → Cardinal.{u}) (lam : Cardinal.{u}) :
    pcfLtIdeal a lam ≤ pcfLeIdeal a lam :=
  fun _ hB U hBU μ hU ↦ (hB U hBU μ hU).le

/-- Strict-threshold inclusion $J_{\le\lambda_1}[a] \subseteq J_{<\lambda_2}[a]$ for
$\lambda_1 < \lambda_2$. -/
theorem pcfLeIdeal_le_pcfLtIdeal_of_lt {a : ι → Cardinal.{u}} {lam₁ lam₂ : Cardinal.{u}}
    (hlt : lam₁ < lam₂) : pcfLeIdeal a lam₁ ≤ pcfLtIdeal a lam₂ :=
  fun _ hB U hBU μ hU ↦ (hB U hBU μ hU).trans_lt hlt

/-- Identity $J_{\le\lambda}[a] = J_{<\lambda^+}[a]$. -/
theorem pcfLeIdeal_eq_pcfLtIdeal_succ (a : ι → Cardinal.{u}) (lam : Cardinal.{u}) :
    pcfLeIdeal a lam = pcfLtIdeal a (Order.succ lam) := by
  ext B
  exact ⟨fun hB U hBU μ hU ↦ Order.lt_succ_iff.mpr (hB U hBU μ hU),
    fun hB U hBU μ hU ↦ Order.lt_succ_iff.mp (hB U hBU μ hU)⟩

/-- If `B ∈ pcfLeIdeal a lam` and `B ∉ pcfLtIdeal a lam`, then `lam` is the greatest element of
`pcfSetOn a B`. -/
theorem isGreatest_pcfSetOn_of_mem_pcfLeIdeal_notMem_pcfLtIdeal {a : ι → Cardinal.{u}}
    {lam : Cardinal.{u}} {B : Set ι} (hle : B ∈ pcfLeIdeal a lam)
    (hnot : B ∉ pcfLtIdeal a lam) : IsGreatest (pcfSetOn a B) lam := by
  obtain ⟨μ, hμB, hlam_le⟩ := by
    simpa only [mem_pcfLtIdeal_iff_pcfSetOn, not_forall, not_lt] using hnot
  have heq : μ = lam := le_antisymm ((mem_pcfLeIdeal_iff_pcfSetOn.mp hle) μ hμB) hlam_le
  exact ⟨heq ▸ hμB, fun ν hν ↦ (mem_pcfLeIdeal_iff_pcfSetOn.mp hle) ν hν⟩

end PcfSetAndIdeals

/-! ### Exact upper bounds modulo an ideal and bridge to true cofinality -/

section ExactUpperBound

variable {ι : Type*}

/-- Equality of functions modulo an ideal `J`: the disagreement locus lies in `J`. -/
def IdealEq {α : Type*} (J : Order.Ideal (Set ι)) (g₁ g₂ : ι → α) : Prop :=
  {i : ι | g₁ i ≠ g₂ i} ∈ J

/-- Definitional unfolding of `IdealEq`. -/
theorem idealEq_def {α : Type*} (J : Order.Ideal (Set ι)) (g₁ g₂ : ι → α) :
    IdealEq J g₁ g₂ = ({i : ι | g₁ i ≠ g₂ i} ∈ J) :=
  propext Iff.rfl

/-- Membership characterization of `IdealEq`. -/
@[simp, grind =]
theorem idealEq_iff {α : Type*} {J : Order.Ideal (Set ι)} {g₁ g₂ : ι → α} :
    IdealEq J g₁ g₂ ↔ {i : ι | g₁ i ≠ g₂ i} ∈ J :=
  Iff.rfl

/-- Reflexivity of `IdealEq`. -/
theorem idealEq_refl {α : Type*} (J : Order.Ideal (Set ι)) (g : ι → α) : IdealEq J g g := by
  rw [idealEq_iff, show {i : ι | g i ≠ g i} = ∅ from Set.eq_empty_of_forall_notMem fun _ h ↦ h rfl]
  exact J.bot_mem

/-- Symmetry of `IdealEq`. -/
theorem IdealEq.symm {α : Type*} {J : Order.Ideal (Set ι)} {g₁ g₂ : ι → α}
    (h : IdealEq J g₁ g₂) : IdealEq J g₂ g₁ := by
  refine J.lower (fun _ hi ↦ ?_) h
  exact fun heq ↦ hi heq.symm

/-- Transitivity of `IdealEq`. -/
theorem IdealEq.trans {α : Type*} {J : Order.Ideal (Set ι)} {g₁ g₂ g₃ : ι → α}
    (h₁₂ : IdealEq J g₁ g₂) (h₂₃ : IdealEq J g₂ g₃) : IdealEq J g₁ g₃ := by
  classical
  exact J.lower (fun i hi ↦ if h : g₁ i = g₂ i then Or.inr (hi <| h.trans ·) else Or.inl h)
    (J.sup_mem h₁₂ h₂₃)

/-- On a partial order, `IdealEq J g₁ g₂` is equivalent to `J.IdealLe g₁ g₂ ∧ J.IdealLe g₂ g₁`. -/
theorem idealEq_iff_idealLe_and_idealLe {α : Type*} [PartialOrder α]
    {J : Order.Ideal (Set ι)} {g₁ g₂ : ι → α} :
    IdealEq J g₁ g₂ ↔ J.IdealLe g₁ g₂ ∧ J.IdealLe g₂ g₁ := by
  classical
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ J.lower
      (fun i hi ↦ if hle : g₁ i ≤ g₂ i then Or.inr (hi <| le_antisymm hle ·) else Or.inl hle)
      (J.sup_mem h₁ h₂)⟩
  · refine J.lower (fun _ hi ↦ ?_) h; exact fun heq ↦ hi heq.le
  · refine J.lower (fun _ hi ↦ ?_) h; exact fun heq ↦ hi heq.symm.le

/-- An ordinal-valued function `g : ι → Ordinal.{u}` is an *exact upper bound* (`eub`) of a family
`f : δ → ι → Ordinal.{u}` modulo an ideal `J` if `f α <_J g` for every `α : δ` and every
`h <_J g` is strictly bounded modulo `J` by some `f α`. -/
def IsExactUpperBoundModIdeal {δ : Type*} (J : Order.Ideal (Set ι))
    (f : δ → ι → Ordinal.{u}) (g : ι → Ordinal.{u}) : Prop :=
  (∀ α : δ, J.IdealLt (f α) g) ∧
    ∀ h : ι → Ordinal.{u}, J.IdealLt h g → ∃ α : δ, J.IdealLt h (f α)

/-- Definitional unfolding of `IsExactUpperBoundModIdeal`. -/
theorem isExactUpperBoundModIdeal_def {δ : Type*} (J : Order.Ideal (Set ι))
    (f : δ → ι → Ordinal.{u}) (g : ι → Ordinal.{u}) :
    IsExactUpperBoundModIdeal J f g =
      ((∀ α : δ, J.IdealLt (f α) g) ∧
        ∀ h : ι → Ordinal.{u}, J.IdealLt h g → ∃ α : δ, J.IdealLt h (f α)) :=
  propext Iff.rfl

/-- Characterization of `IsExactUpperBoundModIdeal`. -/
@[simp, grind =]
theorem isExactUpperBoundModIdeal_iff {δ : Type*} {J : Order.Ideal (Set ι)}
    {f : δ → ι → Ordinal.{u}} {g : ι → Ordinal.{u}} :
    IsExactUpperBoundModIdeal J f g ↔
      (∀ α : δ, J.IdealLt (f α) g) ∧
        ∀ h : ι → Ordinal.{u}, J.IdealLt h g → ∃ α : δ, J.IdealLt h (f α) :=
  Iff.rfl

/-- Every member of `f` lies strictly below an exact upper bound modulo `J`. -/
theorem IsExactUpperBoundModIdeal.idealLt {δ : Type*} {J : Order.Ideal (Set ι)}
    {f : δ → ι → Ordinal.{u}} {g : ι → Ordinal.{u}}
    (hg : IsExactUpperBoundModIdeal J f g) (α : δ) : J.IdealLt (f α) g :=
  hg.1 α

/-- Every function strictly below an exact upper bound modulo `J` is strictly bounded modulo `J`
by some `f α`. -/
theorem IsExactUpperBoundModIdeal.exists_gt {δ : Type*} {J : Order.Ideal (Set ι)}
    {f : δ → ι → Ordinal.{u}} {g : ι → Ordinal.{u}}
    (hg : IsExactUpperBoundModIdeal J f g) {h : ι → Ordinal.{u}} (hh : J.IdealLt h g) :
    ∃ α : δ, J.IdealLt h (f α) :=
  hg.2 h hh

/-- Invariance of `IsExactUpperBoundModIdeal` under equality modulo `J`. -/
theorem IsExactUpperBoundModIdeal.congr_idealEq {δ : Type*} {J : Order.Ideal (Set ι)}
    {f : δ → ι → Ordinal.{u}} {g₁ g₂ : ι → Ordinal.{u}}
    (hg₁ : IsExactUpperBoundModIdeal J f g₁) (heq : IdealEq J g₁ g₂) :
    IsExactUpperBoundModIdeal J f g₂ := by
  obtain ⟨hle₁₂, hle₂₁⟩ := idealEq_iff_idealLe_and_idealLe.mp heq
  exact ⟨fun α ↦ (hg₁.1 α).trans_idealLe hle₁₂, fun h hh ↦ hg₁.2 h (hh.trans_idealLe hle₂₁)⟩

/-- Positivity: any exact upper bound of a nonempty family satisfies `0 <_J g`. -/
theorem IsExactUpperBoundModIdeal.zero_idealLt {δ : Type*} [Nonempty δ]
    {J : Order.Ideal (Set ι)} {f : δ → ι → Ordinal.{u}} {g : ι → Ordinal.{u}}
    (hg : IsExactUpperBoundModIdeal J f g) :
    J.IdealLt (fun _ : ι ↦ (0 : Ordinal.{u})) g := by
  obtain ⟨α₀⟩ := ‹Nonempty δ›
  exact (J.idealLe_of_le fun _ ↦ zero_le).trans_idealLt (hg.1 α₀)

/-- Uniqueness of exact upper bounds modulo `J` for any nonempty family `f`. -/
theorem IsExactUpperBoundModIdeal.unique_mod_ideal {δ : Type*} [Nonempty δ]
    {J : Order.Ideal (Set ι)} {f : δ → ι → Ordinal.{u}} {g₁ g₂ : ι → Ordinal.{u}}
    (hg₁ : IsExactUpperBoundModIdeal J f g₁) (hg₂ : IsExactUpperBoundModIdeal J f g₂) :
    IdealEq J g₁ g₂ := by
  classical
  have half : ∀ {u v : ι → Ordinal.{u}},
      IsExactUpperBoundModIdeal J f u → IsExactUpperBoundModIdeal J f v → J.IdealLe u v := by
    intro u v hu hv
    obtain ⟨α₀⟩ := ‹Nonempty δ›
    let h : ι → Ordinal.{u} := fun i ↦ if v i < u i then v i else f α₀ i
    have hh : J.IdealLt h u := by
      refine J.lower (fun i hi ↦ ?_) (hu.1 α₀)
      exact fun hlt ↦ hi (by
        change (if v i < u i then v i else f α₀ i) < u i
        split_ifs with hvu; exacts [hvu, hlt])
    obtain ⟨α, hα⟩ := hu.2 h hh
    refine J.lower (fun i hi ↦ ?_) (J.sup_mem hα (hv.1 α))
    by_cases h1 : h i < f α i
    · have hhi : h i = v i := by simp only [h, lt_of_not_ge hi, ↓reduceIte]
      exact Or.inr fun h2 ↦ lt_irrefl (v i) ((hhi ▸ h1).trans h2)
    · exact Or.inl h1
  exact idealEq_iff_idealLe_and_idealLe.mpr ⟨half hg₁ hg₂, half hg₂ hg₁⟩

/-- Monotonicity of `IsExactUpperBoundModIdeal` under enlarging the ideal `J ≤ K` (for any
nonempty index type `δ`). -/
theorem IsExactUpperBoundModIdeal.mono_ideal {δ : Type*} [Nonempty δ]
    {J K : Order.Ideal (Set ι)} (hJK : J ≤ K) {f : δ → ι → Ordinal.{u}}
    {g : ι → Ordinal.{u}} (hg : IsExactUpperBoundModIdeal J f g) :
    IsExactUpperBoundModIdeal K f g := by
  classical
  refine ⟨fun α ↦ (hg.1 α).mono hJK, fun h hh ↦ ?_⟩
  obtain ⟨α₀⟩ := ‹Nonempty δ›
  let h' : ι → Ordinal.{u} := fun i ↦ if h i < g i then h i else f α₀ i
  have hh' : J.IdealLt h' g := by
    refine J.lower (fun i hi ↦ ?_) (hg.1 α₀)
    exact fun hlt ↦ hi (by
      change (if h i < g i then h i else f α₀ i) < g i
      split_ifs with hhg; exacts [hhg, hlt])
  obtain ⟨α, hα⟩ := hg.2 h' hh'
  refine ⟨α, K.lower (fun i hi ↦ ?_) (K.sup_mem hh ((hα).mono hJK))⟩
  by_cases hhg : h i < g i
  · exact Or.inr fun hlt ↦ hi (by simpa only [h', hhg, ↓reduceIte] using hlt)
  · exact Or.inl hhg

/-- Fundamental bridge (general ordinal version): a strictly `<_J`-increasing sequence of regular
length `lam` with exact upper bound `g` (satisfying `∀ i, 0 < g i`) induces a scale witnessing
`Cardinal.IsTrueCofinality J (fun i ↦ (g i).ToType) lam`. -/
theorem isTrueCofinality_of_isExactUpperBoundModIdeal {J : Order.Ideal (Set ι)}
    (hJ : J.IsProper) {lam : Cardinal.{u}} (hlam : lam.IsRegular)
    {g : ι → Ordinal.{u}} (hg_pos : ∀ i : ι, 0 < g i)
    {f : lam.ord.ToType → ι → Ordinal.{u}}
    (hf_inc : ∀ ⦃x y : lam.ord.ToType⦄, x < y → J.IdealLt (f x) (f y))
    (hg_eub : IsExactUpperBoundModIdeal J f g) :
    Cardinal.IsTrueCofinality J (fun i ↦ (g i).ToType) lam := by
  classical
  let F : lam.ord.ToType → ∀ i : ι, (g i).ToType := fun x i ↦
    if h : f x i < g i then Ordinal.ToType.mk ⟨f x i, h⟩
    else Ordinal.ToType.mk ⟨0, hg_pos i⟩
  refine ⟨hJ, hlam, F, fun x y hxy ↦ ?_, fun h ↦ ?_⟩
  · refine J.lower (fun i hi ↦ ?_) (J.sup_mem (hf_inc hxy) (hg_eub.1 y))
    by_cases h1 : f x i < f y i
    · by_cases h2 : f y i < g i
      · exact False.elim <| hi <| by
          simp only [F, h1.trans h2, h2, ↓reduceDIte]; exact Ordinal.ToType.mk.strictMono h1
      · exact Or.inr h2
    · exact Or.inl h1
  · let h' : ι → Ordinal.{u} := fun i ↦ (Ordinal.ToType.toOrd (h i)).val
    obtain ⟨x, hx⟩ := hg_eub.2 h' (J.idealLt_of_lt fun i ↦ (Ordinal.ToType.toOrd (h i)).property)
    refine ⟨x, J.lower (fun i hi ↦ ?_) (J.sup_mem hx (hg_eub.1 x))⟩
    by_cases h1 : h' i < f x i
    · by_cases h2 : f x i < g i
      · exact False.elim <| hi <| by
          simp only [F, h2, ↓reduceDIte]
          rw [← Ordinal.ToType.mk.apply_symm_apply (h i)]
          exact Ordinal.ToType.mk.strictMono h1
      · exact Or.inr h2
    · exact Or.inl h1

/-- Fundamental bridge (cardinal version): a strictly `<_J`-increasing sequence of regular length
`lam` with exact upper bound `fun i ↦ (a i).ord` witnesses
`Cardinal.IsTrueCofinality J (fun i ↦ (a i).ord.ToType) lam`. -/
theorem isTrueCofinality_cardinal_of_isExactUpperBoundModIdeal {J : Order.Ideal (Set ι)}
    (hJ : J.IsProper) {lam : Cardinal.{u}} (hlam : lam.IsRegular)
    {a : ι → Cardinal.{u}} (ha_pos : ∀ i : ι, 0 < a i)
    {f : lam.ord.ToType → ι → Ordinal.{u}}
    (hf_inc : ∀ ⦃x y : lam.ord.ToType⦄, x < y → J.IdealLt (f x) (f y))
    (hg_eub : IsExactUpperBoundModIdeal J f (fun i ↦ (a i).ord)) :
    Cardinal.IsTrueCofinality J (fun i ↦ (a i).ord.ToType) lam :=
  isTrueCofinality_of_isExactUpperBoundModIdeal hJ hlam
    (fun i ↦ Cardinal.ord_pos.mpr (ha_pos i)) hf_inc hg_eub

/-- Converse bridge theorem: any `<_J`-scale witnessing
`Cardinal.IsTrueCofinality J (fun i ↦ (a i).ord.ToType) lam` lifts to a strictly `<_J`-increasing
ordinal sequence with `fun i ↦ (a i).ord` as an exact upper bound modulo `J`. -/
theorem exists_strictMono_isExactUpperBoundModIdeal_of_isTrueCofinality
    {J : Order.Ideal (Set ι)} {a : ι → Cardinal.{u}} {lam : Cardinal.{u}}
    (htcf : Cardinal.IsTrueCofinality J (fun i ↦ (a i).ord.ToType) lam) :
    ∃ f : lam.ord.ToType → ι → Ordinal.{u},
      (∀ ⦃x y : lam.ord.ToType⦄, x < y → J.IdealLt (f x) (f y)) ∧
        IsExactUpperBoundModIdeal J f (fun i ↦ (a i).ord) := by
  classical
  obtain ⟨_, hlam, F, hF_inc, hF_cof⟩ := htcf
  let f : lam.ord.ToType → ι → Ordinal.{u} := fun x i ↦ (Ordinal.ToType.toOrd (F x i)).val
  refine ⟨f, fun x y hxy ↦ ?_,
    fun x ↦ J.idealLt_of_lt fun i ↦ (Ordinal.ToType.toOrd (F x i)).property, fun h hh ↦ ?_⟩
  · refine J.lower (fun i hi ↦ ?_) (hF_inc hxy)
    exact fun hlt ↦ hi (Ordinal.ToType.mk.symm.strictMono hlt)
  · obtain ⟨x₀⟩ := nonempty_toType_of_pos hlam.pos
    let H : ∀ i : ι, (a i).ord.ToType := fun i ↦
      if hi : h i < (a i).ord then Ordinal.ToType.mk ⟨h i, hi⟩ else F x₀ i
    obtain ⟨x, hx⟩ := hF_cof H
    refine ⟨x, J.lower (fun i hi ↦ ?_) (J.sup_mem hh hx)⟩
    by_cases h1 : h i < (a i).ord
    · refine Or.inr fun h2 ↦ hi ?_
      rw [show H i = Ordinal.ToType.mk ⟨h i, h1⟩ by simp only [H, h1, ↓reduceDIte]] at h2
      exact (by simpa only [OrderIso.symm_apply_apply] using Ordinal.ToType.mk.symm.strictMono h2 :
        (⟨h i, h1⟩ : Set.Iio (a i).ord) < Ordinal.ToType.toOrd (F x i))
    · exact Or.inl h1

/-- Full equivalence between true cofinality of `∏ i, (a i).ord.ToType` modulo a proper ideal `J`
and existence of a strictly `<_J`-increasing sequence of length `lam` having `fun i ↦ (a i).ord`
as an exact upper bound modulo `J`. -/
theorem isTrueCofinality_iff_exists_isExactUpperBoundModIdeal {J : Order.Ideal (Set ι)}
    {a : ι → Cardinal.{u}} (ha_pos : ∀ i : ι, 0 < a i) {lam : Cardinal.{u}} :
    Cardinal.IsTrueCofinality J (fun i ↦ (a i).ord.ToType) lam ↔
      J.IsProper ∧ lam.IsRegular ∧
        ∃ f : lam.ord.ToType → ι → Ordinal.{u},
          (∀ ⦃x y : lam.ord.ToType⦄, x < y → J.IdealLt (f x) (f y)) ∧
            IsExactUpperBoundModIdeal J f (fun i ↦ (a i).ord) :=
  ⟨fun htcf ↦ ⟨htcf.isProper, htcf.isRegular,
    exists_strictMono_isExactUpperBoundModIdeal_of_isTrueCofinality htcf⟩,
   fun ⟨hJ, hlam, _, hf_inc, hg_eub⟩ ↦
    isTrueCofinality_cardinal_of_isExactUpperBoundModIdeal hJ hlam ha_pos hf_inc hg_eub⟩

end ExactUpperBound

/-! ### Ideal generators and ultrafilter compactness (`max pcf`) -/

section GeneratorsAndCompactness

variable {ι : Type u}

/-- If `lam` is regular, every `a i` is positive, and `g ≤ (a ·).ord` is an exact upper bound
modulo `pcfLtIdeal a lam` of a strictly `<`-increasing sequence of length `lam`, then the equality
locus `{i : ι | g i = (a i).ord}` belongs to `pcfLeIdeal a lam`. -/
theorem IsExactUpperBoundModIdeal.mem_pcfLeIdeal_eq_ord {a : ι → Cardinal.{u}}
    {lam : Cardinal.{u}} {f : lam.ord.ToType → ι → Ordinal.{u}} {g : ι → Ordinal.{u}}
    (hg : IsExactUpperBoundModIdeal (pcfLtIdeal a lam) f g)
    (hlam : lam.IsRegular) (ha_pos : ∀ i : ι, 0 < a i)
    (hg_le : ∀ i : ι, g i ≤ (a i).ord)
    (hf_inc : ∀ ⦃x y : lam.ord.ToType⦄, x < y → (pcfLtIdeal a lam).IdealLt (f x) (f y)) :
    {i : ι | g i = (a i).ord} ∈ pcfLeIdeal a lam := by
  rw [mem_pcfLeIdeal_iff]
  intro U hBU μ hUμ
  by_contra! hlam_lt
  have hJK : pcfLtIdeal a lam ≤ ultrafilterDualIdeal U := fun S hS ↦
    mem_ultrafilterDualIdeal_iff_notMem.mpr fun hSU ↦ hlam_lt.not_gt (hS U hSU μ hUμ)
  have : Nonempty lam.ord.ToType := nonempty_toType_of_pos hlam.pos
  have heq : IdealEq (ultrafilterDualIdeal U) g (fun i ↦ (a i).ord) := by
    refine idealEq_iff_idealLe_and_idealLe.mpr
      ⟨Order.Ideal.idealLe_of_le (ultrafilterDualIdeal U) hg_le, ?_⟩
    have hBc : {i : ι | g i = (a i).ord}ᶜ ∈ ultrafilterDualIdeal U := by
      rw [mem_ultrafilterDualIdeal_iff, compl_compl]; exact hBU
    refine (ultrafilterDualIdeal U).lower (fun i hi ↦ ?_) hBc
    exact fun heqi ↦ hi heqi.symm.le
  have htcf_lam : HasUltrafilterTrueCofinality a U lam :=
    isTrueCofinality_cardinal_of_isExactUpperBoundModIdeal
      (isProper_ultrafilterDualIdeal U) hlam ha_pos
      (fun x y hxy ↦ (hf_inc hxy).mono hJK) ((hg.mono_ideal hJK).congr_idealEq heq)
  exact hlam_lt.ne (htcf_lam.unique hUμ)

/-- Under the hypotheses of `IsExactUpperBoundModIdeal.mem_pcfLeIdeal_eq_ord`, if the equality
locus `B := {i : ι | g i = (a i).ord}` does not belong to `pcfLtIdeal a lam`, then `lam` is the
greatest element of `pcfSetOn a B`. -/
theorem IsExactUpperBoundModIdeal.isGreatest_pcfSetOn_eq_ord {a : ι → Cardinal.{u}}
    {lam : Cardinal.{u}} {f : lam.ord.ToType → ι → Ordinal.{u}} {g : ι → Ordinal.{u}}
    (hg : IsExactUpperBoundModIdeal (pcfLtIdeal a lam) f g)
    (hlam : lam.IsRegular) (ha_pos : ∀ i : ι, 0 < a i)
    (hg_le : ∀ i : ι, g i ≤ (a i).ord)
    (hf_inc : ∀ ⦃x y : lam.ord.ToType⦄, x < y → (pcfLtIdeal a lam).IdealLt (f x) (f y))
    (hnot : {i : ι | g i = (a i).ord} ∉ pcfLtIdeal a lam) :
    IsGreatest (pcfSetOn a {i : ι | g i = (a i).ord}) lam :=
  isGreatest_pcfSetOn_of_mem_pcfLeIdeal_notMem_pcfLtIdeal
    (hg.mem_pcfLeIdeal_eq_ord hlam ha_pos hg_le hf_inc) hnot

/-- A subset `B : Set ι` is a *PCF generator* for `lam` over `a` if
$J_{\le\lambda}[a] = J_{<\lambda}[a] + B$. -/
def IsPcfGenerator (a : ι → Cardinal.{u}) (lam : Cardinal.{u}) (B : Set ι) : Prop :=
  pcfLeIdeal a lam = pcfLtIdeal a lam ⊔ Order.Ideal.principal B

/-- Definitional unfolding of `IsPcfGenerator`. -/
theorem isPcfGenerator_def (a : ι → Cardinal.{u}) (lam : Cardinal.{u}) (B : Set ι) :
    IsPcfGenerator a lam B =
      (pcfLeIdeal a lam = pcfLtIdeal a lam ⊔ Order.Ideal.principal B) :=
  propext Iff.rfl

/-- Characterization of `IsPcfGenerator`. -/
@[simp, grind =]
theorem isPcfGenerator_iff {a : ι → Cardinal.{u}} {lam : Cardinal.{u}} {B : Set ι} :
    IsPcfGenerator a lam B ↔ pcfLeIdeal a lam = pcfLtIdeal a lam ⊔ Order.Ideal.principal B :=
  Iff.rfl

/-- Every PCF generator for `lam` belongs to `pcfLeIdeal a lam`. -/
theorem IsPcfGenerator.mem_pcfLeIdeal {a : ι → Cardinal.{u}} {lam : Cardinal.{u}} {B : Set ι}
    (hB : IsPcfGenerator a lam B) : B ∈ pcfLeIdeal a lam := by
  rw [hB]; exact le_iff_mem_imp_mem.mp le_sup_right Order.Ideal.mem_principal_self

/-- Membership in `pcfLeIdeal a lam` via a generator `B`: `X ∈ J_{≤λ}` iff `X ⊆ C ∪ B` for some
`C ∈ J_{<λ}`. -/
theorem IsPcfGenerator.mem_pcfLeIdeal_iff {a : ι → Cardinal.{u}} {lam : Cardinal.{u}}
    {B X : Set ι} (hB : IsPcfGenerator a lam B) :
    X ∈ pcfLeIdeal a lam ↔ ∃ C ∈ pcfLtIdeal a lam, X ⊆ C ∪ B := by
  rw [hB, Order.Ideal.mem_sup]
  exact ⟨fun ⟨C, hC, D, hD, hsub⟩ ↦
      ⟨C, hC, hsub.trans (Set.union_subset_union_right C (Order.Ideal.mem_principal.mp hD))⟩,
    fun ⟨C, hC, hsub⟩ ↦ ⟨C, hC, B, Order.Ideal.mem_principal_self, hsub⟩⟩

/-- If `B` is a generator for `lam` and `B ∉ pcfLtIdeal a lam`, then `lam` is the greatest element
of `pcfSetOn a B` ($\max \mathrm{pcf}(B) = \lambda$). -/
theorem IsPcfGenerator.isGreatest_pcfSetOn {a : ι → Cardinal.{u}} {lam : Cardinal.{u}}
    {B : Set ι} (hB : IsPcfGenerator a lam B) (hnot : B ∉ pcfLtIdeal a lam) :
    IsGreatest (pcfSetOn a B) lam :=
  isGreatest_pcfSetOn_of_mem_pcfLeIdeal_notMem_pcfLtIdeal hB.mem_pcfLeIdeal hnot

/-- If `B` is a generator for `lam` and an ultrafilter `U` with true cofinality `lam` contains
some set in `pcfLeIdeal a lam`, then `U` must contain `B`. -/
theorem IsPcfGenerator.mem_ultrafilter_of_exists_mem_pcfLeIdeal {a : ι → Cardinal.{u}}
    {lam : Cardinal.{u}} {B : Set ι} (hB : IsPcfGenerator a lam B)
    {U : Ultrafilter ι} (hU : HasUltrafilterTrueCofinality a U lam)
    (hex : ∃ X ∈ U, X ∈ pcfLeIdeal a lam) : B ∈ U := by
  obtain ⟨X, hXU, hXle⟩ := hex
  obtain ⟨C, hClt, hsub⟩ := hB.mem_pcfLeIdeal_iff.mp hXle
  exact (Ultrafilter.union_mem_iff.mp (U.sets_of_superset hXU hsub)).resolve_left
    fun hCU ↦ lt_irrefl lam (hClt U hCU lam hU)

/-- Uniqueness of PCF generators modulo `pcfLtIdeal a lam`: the symmetric difference of any two
generators for `lam` lies in `pcfLtIdeal a lam`. -/
theorem IsPcfGenerator.symmDiff_mem_pcfLtIdeal {a : ι → Cardinal.{u}} {lam : Cardinal.{u}}
    {B₁ B₂ : Set ι} (h₁ : IsPcfGenerator a lam B₁) (h₂ : IsPcfGenerator a lam B₂) :
    symmDiff B₁ B₂ ∈ pcfLtIdeal a lam := by
  obtain ⟨C₁, hC₁, hsub₁⟩ := h₂.mem_pcfLeIdeal_iff.mp h₁.mem_pcfLeIdeal
  obtain ⟨C₂, hC₂, hsub₂⟩ := h₁.mem_pcfLeIdeal_iff.mp h₂.mem_pcfLeIdeal
  rw [symmDiff_def]
  exact (pcfLtIdeal a lam).sup_mem
    ((pcfLtIdeal a lam).lower (fun _ ⟨hi₁, hi₂⟩ ↦ (hsub₁ hi₁).resolve_right hi₂) hC₁)
    ((pcfLtIdeal a lam).lower (fun _ ⟨hi₂, hi₁⟩ ↦ (hsub₂ hi₂).resolve_right hi₁) hC₂)

/-- Enlarging a PCF generator by a set in `pcfLtIdeal a lam` preserves the generator property. -/
theorem IsPcfGenerator.union_mem_pcfLtIdeal {a : ι → Cardinal.{u}} {lam : Cardinal.{u}}
    {B C : Set ι} (hB : IsPcfGenerator a lam B) (hC : C ∈ pcfLtIdeal a lam) :
    IsPcfGenerator a lam (B ∪ C) := by
  rw [isPcfGenerator_iff]
  apply le_antisymm
  · rw [hB]
    exact sup_le le_sup_left
      (le_trans (Order.Ideal.principal_le_iff.mpr Set.subset_union_left) le_sup_right)
  · refine sup_le (pcfLtIdeal_le_pcfLeIdeal a lam) ?_
    rw [Order.Ideal.principal_le_iff]
    exact (pcfLeIdeal a lam).sup_mem hB.mem_pcfLeIdeal (pcfLtIdeal_le_pcfLeIdeal a lam hC)

/-- **Ultrafilter compactness of generator covers**: if `a` is a family of regular cardinals and
`B : Cardinal.{u} → Set ι` assigns to every ultrafilter `U` a set `B μ ∈ U` for its true
cofinality `μ`, then finitely many sets `B lam` (`lam ∈ S ⊆ pcfSet a`) cover `Set.univ`. -/
theorem exists_finset_generator_cover {a : ι → Cardinal.{u}}
    (ha : ∀ i : ι, (a i).IsRegular) (B : Cardinal.{u} → Set ι)
    (hcov : ∀ U : Ultrafilter ι, ∀ μ : Cardinal.{u},
      HasUltrafilterTrueCofinality a U μ → B μ ∈ U) :
    ∃ S : Finset Cardinal.{u},
      (↑S : Set Cardinal.{u}) ⊆ pcfSet a ∧ (⋃ lam ∈ S, B lam) = Set.univ := by
  classical
  by_contra! hno
  let ℱ : Set (Set ι) := (fun lam ↦ (B lam)ᶜ) '' pcfSet a
  have hneBot : (Filter.generate ℱ).NeBot := by
    rw [Filter.generate_neBot_iff]
    intro t ht_sub ht_fin
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    choose idx hidx using fun s : t ↦ ht_sub s.property
    let S : Finset Cardinal.{u} := ht_fin.toFinset.attach.image fun s ↦
      idx ⟨s.val, ht_fin.mem_toFinset.mp s.property⟩
    refine hno S ?_ (Set.eq_univ_iff_forall.mpr fun i ↦ ?_)
    · intro lam hlam
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, S] at hlam
      obtain ⟨s, hs, rfl⟩ := hlam
      exact (hidx ⟨s, ht_fin.mem_toFinset.mp hs⟩).1
    · have hi : i ∉ ⋂₀ t := by rw [hempty]; exact Set.notMem_empty i
      simp only [Set.mem_sInter, not_forall] at hi
      obtain ⟨s, hst, his⟩ := hi
      refine Set.mem_iUnion₂.mpr ⟨idx ⟨s, hst⟩, ?_, ?_⟩
      · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, S]
        exact ⟨s, ht_fin.mem_toFinset.mpr hst, rfl⟩
      · have heq : (B (idx ⟨s, hst⟩))ᶜ = s := (hidx ⟨s, hst⟩).2
        rw [← heq] at his; exact not_not.mp his
  obtain ⟨U, hU_le⟩ := Ultrafilter.exists_le (Filter.generate ℱ)
  obtain ⟨μ, hμ⟩ := exists_hasUltrafilterTrueCofinality ha U
  exact (Ultrafilter.compl_notMem_iff.mpr (hcov U μ hμ))
    (hU_le (Filter.mem_generate_of_mem ⟨μ, ⟨U, hμ⟩, rfl⟩))

/-- **Existence of `max pcf(A)` from a generator cover**: if `ι` is nonempty, `a` is a family of
regular cardinals, and `B : Cardinal.{u} → Set ι` satisfies `B lam ∈ pcfLeIdeal a lam` and covers
every ultrafilter `U` at its true cofinality, then `pcfSet a` has a greatest element. -/
theorem exists_isGreatest_pcfSet_of_generator_cover [Nonempty ι] {a : ι → Cardinal.{u}}
    (ha : ∀ i : ι, (a i).IsRegular) (B : Cardinal.{u} → Set ι)
    (hB_le : ∀ lam ∈ pcfSet a, B lam ∈ pcfLeIdeal a lam)
    (hcov : ∀ U : Ultrafilter ι, ∀ μ : Cardinal.{u},
      HasUltrafilterTrueCofinality a U μ → B μ ∈ U) :
    ∃ θ : Cardinal.{u}, IsGreatest (pcfSet a) θ := by
  obtain ⟨S, hS_sub, hS_cov⟩ := exists_finset_generator_cover ha B hcov
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty; subst hempty
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hS_cov
    exact Set.univ_nonempty.ne_empty hS_cov.symm
  refine ⟨S.max' hS_ne, hS_sub (Finset.max'_mem S hS_ne), fun μ hμ ↦ ?_⟩
  rw [← pcfSetOn_univ, ← hS_cov, pcfSetOn_biUnion_finset, Set.mem_iUnion₂] at hμ
  obtain ⟨lam, hlamS, hμlam⟩ := hμ
  exact ((mem_pcfLeIdeal_iff_pcfSetOn.mp (hB_le lam (hS_sub hlamS))) μ hμlam).trans
    (Finset.le_max' S lam hlamS)

/-- **Existence of `max pcf(A)` from ideal generators**: if `ι` is nonempty, `a` is a family of
regular cardinals, each `lam ∈ pcfSet a` has a generator `IsPcfGenerator a lam (B lam)`, and every
ultrafilter `U` with true cofinality `μ` contains some set in `pcfLeIdeal a μ`, then `pcfSet a`
admits a greatest element. -/
theorem exists_isGreatest_pcfSet_of_isPcfGenerator_cover [Nonempty ι] {a : ι → Cardinal.{u}}
    (ha : ∀ i : ι, (a i).IsRegular) (B : Cardinal.{u} → Set ι)
    (hgen : ∀ lam ∈ pcfSet a, IsPcfGenerator a lam (B lam))
    (hhit : ∀ U : Ultrafilter ι, ∀ μ : Cardinal.{u},
      HasUltrafilterTrueCofinality a U μ → ∃ X ∈ U, X ∈ pcfLeIdeal a μ) :
    ∃ θ : Cardinal.{u}, IsGreatest (pcfSet a) θ :=
  exists_isGreatest_pcfSet_of_generator_cover ha B
    (fun lam hlam ↦ (hgen lam hlam).mem_pcfLeIdeal)
    (fun U μ hU ↦ (hgen μ ⟨U, hU⟩).mem_ultrafilter_of_exists_mem_pcfLeIdeal hU (hhit U μ hU))

end GeneratorsAndCompactness

/-! ### Shelah's transitivity theorem (`pcf(B) ⊆ pcf(A)`) -/

section Transitivity

/-- **Localized Shelah transitivity theorem**: if `a : ι → Cardinal.{u}` is a family of regular
cardinals and `Y : Set κ` satisfies `∀ j ∈ Y, b j ∈ pcfSet a` and `#Y < a i` for all `i : ι`, then
`pcfSetOn b Y ⊆ pcfSet a`. -/
theorem pcfSetOn_subset_pcfSet_of_card_lt {ι κ : Type u}
    {a : ι → Cardinal.{u}} {b : κ → Cardinal.{u}} {Y : Set κ}
    (ha : ∀ i : ι, (a i).IsRegular)
    (hb : ∀ j ∈ Y, b j ∈ pcfSet a)
    (hprog : ∀ i : ι, #Y < a i) :
    pcfSetOn b Y ⊆ pcfSet a := by
  classical
  rintro lam ⟨U, hYU, hU⟩
  obtain ⟨_, hlam_reg, g, hg_inc, hg_cof⟩ := hU
  obtain ⟨j₀, hj₀⟩ := U.nonempty_of_mem hYU
  have hD_ex : ∀ j : Y, ∃ (D : Ultrafilter ι)
      (f : (b j.val).ord.ToType → ∀ i : ι, (a i).ord.ToType),
      (∀ ⦃α β : (b j.val).ord.ToType⦄, α < β →
        (ultrafilterDualIdeal D).IdealLt (f α) (f β)) ∧
      (∀ φ : ∀ i : ι, (a i).ord.ToType, ∃ α : (b j.val).ord.ToType,
        (ultrafilterDualIdeal D).IdealLt φ (f α)) := fun j ↦ by
    obtain ⟨D, _, _, f, hf_inc, hf_cof⟩ := hb j.val j.property
    exact ⟨D, f, hf_inc, hf_cof⟩
  choose D_sub f_sub hf_inc hf_cof using hD_ex
  let D : κ → Ultrafilter ι := fun j ↦
    if hj : j ∈ Y then D_sub ⟨j, hj⟩ else D_sub ⟨j₀, hj₀⟩
  let W : Ultrafilter ι := U.bind D
  have hΦ_ex : ∀ (h : ∀ j : κ, (b j).ord.ToType) (i : ι),
      ∃ u : (a i).ord.ToType, ∀ j : Y, f_sub j (h j.val) i ≤ u := fun h i ↦ by
    obtain ⟨u, hu⟩ := exists_gt_range_of_lt_cof (fun j : Y ↦ f_sub j (h j.val) i) <| by
      rw [Ordinal.cof_toType, (ha i).cof_ord]; exact Cardinal.mk_range_le.trans_lt (hprog i)
    exact ⟨u, fun j ↦ (hu j).le⟩
  choose Φ hΦ using hΦ_ex
  obtain ⟨x₀⟩ := nonempty_toType_of_pos hlam_reg.pos
  let Ψ : (∀ i : ι, (a i).ord.ToType) → ∀ j : κ, (b j).ord.ToType := fun φ j ↦
    if hj : j ∈ Y then Classical.choose (hf_cof ⟨j, hj⟩ φ) else g x₀ j
  have hTukey : ∀ (φ : ∀ i : ι, (a i).ord.ToType) (h : ∀ j : κ, (b j).ord.ToType),
      (ultrafilterDualIdeal U).IdealLt (Ψ φ) h →
      (ultrafilterDualIdeal W).IdealLt φ (Φ h) := by
    intro φ h hlt
    rw [idealLt_ultrafilterDualIdeal_iff] at hlt ⊢
    change {j : κ | {i : ι | φ i < Φ h i} ∈ D j} ∈ U
    refine U.sets_of_superset (U.inter_sets hlt hYU) fun j ⟨hj_lt, hjY⟩ ↦ ?_
    have hΨj : Ψ φ j = Classical.choose (hf_cof ⟨j, hjY⟩ φ) := by
      simp only [Ψ, hjY, ↓reduceDIte]
    have h1 : {i : ι | φ i < f_sub ⟨j, hjY⟩ (Ψ φ j) i} ∈ D_sub ⟨j, hjY⟩ := by
      rw [hΨj, ← idealLt_ultrafilterDualIdeal_iff]; exact Classical.choose_spec (hf_cof ⟨j, hjY⟩ φ)
    have h2 : {i : ι | f_sub ⟨j, hjY⟩ (Ψ φ j) i < f_sub ⟨j, hjY⟩ (h j) i} ∈ D_sub ⟨j, hjY⟩ := by
      rw [← idealLt_ultrafilterDualIdeal_iff]; exact hf_inc ⟨j, hjY⟩ hj_lt
    change {i : ι | φ i < Φ h i} ∈ D j
    rw [show D j = D_sub ⟨j, hjY⟩ by simp only [D, hjY, ↓reduceDIte]]
    exact (D_sub ⟨j, hjY⟩).sets_of_superset ((D_sub ⟨j, hjY⟩).inter_sets h1 h2)
      fun i ⟨hi1, hi2⟩ ↦ (hi1.trans hi2).trans_le (hΦ h i ⟨j, hjY⟩)
  obtain ⟨μ, hW_prop, hμ_reg, p, hp_inc, hp_cof⟩ := exists_hasUltrafilterTrueCofinality ha W
  have hμ_le : μ ≤ lam := by
    by_contra! hlt
    choose α hα using fun x : lam.ord.ToType ↦ hp_cof (Φ (g x))
    obtain ⟨β, hbound⟩ := exists_gt_range_of_lt_cof α <| by
      rw [Ordinal.cof_toType, hμ_reg.cof_ord]
      exact (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType lam)).trans_lt hlt
    obtain ⟨x₁, hx₁⟩ := hg_cof (Ψ (p β))
    exact ((hTukey (p β) (g x₁) hx₁).trans ((hα x₁).trans (hp_inc (hbound x₁)))).irrefl
      hW_prop (p β)
  have hlam_le : lam ≤ μ := by
    by_contra! hlt
    choose x hx using fun α : μ.ord.ToType ↦ hg_cof (Ψ (p α))
    obtain ⟨y, hbound⟩ := exists_gt_range_of_lt_cof x <| by
      rw [Ordinal.cof_toType, hlam_reg.cof_ord]
      exact (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType μ)).trans_lt hlt
    obtain ⟨α₁, hα₁⟩ := hp_cof (Φ (g y))
    exact ((hTukey (p α₁) (g y) ((hx α₁).trans (hg_inc (hbound α₁)))).trans hα₁).irrefl
      hW_prop (p α₁)
  exact ⟨W, (le_antisymm hμ_le hlam_le) ▸ ⟨hW_prop, hμ_reg, p, hp_inc, hp_cof⟩⟩

/-- **Shelah's PCF transitivity theorem**: if `a : ι → Cardinal.{u}` is a family of regular
cardinals, `b : κ → Cardinal.{u}` satisfies `b j ∈ pcfSet a` for every `j`, and the index
cardinality satisfies `#κ < a i` for every `i`, then `pcfSet b ⊆ pcfSet a`. -/
theorem shelah_pcfClosure_transitive_cofinality {ι κ : Type u}
    {a : ι → Cardinal.{u}} {b : κ → Cardinal.{u}}
    (ha : ∀ i : ι, (a i).IsRegular)
    (hb : ∀ j : κ, b j ∈ pcfSet a)
    (hprog : ∀ i : ι, #κ < a i) :
    pcfSet b ⊆ pcfSet a := by
  rw [← pcfSetOn_univ b]
  exact pcfSetOn_subset_pcfSet_of_card_lt ha (fun j _ ↦ hb j)
    (fun i ↦ by simpa only [Cardinal.mk_univ] using hprog i)

end Transitivity

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- For any finite index type `ι` and family of regular cardinals `a`, `pcfSet a = Set.range a`.
-/
theorem pcfSet_eq_range_of_finite {ι : Type u} [Finite ι] {a : ι → Cardinal.{u}}
    (ha : ∀ i : ι, (a i).IsRegular) : pcfSet a = Set.range a := by
  apply Set.Subset.antisymm _ (range_subset_pcfSet ha)
  rintro μ ⟨U, hU⟩
  obtain ⟨i, rfl⟩ := Ultrafilter.eq_pure_of_finite U
  exact ⟨i, (hU.unique (hasUltrafilterTrueCofinality_pure (fun j ↦ (ha j).pos) (ha i))).symm⟩

/-- Non-vacuity witness on `PUnit`: for any regular cardinal `κ`, the singleton family is
progressive, has `pcfSet = {κ}`, and has `Set.univ` as a PCF generator for `κ`. -/
theorem pcfSet_const_punit {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsProgressiveRegularFamily (fun _ : PUnit.{u + 1} ↦ κ) ∧
      pcfSet (fun _ : PUnit.{u + 1} ↦ κ) = {κ} ∧
      IsPcfGenerator (fun _ : PUnit.{u + 1} ↦ κ) κ Set.univ := by
  refine ⟨fun _ ↦ ⟨hκ, ?_⟩, ?_, ?_⟩
  · simpa only [Cardinal.mk_punit] using Cardinal.one_lt_aleph0.trans_le hκ.aleph0_le
  · rw [pcfSet_eq_range_of_finite (fun _ ↦ hκ)]
    ext μ; simp only [Set.mem_range, Set.mem_singleton_iff, exists_const, eq_comm]
  · rw [isPcfGenerator_iff]
    refine le_antisymm (fun B _ ↦
        le_iff_mem_imp_mem.mp le_sup_right (Order.Ideal.mem_principal.mpr (Set.subset_univ B)))
      (sup_le (pcfLtIdeal_le_pcfLeIdeal _ _) ?_)
    rw [Order.Ideal.principal_le_iff, mem_pcfLeIdeal_iff_pcfSetOn, pcfSetOn_univ,
      pcfSet_eq_range_of_finite (fun _ ↦ hκ)]
    rintro μ ⟨_, rfl⟩; exact le_rfl

/-- Concrete two-cardinal non-vacuity witness: the family `{ℵ₀, ℵ₁}` on `ULift (Fin 2)` is
progressive, has `pcfSet = {ℵ₀, ℵ₁}`, admits explicit PCF generators for both `ℵ₀` and `ℵ₁`,
and has greatest element `ℵ₁`. -/
theorem witnesses_fin_two_aleph :
    let a : ULift.{u} (Fin 2) → Cardinal.{u} := fun i ↦
      if i.down = 0 then (ℵ₀ : Cardinal.{u}) else (ℵ_ 1 : Cardinal.{u})
    IsProgressiveRegularFamily a ∧
      pcfSet a = {(ℵ₀ : Cardinal.{u}), (ℵ_ 1 : Cardinal.{u})} ∧
      IsPcfGenerator a (ℵ₀ : Cardinal.{u}) {⟨0⟩} ∧
      IsPcfGenerator a (ℵ_ 1 : Cardinal.{u}) Set.univ ∧
      IsGreatest (pcfSet a) (ℵ_ 1 : Cardinal.{u}) := by
  intro a
  have h0 : (ℵ₀ : Cardinal.{u}).IsRegular := Cardinal.isRegular_aleph0
  have h1 : (ℵ_ 1 : Cardinal.{u}).IsRegular := Cardinal.isRegular_aleph_one
  have ha_reg : ∀ i : ULift.{u} (Fin 2), (a i).IsRegular := fun i ↦ by
    dsimp only [a]; split_ifs <;> [exact h0; exact h1]
  have h0_lt_1 : (ℵ₀ : Cardinal.{u}) < (ℵ_ 1 : Cardinal.{u}) := Cardinal.aleph0_lt_aleph_one
  have hcard : #(ULift.{u} (Fin 2)) = (2 : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.lift_mk_fin, Nat.cast_ofNat]
  have h2_lt_0 : (2 : Cardinal.{u}) < (ℵ₀ : Cardinal.{u}) := Cardinal.ofNat_lt_aleph0
  have hprog : IsProgressiveRegularFamily a := fun i ↦ ⟨ha_reg i, by
    rw [hcard]; dsimp only [a]; split_ifs; exacts [h2_lt_0, h2_lt_0.trans h0_lt_1]⟩
  have hpcf : pcfSet a = {(ℵ₀ : Cardinal.{u}), (ℵ_ 1 : Cardinal.{u})} := by
    rw [pcfSet_eq_range_of_finite ha_reg]
    ext μ; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨i⟩, hi⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨⟨0⟩, h.symm⟩) (fun h ↦ ⟨⟨1⟩, h.symm⟩)⟩
    match i with
    | ⟨0, _⟩ => exact Or.inl hi.symm
    | ⟨1, _⟩ => exact Or.inr hi.symm
  have hgen0 : IsPcfGenerator a (ℵ₀ : Cardinal.{u}) {⟨0⟩} := by
    rw [isPcfGenerator_iff]; apply le_antisymm
    · intro B hB
      refine le_iff_mem_imp_mem.mp le_sup_right (Order.Ideal.mem_principal.mpr ?_)
      rintro ⟨i⟩ hiB
      match i with
      | ⟨0, _⟩ => exact Set.mem_singleton _
      | ⟨1, _⟩ => exact False.elim (h0_lt_1.not_ge ((mem_pcfLeIdeal_iff_pcfSetOn.mp hB) _
          ⟨pure ⟨1⟩, hiB,
            hasUltrafilterTrueCofinality_pure (fun j ↦ (ha_reg j).pos) (ha_reg ⟨1⟩)⟩))
    · refine sup_le (pcfLtIdeal_le_pcfLeIdeal a _) ?_
      rw [Order.Ideal.principal_le_iff, mem_pcfLeIdeal_iff]
      intro U hU μ hUμ
      obtain ⟨⟨i⟩, rfl⟩ := Ultrafilter.eq_pure_of_finite U
      rw [show (⟨i⟩ : ULift.{u} (Fin 2)) = ⟨0⟩ from Set.mem_singleton_iff.mp hU] at hUμ
      exact (hUμ.unique (hasUltrafilterTrueCofinality_pure
        (fun j ↦ (ha_reg j).pos) (ha_reg ⟨0⟩))).le
  have hgen1 : IsPcfGenerator a (ℵ_ 1 : Cardinal.{u}) Set.univ := by
    rw [isPcfGenerator_iff]
    refine le_antisymm (fun B _ ↦
        le_iff_mem_imp_mem.mp le_sup_right (Order.Ideal.mem_principal.mpr (Set.subset_univ B)))
      (sup_le (pcfLtIdeal_le_pcfLeIdeal a _) ?_)
    rw [Order.Ideal.principal_le_iff, mem_pcfLeIdeal_iff_pcfSetOn, pcfSetOn_univ, hpcf]
    rintro μ (rfl | rfl); exacts [h0_lt_1.le, le_rfl]
  have hmax : IsGreatest (pcfSet a) (ℵ_ 1 : Cardinal.{u}) := by
    rw [hpcf]; exact ⟨Or.inr rfl, fun μ h ↦ h.elim (· ▸ h0_lt_1.le) (· ▸ le_rfl)⟩
  exact ⟨hprog, hpcf, hgen0, hgen1, hmax⟩

/-- Positive exact-upper-bound witness: for any regular cardinal `κ`, the identity enumeration of
`κ.ord.ToType` has the constant function `κ.ord` as an exact upper bound modulo `⊥` on `PUnit`.
-/
theorem isExactUpperBoundModIdeal_id_bot_punit {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsExactUpperBoundModIdeal (⊥ : Order.Ideal (Set PUnit.{u + 1}))
      (fun (x : κ.ord.ToType) (_ : PUnit.{u + 1}) ↦ (Ordinal.ToType.toOrd x).val)
      (fun _ : PUnit.{u + 1} ↦ κ.ord) := by
  refine ⟨fun x ↦ Order.Ideal.idealLt_of_lt _ fun _ ↦
      (Ordinal.ToType.toOrd x).property, fun h hh ↦ ?_⟩
  have hlt : h PUnit.unit < κ.ord := by
    rw [Order.Ideal.idealLt_iff, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal] at hh
    exact not_not.mp fun hn ↦ hh hn
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_toType_of_isRegular hκ
  obtain ⟨y, hy⟩ := exists_gt (Ordinal.ToType.mk ⟨h PUnit.unit, hlt⟩)
  exact ⟨y, Order.Ideal.idealLt_of_lt _ fun ⟨⟩ ↦
    (by simpa only [OrderIso.symm_apply_apply] using Ordinal.ToType.mk.symm.strictMono hy :
      (⟨h PUnit.unit, hlt⟩ : Set.Iio κ.ord) < Ordinal.ToType.toOrd y)⟩

/-- Sharpness witness: the zero function is never an exact upper bound modulo a proper ideal for
any nonempty family. -/
theorem not_isExactUpperBoundModIdeal_zero {ι δ : Type*} [Nonempty δ]
    {J : Order.Ideal (Set ι)} (hJ : J.IsProper) (f : δ → ι → Ordinal.{u}) :
    ¬ IsExactUpperBoundModIdeal J f (fun _ : ι ↦ (0 : Ordinal.{u})) := by
  intro hg
  exact hg.zero_idealLt.irrefl hJ (fun _ ↦ 0)

/-- Sharpness witness: `0` never belongs to `pcfSet a` (regularity is essential). -/
theorem zero_notMem_pcfSet {ι : Type u} (a : ι → Cardinal.{u}) :
    (0 : Cardinal.{u}) ∉ pcfSet a :=
  fun h ↦ (isRegular_of_mem_pcfSet h).pos.ne' rfl

/-- Sharpness witness: a family containing `0` is never a progressive regular family. -/
theorem not_isProgressiveRegularFamily_const_zero :
    ¬ IsProgressiveRegularFamily (fun _ : PUnit.{u + 1} ↦ (0 : Cardinal.{u})) :=
  fun h ↦ (h.pos PUnit.unit).ne' rfl

end Witnesses

end SetTheory.WadgeMeasurablePcfGen

end
