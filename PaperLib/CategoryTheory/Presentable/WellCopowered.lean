module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Subobject.WellPowered

import PaperLib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Well-Copoweredness, Completeness, and Exactness of Filtered Colimits

This module establishes three foundational structural theorems of Adámek and Rosický for locally
presentable and locally finitely presentable categories under standard Lean axioms:

1. **Well-copoweredness**: in any locally `κ`-presentable category `C` (`κ : Cardinal.{w}`
   regular), the opposite subobject poset `Subobject X` of every object `X : Cᵒᵖ` is `w`-small.
   Consequently, every locally presentable category is well-copowered (`WellPowered.{v} Cᵒᵖ`).
2. **Completeness**: every locally `κ`-presentable category, every locally presentable category,
   and every locally finitely presentable category admits all small limits
   (`HasLimitsOfSize.{v, v} C`), obtained by combining cocompleteness, well-copoweredness, and a
   small strong generator with the Special Adjoint Functor Theorem.
3. **Exactness of filtered colimits**: in every locally finitely presentable category `C`, the
   colimit functor `colim : (J ⥤ C) ⥤ C` indexed by any small filtered category `J` preserves all
   finite limits.

We also provide concrete intended-domain witnesses on `Type u` and the two-sorted functor category
`Discrete (ULift.{u} Bool) ⥤ Type u`, including non-degeneracy (`Nontrivial`) of quotient posets.

## Main declarations

- `CategoryTheory.small_subobject_op_of_isCardinalLocallyPresentable`,
  `CategoryTheory.small_subobject_op_of_isLocallyPresentable`,
  `CategoryTheory.wellCopowered_of_isCardinalLocallyPresentable`,
  `CategoryTheory.wellCopowered_of_isLocallyPresentable`: smallness of opposite subobject posets
  and well-copoweredness of locally presentable categories.
- `CategoryTheory.hasLimits_of_isCardinalLocallyPresentable`,
  `CategoryTheory.hasLimits_of_isLocallyPresentable`,
  `CategoryTheory.hasLimits_of_isLocallyFinitelyPresentable`: completeness of locally presentable
  and locally finitely presentable categories.
- `CategoryTheory.preservesFiniteLimits_colim_of_isLocallyFinitelyPresentable`: filtered colimits
  commute with finite limits in locally finitely presentable categories.
- `CategoryTheory.wellCopowered_type`, `CategoryTheory.nontrivial_subobject_op_ulift_bool`,
  `CategoryTheory.wellCopowered_discrete_bool_functor_type`,
  `CategoryTheory.preservesFiniteLimits_colim_discrete_bool_functor_type`: concrete witnesses on
  `Type u` and `Discrete (ULift.{u} Bool) ⥤ Type u`.

## References

* Luca Reggio, *On implicit operations and balanced categories*, arXiv:2609.15626 (2026) (source
  licensed under CC BY 4.0).
-/

public section

universe w v u

namespace CategoryTheory

open Limits Opposite

section WellCopoweredAndComplete

section Aux

private lemma isCardinalFiltered_ord_toType (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalFiltered κ.ord.ToType κ := by
  let e : Set.Iio κ.ord ≃o κ.ord.ToType := Ordinal.ToType.mk
  refine isCardinalFiltered_preorder κ.ord.ToType κ fun J f hJ ↦ ?_
  have hcard : Cardinal.mk J < κ.ord.cof := by
    rwa [Cardinal.IsRegular.cof_ord Fact.out]
  let g : J → Ordinal.{w} := fun j ↦ (e.symm (f j)).val
  have hb : ⨆ j, g j < κ.ord := Ordinal.iSup_lt_of_lt_cof hcard fun j ↦ (e.symm (f j)).property
  refine ⟨e ⟨⨆ j, g j, hb⟩, fun j ↦ ?_⟩
  have hle : e.symm (f j) ≤ ⟨⨆ i, g i, hb⟩ :=
    Subtype.mk_le_mk.2 (le_ciSup Ordinal.bddAbove_of_small j)
  simpa using e.monotone hle

private lemma hasCardinalLT_ord_toType {μ ν : Cardinal.{w}} (hμν : μ < ν) :
    HasCardinalLT μ.ord.ToType ν := by
  rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord]
  exact hμν

open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT in
private lemma isCardinalPresentable_colimit_subset {C : Type u} [Category.{v} C]
    {μ ν : Cardinal.{w}} [Fact μ.IsRegular] [Fact ν.IsRegular]
    [IsCardinalAccessibleCategory C μ]
    (hμν : μ ≤ ν) {X : C} {J : Type w} [PartialOrder J]
    (p : (isCardinalPresentable C μ).ColimitOfShape J X)
    (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT μ ν J)) :
    IsCardinalPresentable (colimit μ ν p A) ν := by
  have _ (k : A.val) : IsCardinalPresentable
      ((A.val.subtypeVal_monotone.functor ⋙ p.diag).obj k) ν :=
    have _ : IsCardinalPresentable (p.diag.obj k.val) μ := p.prop_diag_obj k.val
    isCardinalPresentable_of_le (p.diag.obj k.val) hμν
  have hA_arrow : HasCardinalLT (Arrow A.val) ν :=
    (hasCardinalLT_arrow_iff_of_isThin A.val ν (Cardinal.IsRegular.aleph0_le Fact.out)).2 A.prop.2
  exact isCardinalPresentable_of_isColimit _
    (Limits.colimit.isColimit (A.val.subtypeVal_monotone.functor ⋙ p.diag)) ν hA_arrow

open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT in
private lemma hasCardinalLT_hom_colimit {C : Type u} [Category.{v} C]
    {μ ν θ : Cardinal.{w}} [Fact μ.IsRegular] [Fact ν.IsRegular]
    [IsCardinalLocallyPresentable C μ]
    (hθν : θ ≤ ν)
    {ι₀ : Type w} {B₀ : ι₀ → C}
    (hB₀ : isCardinalPresentable C μ = (ObjectProperty.ofObj B₀).isoClosure)
    {G : C} [IsCardinalPresentable G μ]
    (hG : ∀ k : ι₀, HasCardinalLT (G ⟶ B₀ k) θ)
    {Z : C} {J : Type w} [PartialOrder J]
    (p : (isCardinalPresentable C μ).ColimitOfShape J Z)
    (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT μ ν J)) :
    HasCardinalLT (G ⟶ colimit μ ν p A) ν := by
  have hdom (a : A.val) : HasCardinalLT (G ⟶ p.diag.obj a.val) ν := by
    obtain ⟨_, ⟨k⟩, ⟨e⟩⟩ : (ObjectProperty.ofObj B₀).isoClosure (p.diag.obj a.val) :=
      hB₀ ▸ p.prop_diag_obj a.val
    let eqv : (G ⟶ p.diag.obj a.val) ≃ (G ⟶ B₀ k) :=
      { toFun f := f ≫ e.hom, invFun f := f ≫ e.inv,
        left_inv f := by simp, right_inv f := by simp }
    exact ((hasCardinalLT_iff_of_equiv eqv θ).2 (hG k)).of_le hθν
  have _ : IsCardinalFiltered A.val μ := A.prop.1
  have _ : HasColimitsOfShape A.val C := HasCardinalFilteredColimits.hasColimitsOfShape C μ A.val
  refine (hasCardinalLT_sigma _ ν A.prop.2 hdom).of_surjective
    (fun x ↦ x.2 ≫ colimit.ι μ ν p A x.1.val x.1.property) fun l ↦ ?_
  obtain ⟨a, f₀, hf₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit μ
    (Limits.colimit.isColimit (A.val.subtypeVal_monotone.functor ⋙ p.diag)) l
  exact ⟨⟨a, f₀⟩, hf₀⟩

open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT in
private lemma exists_witness_of_comp_π_eq {C : Type u} [Category.{v} C]
    {μ ν : Cardinal.{w}} [Fact μ.IsRegular]
    [IsCardinalLocallyPresentable C μ]
    {G : C} [IsCardinalPresentable G μ]
    {Y : C} {J : Type w} [PartialOrder J] [IsCardinalFiltered J μ]
    (pY : (isCardinalPresentable C μ).ColimitOfShape J Y)
    (B : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT μ ν J))
    (u v : G ⟶ colimit μ ν pY B)
    (huv : u ≫ colimit.π μ ν pY B = v ≫ colimit.π μ ν pY B) :
    ∃ jw : J, ∀ (C' : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT μ ν J))
      (hBC : B ≤ C'), jw ∈ C'.val →
        u ≫ colimit.map μ ν pY hBC = v ≫ colimit.map μ ν pY hBC := by
  have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J μ
  have _ : IsCardinalFiltered B.val μ := B.prop.1
  have _ : HasColimitsOfShape B.val C := HasCardinalFilteredColimits.hasColimitsOfShape C μ B.val
  obtain ⟨a₁, u₁, hu₁⟩ := IsCardinalPresentable.exists_hom_of_isColimit μ
    (Limits.colimit.isColimit (B.val.subtypeVal_monotone.functor ⋙ pY.diag)) u
  obtain ⟨a₂, v₂, hv₂⟩ := IsCardinalPresentable.exists_hom_of_isColimit μ
    (Limits.colimit.isColimit (B.val.subtypeVal_monotone.functor ⋙ pY.diag)) v
  let a : J := IsFiltered.max a₁.val a₂.val
  let u' : G ⟶ pY.diag.obj a := u₁ ≫ pY.diag.map (IsFiltered.leftToMax a₁.val a₂.val)
  let v' : G ⟶ pY.diag.obj a := v₂ ≫ pY.diag.map (IsFiltered.rightToMax a₁.val a₂.val)
  have hu₁' : u = u₁ ≫ colimit.ι μ ν pY B a₁.val a₁.property := hu₁.symm
  have hv₂' : v = v₂ ≫ colimit.ι μ ν pY B a₂.val a₂.property := hv₂.symm
  have heq_a : u' ≫ pY.ι.app a = v' ≫ pY.ι.app a := by
    calc
      u' ≫ pY.ι.app a = u₁ ≫ pY.ι.app a₁.val := by simp [u', pY.w]
      _ = u ≫ colimit.π μ ν pY B := by
        rw [hu₁', Category.assoc,
          Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.ι_π]
      _ = v ≫ colimit.π μ ν pY B := huv
      _ = v₂ ≫ pY.ι.app a₂.val := by
        rw [hv₂', Category.assoc,
          Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.ι_π]
      _ = v' ≫ pY.ι.app a := by simp [v', pY.w]
  obtain ⟨jw, w, hw⟩ := IsCardinalPresentable.exists_eq_of_isColimit' μ pY.isColimit u' v' heq_a
  have ha₁_jw : a₁.val ≤ jw := (leOfHom (IsFiltered.leftToMax a₁.val a₂.val)).trans (leOfHom w)
  have ha₂_jw : a₂.val ≤ jw := (leOfHom (IsFiltered.rightToMax a₁.val a₂.val)).trans (leOfHom w)
  refine ⟨jw, fun C' hBC hjw ↦ ?_⟩
  have _ : IsCardinalFiltered C'.val μ := C'.prop.1
  have _ : HasColimitsOfShape C'.val C :=
    HasCardinalFilteredColimits.hasColimitsOfShape C μ C'.val
  have h1 : u' ≫ pY.diag.map w = u₁ ≫ pY.diag.map (homOfLE ha₁_jw) := by
    dsimp [u']; rw [Category.assoc, ← pY.diag.map_comp]; rfl
  have h2 : v' ≫ pY.diag.map w = v₂ ≫ pY.diag.map (homOfLE ha₂_jw) := by
    dsimp [v']; rw [Category.assoc, ← pY.diag.map_comp]; rfl
  have hw₁ : pY.diag.map (homOfLE ha₁_jw) ≫ colimit.ι μ ν pY C' jw hjw =
      colimit.ι μ ν pY C' a₁.val (hBC a₁.property) :=
    Limits.colimit.w (C'.val.subtypeVal_monotone.functor ⋙ pY.diag)
      (homOfLE ha₁_jw : (⟨a₁.val, hBC a₁.property⟩ : C'.val) ⟶ ⟨jw, hjw⟩)
  have hw₂ : pY.diag.map (homOfLE ha₂_jw) ≫ colimit.ι μ ν pY C' jw hjw =
      colimit.ι μ ν pY C' a₂.val (hBC a₂.property) :=
    Limits.colimit.w (C'.val.subtypeVal_monotone.functor ⋙ pY.diag)
      (homOfLE ha₂_jw : (⟨a₂.val, hBC a₂.property⟩ : C'.val) ⟶ ⟨jw, hjw⟩)
  calc
    u ≫ colimit.map μ ν pY hBC
      = (u₁ ≫ colimit.ι μ ν pY B a₁.val a₁.property) ≫ colimit.map μ ν pY hBC := by rw [← hu₁']
    _ = u₁ ≫ colimit.ι μ ν pY C' a₁.val (hBC a₁.property) := by
      rw [Category.assoc, Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.ι_map]
    _ = u₁ ≫ pY.diag.map (homOfLE ha₁_jw) ≫ colimit.ι μ ν pY C' jw hjw := by rw [hw₁]
    _ = (u₁ ≫ pY.diag.map (homOfLE ha₁_jw)) ≫ colimit.ι μ ν pY C' jw hjw := by
      rw [Category.assoc]
    _ = (u' ≫ pY.diag.map w) ≫ colimit.ι μ ν pY C' jw hjw := by rw [h1]
    _ = (v' ≫ pY.diag.map w) ≫ colimit.ι μ ν pY C' jw hjw := by rw [hw]
    _ = (v₂ ≫ pY.diag.map (homOfLE ha₂_jw)) ≫ colimit.ι μ ν pY C' jw hjw := by rw [h2]
    _ = v₂ ≫ pY.diag.map (homOfLE ha₂_jw) ≫ colimit.ι μ ν pY C' jw hjw := by
      rw [Category.assoc]
    _ = v₂ ≫ colimit.ι μ ν pY C' a₂.val (hBC a₂.property) := by rw [hw₂]
    _ = (v₂ ≫ colimit.ι μ ν pY B a₂.val a₂.property) ≫ colimit.map μ ν pY hBC := by
      rw [Category.assoc, Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.ι_map]
    _ = v ≫ colimit.map μ ν pY hBC := by rw [← hv₂']

open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT in
private lemma exists_mono_subset_of_isCardinalLocallyPresentable {C : Type u} [Category.{v} C]
    {μ θ ν : Cardinal.{w}} [Fact μ.IsRegular] [Fact ν.IsRegular]
    [IsCardinalLocallyPresentable C μ]
    (hμν : Cardinal.SharplyLT μ ν) (hθν : θ ≤ ν)
    {P : ObjectProperty C} (hP_gen : P.IsStrongGenerator)
    {ι : Type w} (eι : ι ≃ Subtype P) (hg_pres : ∀ i : ι, IsCardinalPresentable (eι i).val μ)
    (hι_θ : HasCardinalLT ι θ)
    {ι₀ : Type w} {B₀ : ι₀ → C}
    (hB₀ : isCardinalPresentable C μ = (ObjectProperty.ofObj B₀).isoClosure)
    (hG_B₀ : ∀ (i : ι) (k : ι₀), HasCardinalLT ((eι i).val ⟶ B₀ k) θ)
    {Y : C} {J : Type w} [PartialOrder J] [IsCardinalFiltered J μ]
    (pY : (isCardinalPresentable C μ).ColimitOfShape J Y)
    (S_start : Set J) (hS_start : HasCardinalLT S_start ν) :
    ∃ A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT μ ν J),
      S_start ⊆ A.val ∧ Mono (colimit.π μ ν pY A) := by
  let g : ι → C := fun i ↦ (eι i).val
  let I := Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT μ ν J)
  have hν_inf : Cardinal.aleph0 ≤ ν := Cardinal.IsRegular.aleph0_le Fact.out
  have hord_lt : HasCardinalLT μ.ord.ToType ν := hasCardinalLT_ord_toType hμν.lt
  let enlarge (S : Set J) (hS : HasCardinalLT S ν) : I :=
    ⟨(hμν.exists_isCardinalFiltered_set S hS).choose,
      (hμν.exists_isCardinalFiltered_set S hS).choose_spec.2.1,
      (hμν.exists_isCardinalFiltered_set S hS).choose_spec.2.2⟩
  have subset_enlarge (S : Set J) (hS : HasCardinalLT S ν) : S ⊆ (enlarge S hS).val :=
    (hμν.exists_isCardinalFiltered_set S hS).choose_spec.1
  let hWitness (i : ι) (B : I) (u v : g i ⟶ colimit μ ν pY B) : Prop :=
    u ≫ colimit.π μ ν pY B = v ≫ colimit.π μ ν pY B
  have hstep_ex (B : I) :
      ∃ (C' : I) (hBC : B ≤ C'),
        ∀ (i : ι) (u v : g i ⟶ colimit μ ν pY B),
          hWitness i B u v → u ≫ colimit.map μ ν pY hBC = v ≫ colimit.map μ ν pY hBC := by
    let Pairs := { q : Σ i : ι, (g i ⟶ colimit μ ν pY B) × (g i ⟶ colimit μ ν pY B) //
      hWitness q.1 B q.2.1 q.2.2 }
    have hPairs_ν : HasCardinalLT Pairs ν := by
      refine (hasCardinalLT_sigma _ ν (hι_θ.of_le hθν) fun i ↦ ?_).of_injective
        Subtype.val Subtype.val_injective
      have _ : IsCardinalPresentable (g i) μ := hg_pres i
      have hHomB := hasCardinalLT_hom_colimit hθν hB₀ (hG_B₀ i) pY B
      exact hasCardinalLT_prod hν_inf hHomB hHomB
    have hex_q (q : Pairs) :
        ∃ jw : J, ∀ (C' : I) (hBC : B ≤ C'), jw ∈ C'.val →
          q.val.2.1 ≫ colimit.map μ ν pY hBC = q.val.2.2 ≫ colimit.map μ ν pY hBC := by
      have _ : IsCardinalPresentable (g q.val.1) μ := hg_pres q.val.1
      exact exists_witness_of_comp_π_eq pY B q.val.2.1 q.val.2.2 q.property
    choose jw hjw using hex_q
    have hS : HasCardinalLT (B.val ∪ Set.range jw : Set J) ν :=
      hasCardinalLT_union hν_inf B.prop.2
        (hPairs_ν.of_surjective _ Set.rangeFactorization_surjective)
    let C' : I := enlarge (B.val ∪ Set.range jw) hS
    refine ⟨C', Set.subset_union_left.trans (subset_enlarge _ hS), fun i u v huv ↦ ?_⟩
    exact hjw ⟨⟨i, u, v⟩, huv⟩ C' (Set.subset_union_left.trans (subset_enlarge _ hS))
      ((subset_enlarge _ hS) (Or.inr ⟨⟨⟨i, u, v⟩, huv⟩, rfl⟩))
  choose step hle_step hcoeq_step using hstep_ex
  let A₀ : I := enlarge S_start hS_start
  have hU_lt (α : μ.ord.ToType) (rec : ∀ β < α, I) :
      HasCardinalLT (A₀.val ∪ ⋃ (β : { γ : μ.ord.ToType // γ < α }),
          (rec β.val β.property).val : Set J)
        ν :=
    hasCardinalLT_union hν_inf A₀.prop.2
      (hasCardinalLT_iUnion _ (hord_lt.of_injective Subtype.val Subtype.val_injective)
        fun β ↦ (rec β.val β.property).prop.2)
  let preStage (α : μ.ord.ToType) (rec : ∀ β < α, I) : I :=
    enlarge (A₀.val ∪ ⋃ (β : { γ : μ.ord.ToType // γ < α }), (rec β.val β.property).val)
        (hU_lt α rec)
  let chain : μ.ord.ToType → I := WellFoundedLT.fix fun α rec ↦ step (preStage α rec)
  let B (α : μ.ord.ToType) : I := preStage α fun β _ ↦ chain β
  have hchain_eq (α : μ.ord.ToType) : chain α = step (B α) := WellFoundedLT.fix_eq _ α
  have hA₀_le_B (α : μ.ord.ToType) : A₀ ≤ B α :=
    fun _ hx ↦ subset_enlarge _ (hU_lt α fun β _ ↦ chain β) (Or.inl hx)
  have hB_le_chain (α : μ.ord.ToType) : B α ≤ chain α := by rw [hchain_eq α]; exact hle_step (B α)
  have hlt_le {β α : μ.ord.ToType} (hβα : β < α) : chain β ≤ B α :=
    fun _ hx ↦ subset_enlarge _ (hU_lt α fun γ _ ↦ chain γ)
      (Or.inr (Set.mem_iUnion.2 ⟨⟨β, hβα⟩, hx⟩))
  have hchain_mono : Monotone chain := fun β α hβα ↦ by
    obtain hlt | rfl := hβα.lt_or_eq
    · exact (hlt_le hlt).trans (hB_le_chain α)
    · exact le_rfl
  let AstarSet : Set J := ⋃ (α : μ.ord.ToType), (chain α).val
  have _ : IsCardinalFiltered μ.ord.ToType μ := isCardinalFiltered_ord_toType μ
  have hAstar_filt : IsCardinalFiltered AstarSet μ := by
    refine isCardinalFiltered_preorder AstarSet μ fun K f hK ↦ ?_
    rw [← hasCardinalLT_iff_cardinal_mk_lt] at hK
    choose αk hαk using fun (k : K) ↦ Set.mem_iUnion.1 (f k).property
    let αtop : μ.ord.ToType := IsCardinalFiltered.max (κ := μ) αk hK
    have hmem_top (k : K) : (f k).val ∈ (chain αtop).val :=
      hchain_mono (leOfHom (IsCardinalFiltered.toMax (κ := μ) αk hK k)) (hαk k)
    have _ : IsCardinalFiltered (chain αtop).val μ := (chain αtop).prop.1
    let g' : K → (chain αtop).val := fun k ↦ ⟨(f k).val, hmem_top k⟩
    exact ⟨⟨(IsCardinalFiltered.max (κ := μ) g' hK).val,
        Set.subset_iUnion (fun α ↦ (chain α).val) αtop
          (IsCardinalFiltered.max (κ := μ) g' hK).property⟩,
      fun k ↦ leOfHom (IsCardinalFiltered.toMax (κ := μ) g' hK k)⟩
  let Astar : I :=
    ⟨AstarSet, hAstar_filt, hasCardinalLT_iUnion _ hord_lt fun α ↦ (chain α).prop.2⟩
  have hchain_le_Astar (α : μ.ord.ToType) : chain α ≤ Astar :=
    Set.subset_iUnion (fun γ ↦ (chain γ).val) α
  have hB_le_Astar (α : μ.ord.ToType) : B α ≤ Astar := (hB_le_chain α).trans (hchain_le_Astar α)
  have hne : Nonempty μ.ord.ToType :=
    Cardinal.nonempty_ord_toType (Cardinal.IsRegular.ne_zero Fact.out)
  have hA₀_le_Astar : A₀ ≤ Astar := (hA₀_le_B hne.some).trans (hB_le_Astar hne.some)
  refine ⟨Astar, (subset_enlarge S_start hS_start).trans hA₀_le_Astar, ?_⟩
  rw [hP_gen.isSeparating.mono_iff]
  intro G hG u v huv
  let i : ι := eι.symm ⟨G, hG⟩
  have hGi : g i = G := congrArg Subtype.val (eι.apply_symm_apply ⟨G, hG⟩)
  have _ : IsCardinalPresentable (g i) μ := hg_pres i
  have _ : IsCardinalFiltered Astar.val μ := Astar.prop.1
  have _ : HasColimitsOfShape Astar.val C :=
    HasCardinalFilteredColimits.hasColimitsOfShape C μ Astar.val
  let u₀ : g i ⟶ colimit μ ν pY Astar := eqToHom hGi ≫ u
  let v₀ : g i ⟶ colimit μ ν pY Astar := eqToHom hGi ≫ v
  have huv₀ : u₀ ≫ colimit.π μ ν pY Astar = v₀ ≫ colimit.π μ ν pY Astar := by simp [u₀, v₀, huv]
  suffices h0 : u₀ = v₀ from (cancel_epi (eqToHom hGi)).1 h0
  obtain ⟨a, l₀, hl₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit μ
    (Limits.colimit.isColimit (Astar.val.subtypeVal_monotone.functor ⋙ pY.diag)) u₀
  obtain ⟨b, m₀, hm₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit μ
    (Limits.colimit.isColimit (Astar.val.subtypeVal_monotone.functor ⋙ pY.diag)) v₀
  obtain ⟨αa, hαa⟩ := Set.mem_iUnion.1 a.property
  obtain ⟨αb, hαb⟩ := Set.mem_iUnion.1 b.property
  have _ : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le Fact.out)
  let β : μ.ord.ToType := Order.succ (max αa αb)
  have _ : IsCardinalFiltered (B β).val μ := (B β).prop.1
  have _ : HasColimitsOfShape (B β).val C :=
    HasCardinalFilteredColimits.hasColimitsOfShape C μ (B β).val
  have _ : IsCardinalFiltered (step (B β)).val μ := (step (B β)).prop.1
  have _ : HasColimitsOfShape (step (B β)).val C :=
    HasCardinalFilteredColimits.hasColimitsOfShape C μ (step (B β)).val
  have _ : IsCardinalFiltered (chain β).val μ := (chain β).prop.1
  have _ : HasColimitsOfShape (chain β).val C :=
    HasCardinalFilteredColimits.hasColimitsOfShape C μ (chain β).val
  have ha_B : a.val ∈ (B β).val := hlt_le (Order.lt_succ_of_le (le_max_left αa αb)) hαa
  have hb_B : b.val ∈ (B β).val := hlt_le (Order.lt_succ_of_le (le_max_right αa αb)) hαb
  let uβ : g i ⟶ colimit μ ν pY (B β) :=
    (l₀ : g i ⟶ pY.diag.obj a.val) ≫ colimit.ι μ ν pY (B β) a.val ha_B
  let vβ : g i ⟶ colimit μ ν pY (B β) :=
    (m₀ : g i ⟶ pY.diag.obj b.val) ≫ colimit.ι μ ν pY (B β) b.val hb_B
  have huβ : uβ ≫ colimit.map μ ν pY (hB_le_Astar β) = u₀ := by
    dsimp [uβ]
    rw [Category.assoc, Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.ι_map]
    exact hl₀
  have hvβ : vβ ≫ colimit.map μ ν pY (hB_le_Astar β) = v₀ := by
    dsimp [vβ]
    rw [Category.assoc, Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.ι_map]
    exact hm₀
  have hwit : hWitness i (B β) uβ vβ := by
    dsimp [hWitness]
    rw [← Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.map_π μ ν pY
      (hB_le_Astar β), ← Category.assoc, ← Category.assoc, huβ, hvβ, huv₀]
  have hcoeq := hcoeq_step (B β) i uβ vβ hwit
  let e_eq : colimit μ ν pY (step (B β)) ⟶ colimit μ ν pY (chain β) :=
    colimit.map μ ν pY (by rw [hchain_eq β])
  have hmap_comp :
      colimit.map μ ν pY (hle_step (B β)) ≫ e_eq ≫ colimit.map μ ν pY (hchain_le_Astar β) =
        colimit.map μ ν pY (hB_le_Astar β) :=
    Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.hom_ext μ ν pY
      fun j hj ↦ by simp [e_eq]
  simp only [← huβ, ← hvβ, ← hmap_comp, ← Category.assoc, hcoeq]

private lemma isCardinalFiltered_ici {J : Type w} [PartialOrder J] {μ : Cardinal.{w}}
    [Fact μ.IsRegular] [IsCardinalFiltered J μ] (j₀ : J) :
    IsCardinalFiltered (Set.Ici j₀) μ := by
  have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J μ
  refine isCardinalFiltered_preorder (Set.Ici j₀) μ fun K f hK ↦ ?_
  rw [← hasCardinalLT_iff_cardinal_mk_lt] at hK
  let m₁ : J := IsCardinalFiltered.max (κ := μ) (fun k ↦ (f k).val) hK
  let m : J := IsFiltered.max j₀ m₁
  refine ⟨⟨m, leOfHom (IsFiltered.leftToMax j₀ m₁)⟩, fun k ↦ ?_⟩
  exact (leOfHom (IsCardinalFiltered.toMax (κ := μ) (fun k ↦ (f k).val) hK k)).trans
    (leOfHom (IsFiltered.rightToMax j₀ m₁))

private lemma final_ici_functor {J : Type w} [PartialOrder J] [IsFiltered J] (j₀ : J)
    [IsFiltered (Set.Ici j₀)] :
    (Set.Ici j₀).subtypeVal_monotone.functor.Final := by
  rw [Functor.final_iff_of_isFiltered]
  exact ⟨fun d ↦ ⟨⟨IsFiltered.max j₀ d, leOfHom (IsFiltered.leftToMax j₀ d)⟩,
    ⟨IsFiltered.rightToMax j₀ d⟩⟩, fun _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩⟩

private lemma exists_next_epi_index {C : Type u} [Category.{v} C]
    {μ : Cardinal.{w}} [Fact μ.IsRegular] [IsCardinalLocallyPresentable C μ]
    {X Y : C} (e : X ⟶ Y) [Epi e]
    {J : Type w} [PartialOrder J] [IsCardinalFiltered J μ]
    (pY : (isCardinalPresentable C μ).ColimitOfShape J Y)
    (j₀ : J) (e_diag : ∀ j : J, X ⟶ pY.diag.obj j)
    (he_map : ∀ {j k : J} (hjk : j ≤ k), e_diag j ≫ pY.diag.map (homOfLE hjk) = e_diag k)
    (he_ι : ∀ j : J, e_diag j ≫ pY.ι.app j = e) :
    ∀ k : J, ∃ (k' : J) (hkk' : k ≤ k'),
      ∀ {H : C} (a b : pY.diag.obj k' ⟶ H), e_diag k' ≫ a = e_diag k' ≫ b →
        pY.diag.map (homOfLE hkk') ≫ a = pY.diag.map (homOfLE hkk') ≫ b := by
  have _ : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink.{0, 0, w, w} C
  have _ : HasPushouts C := inferInstance
  have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J μ
  let Q : J ⥤ C :=
    { obj j := pushout (e_diag j) (e_diag j)
      map {j k} f := pushout.desc
        (pY.diag.map f ≫ pushout.inl (e_diag k) (e_diag k))
        (pY.diag.map f ≫ pushout.inr (e_diag k) (e_diag k))
        (by
          have hf : e_diag j ≫ pY.diag.map f = e_diag k := he_map (leOfHom f)
          rw [← Category.assoc, hf, ← Category.assoc, hf, pushout.condition])
      map_id j := by apply pushout.hom_ext <;> simp
      map_comp f g := by apply pushout.hom_ext <;> simp }
  let cQ : Cocone Q :=
    { pt := Y
      ι :=
        { app j := pushout.desc (pY.ι.app j) (pY.ι.app j) rfl
          naturality {j k} f := by apply pushout.hom_ext <;> simp [Q, pY.w] } }
  let s₁ (s : Cocone Q) : Cocone pY.diag :=
    { pt := s.pt
      ι :=
        { app j := pushout.inl (e_diag j) (e_diag j) ≫ s.ι.app j
          naturality {j k} f := by dsimp; rw [← s.w f]; simp [Q] } }
  let s₂ (s : Cocone Q) : Cocone pY.diag :=
    { pt := s.pt
      ι :=
        { app j := pushout.inr (e_diag j) (e_diag j) ≫ s.ι.app j
          naturality {j k} f := by dsimp; rw [← s.w f]; simp [Q] } }
  have hdesc_eq (s : Cocone Q) : pY.isColimit.desc (s₁ s) = pY.isColimit.desc (s₂ s) := by
    apply (cancel_epi e).1
    rw [← he_ι j₀, Category.assoc, Category.assoc,
      pY.isColimit.fac (s₁ s) j₀, pY.isColimit.fac (s₂ s) j₀]
    dsimp [s₁, s₂]
    rw [← Category.assoc, pushout.condition, Category.assoc]
  let hcQ : IsColimit cQ :=
    { desc s := pY.isColimit.desc (s₁ s)
      fac s j := by
        apply pushout.hom_ext
        · dsimp [cQ, s₁]
          rw [pushout.inl_desc_assoc, pY.isColimit.fac (s₁ s) j]
        · dsimp [cQ, s₂]
          rw [pushout.inr_desc_assoc, hdesc_eq s, pY.isColimit.fac (s₂ s) j]
      uniq s m hm := pY.isColimit.hom_ext fun j ↦ by
        rw [pY.isColimit.fac (s₁ s) j]
        dsimp [s₁]
        rw [← hm j]
        dsimp [cQ]
        rw [pushout.inl_desc_assoc] }
  intro k
  have _ : IsCardinalPresentable (pY.diag.obj k) μ := pY.prop_diag_obj k
  have hinl_inr :
      pushout.inl (e_diag k) (e_diag k) ≫ cQ.ι.app k =
        pushout.inr (e_diag k) (e_diag k) ≫ cQ.ι.app k := by
    dsimp [cQ]
    rw [pushout.inl_desc, pushout.inr_desc]
  obtain ⟨k', u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' μ hcQ _ _ hinl_inr
  have hu' :
      pY.diag.map u ≫ pushout.inl (e_diag k') (e_diag k') =
        pY.diag.map u ≫ pushout.inr (e_diag k') (e_diag k') := by
    simpa [Q] using hu
  have hu_eq : homOfLE (leOfHom u) = u := Subsingleton.elim _ _
  refine ⟨k', leOfHom u, fun {H} a b hab ↦ ?_⟩
  rw [hu_eq]
  simpa using hu' =≫ pushout.desc a b hab

open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT in
private lemma exists_isCardinalPresentable_of_epi {C : Type u} [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ] (X : C) :
    ∃ (ν' : Cardinal.{w}) (_ : Fact ν'.IsRegular),
      ∀ (Y : C) (e : X ⟶ Y) [Epi e], IsCardinalPresentable Y ν' := by
  obtain ⟨P, _, hP_gen, hP_pres⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C κ).1 inferInstance
  let ι : Type w := Shrink.{w} (Subtype P)
  let eι : ι ≃ Subtype P := (equivShrink.{w} (Subtype P)).symm
  have _ : IsPresentable.{w} X :=
    (isCardinalFilteredGenerator_isCardinalPresentable C κ).presentable X
  obtain ⟨μ₀, hμ₀_reg, _⟩ := ‹IsPresentable.{w} X›
  let aleph1 : Cardinal.{w} := Order.succ Cardinal.aleph0.{w}
  have haleph1_reg : aleph1.IsRegular := Cardinal.isRegular_succ le_rfl
  let μ : Cardinal.{w} := (κ ⊔ μ₀) ⊔ aleph1
  have _ : Fact μ.IsRegular :=
    ⟨max_rec' Cardinal.IsRegular
      (max_rec' Cardinal.IsRegular Fact.out hμ₀_reg.out) haleph1_reg⟩
  have hκμ : κ ≤ μ := (le_max_left κ μ₀).trans (le_max_left _ _)
  have hμ₀μ : μ₀ ≤ μ := (le_max_right κ μ₀).trans (le_max_left _ _)
  have hμ_gt : Cardinal.aleph0.{w} < μ :=
    (Order.lt_succ Cardinal.aleph0.{w}).trans_le (le_max_right _ _)
  have _ : IsCardinalPresentable X μ := isCardinalPresentable_of_le X hμ₀μ
  have _ : IsCardinalLocallyPresentable C μ := IsCardinalLocallyPresentable.of_le C hκμ
  have hg_pres (i : ι) : IsCardinalPresentable (eι i).val μ :=
    have _ : IsCardinalPresentable (eι i).val κ := hP_pres _ (eι i).property
    isCardinalPresentable_of_le (eι i).val hκμ
  obtain ⟨ι₀, B₀, hB₀⟩ :=
    ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w} (isCardinalPresentable C μ)
  let Ω : Type w := Σ (m : ι₀), Shrink.{w} (X ⟶ B₀ m)
  obtain ⟨θ, hθ_reg, hθ_all⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w}
    (Sum.elim (fun _ : Unit ↦ ι)
      (Sum.elim (fun _ : Unit ↦ Σ (i : ι) (k : ι₀), Shrink.{w} ((eι i).val ⟶ B₀ k))
        (fun _ : Unit ↦ Ω)))
  let _ : Fact θ.IsRegular := ⟨hθ_reg⟩
  have hι_θ : HasCardinalLT ι θ := hθ_all (Sum.inl ⟨⟩)
  have hHom_θ : HasCardinalLT (Σ (i : ι) (k : ι₀), Shrink.{w} ((eι i).val ⟶ B₀ k)) θ :=
    hθ_all (Sum.inr (Sum.inl ⟨⟩))
  have hΩ_θ : HasCardinalLT Ω θ := hθ_all (Sum.inr (Sum.inr ⟨⟩))
  have hG_B₀ (i : ι) (k : ι₀) : HasCardinalLT ((eι i).val ⟶ B₀ k) θ := by
    rw [hasCardinalLT_iff_of_equiv (equivShrink.{w} ((eι i).val ⟶ B₀ k)) θ]
    exact hHom_θ.of_injective (fun f ↦ ⟨i, k, f⟩) fun _ _ h ↦ by cases h; rfl
  obtain ⟨ν', _, hμν', hθν'⟩ := Cardinal.SharplyLT.exists_of_pair μ θ
  have hν'_inf : Cardinal.aleph0 ≤ ν' := Cardinal.IsRegular.aleph0_le Fact.out
  refine ⟨ν', inferInstance, fun Y e _ ↦ ?_⟩
  obtain ⟨J₀, _, _, ⟨p₀⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C μ).exists_colimitsOfShape Y
  obtain ⟨J₁, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ μ
  let p₁ : (isCardinalPresentable C μ).ColimitOfShape J₁ Y := p₀.reindex F
  have _ : IsFiltered J₁ := isFiltered_of_isCardinalFiltered J₁ μ
  obtain ⟨j₀, f₀, hf₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit μ p₁.isColimit e
  let J := Set.Ici j₀
  have _ : IsCardinalFiltered J μ := isCardinalFiltered_ici j₀
  have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J μ
  have _ : (Set.Ici j₀).subtypeVal_monotone.functor.Final := final_ici_functor j₀
  let pY : (isCardinalPresentable C μ).ColimitOfShape J Y :=
    { diag := (Set.Ici j₀).subtypeVal_monotone.functor ⋙ p₁.diag
      ι := Functor.whiskerLeft (Set.Ici j₀).subtypeVal_monotone.functor p₁.ι
      isColimit :=
        (Functor.Final.isColimitWhiskerEquiv (Set.Ici j₀).subtypeVal_monotone.functor
          { pt := Y, ι := p₁.ι }).invFun p₁.isColimit
      prop_diag_obj j := p₁.prop_diag_obj j.val }
  let botJ : J := ⟨j₀, Set.mem_Ici.2 le_rfl⟩
  let e_diag (j : J) : X ⟶ pY.diag.obj j := f₀ ≫ p₁.diag.map (homOfLE (Set.mem_Ici.1 j.property))
  have he_map {j k : J} (hjk : j ≤ k) : e_diag j ≫ pY.diag.map (homOfLE hjk) = e_diag k := by
    dsimp [e_diag, pY]
    rw [Category.assoc, ← p₁.diag.map_comp]
    rfl
  have he_ι (j : J) : e_diag j ≫ pY.ι.app j = e := by
    dsimp [e_diag, pY]
    rw [Category.assoc, p₁.w, hf₀]
  choose nextEpi hle_next hcoeq_next using
    exists_next_epi_index e pY botJ e_diag (fun hjk ↦ he_map hjk) he_ι
  let seq (j : J) : ℕ → J := fun n ↦ Nat.recOn n j fun _ ih ↦ nextEpi ih
  have hseq_mono (j : J) : Monotone (seq j) :=
    monotone_nat_of_le_succ fun n ↦ hle_next (seq j n)
  have hseq_uLift (j : J) : Monotone (fun n : ULift.{w} ℕ ↦ seq j n.down) :=
    fun _ _ hab ↦ hseq_mono j hab
  let K (j : J) : ULift.{w} ℕ ⥤ J := (hseq_uLift j).functor
  have _ : HasColimitsOfShape (ULift.{w} ℕ) C := HasColimitsOfSize.has_colimits_of_shape _
  let Z (j : J) : C := Limits.colimit (K j ⋙ pY.diag)
  let pZ (j : J) : X ⟶ Z j := e_diag j ≫ Limits.colimit.ι (K j ⋙ pY.diag) (ULift.up 0)
  let iZ (j : J) : Z j ⟶ Y :=
    Limits.colimit.desc (K j ⋙ pY.diag)
      { pt := Y
        ι :=
          { app n := pY.ι.app (seq j n.down)
            naturality {n₁ n₂} f := by
              dsimp [K]
              rw [Category.comp_id]
              exact pY.w ((K j).map f) } }
  have hpZ_eq (j : J) (n : ℕ) :
      pZ j = e_diag (seq j n) ≫ Limits.colimit.ι (K j ⋙ pY.diag) (ULift.up n) := by
    have h0n : (ULift.up 0 : ULift.{w} ℕ) ≤ ULift.up n := Nat.zero_le n
    dsimp [pZ]
    rw [← Limits.colimit.w (K j ⋙ pY.diag) (homOfLE h0n), ← Category.assoc]
    congr 1
    exact he_map (hseq_mono j (Nat.zero_le n))
  have hpZ_epi (j : J) : Epi (pZ j) := ⟨fun {H} a b hab ↦ by
    apply Limits.colimit.hom_ext
    intro ⟨n⟩
    let ι_succ := Limits.colimit.ι (K j ⋙ pY.diag) (ULift.up (n + 1))
    have hab_succ :
        e_diag (seq j (n + 1)) ≫ (ι_succ ≫ a) = e_diag (seq j (n + 1)) ≫ (ι_succ ≫ b) := by
      calc
        e_diag (seq j (n + 1)) ≫ (ι_succ ≫ a) = pZ j ≫ a := by
          rw [← Category.assoc, ← hpZ_eq j (n + 1)]
        _ = pZ j ≫ b := hab
        _ = e_diag (seq j (n + 1)) ≫ (ι_succ ≫ b) := by
          rw [hpZ_eq j (n + 1), Category.assoc]
    have hstep := hcoeq_next (seq j n) _ _ hab_succ
    have hn : (ULift.up n : ULift.{w} ℕ) ≤ ULift.up (n + 1) := Nat.le_succ n
    have hw_n := Limits.colimit.w (K j ⋙ pY.diag) (homOfLE hn)
    dsimp [K] at hw_n
    rw [← reassoc_of% hw_n, ← reassoc_of% hw_n]
    exact hstep⟩
  have hNat_lt : HasCardinalLT (ULift.{w} ℕ) μ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_uLift, Cardinal.mk_nat,
      Cardinal.lift_aleph0]
    exact hμ_gt
  have hArrow_lt : HasCardinalLT (Arrow (ULift.{w} ℕ)) μ :=
    (hasCardinalLT_arrow_iff_of_isThin (ULift.{w} ℕ) μ
      (Cardinal.IsRegular.aleph0_le Fact.out)).2 hNat_lt
  have hPres_Z (j : J) : ∃ m : ι₀, Nonempty (B₀ m ≅ Z j) := by
    have _ (n : ULift.{w} ℕ) : IsCardinalPresentable ((K j ⋙ pY.diag).obj n) μ :=
      pY.prop_diag_obj (seq j n.down)
    have hZ : IsCardinalPresentable (Z j) μ :=
      isCardinalPresentable_of_isColimit _ (Limits.colimit.isColimit (K j ⋙ pY.diag)) μ hArrow_lt
    obtain ⟨_, ⟨m⟩, ⟨iso⟩⟩ : (ObjectProperty.ofObj B₀).isoClosure (Z j) := hB₀ ▸ hZ
    exact ⟨m, ⟨iso.symm⟩⟩
  choose m_sub hIso_sub using hPres_Z
  let iso_sub (j : J) : B₀ (m_sub j) ≅ Z j := (hIso_sub j).some
  let p_sub (j : J) : X ⟶ B₀ (m_sub j) := pZ j ≫ (iso_sub j).inv
  let i_sub (j : J) : B₀ (m_sub j) ⟶ Y := (iso_sub j).hom ≫ iZ j
  have hp_sub_epi (j : J) : Epi (p_sub j) :=
    have _ : Epi (pZ j) := hpZ_epi j
    epi_comp (pZ j) (iso_sub j).inv
  have hpi_sub (j : J) : p_sub j ≫ i_sub j = e := by
    dsimp [p_sub, i_sub, pZ, iZ]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Limits.colimit.ι_desc]
    exact he_ι j
  let ψ (j : J) : Ω := ⟨m_sub j, equivShrink.{w} (X ⟶ B₀ (m_sub j)) (p_sub j)⟩
  choose jOfω hjOfω using fun (ω : Set.range ψ) ↦ ω.property
  have hcancel {m₁ m₂ : ι₀} {p₁ : X ⟶ B₀ m₁} {p₂ : X ⟶ B₀ m₂}
      {i₁ : B₀ m₁ ⟶ Y} {i₂ : B₀ m₂ ⟶ Y} [Epi p₁]
      (hm : m₁ = m₂)
      (hp_sh : HEq (equivShrink.{w} (X ⟶ B₀ m₁) p₁) (equivShrink.{w} (X ⟶ B₀ m₂) p₂))
      (hpi₁ : p₁ ≫ i₁ = p₂ ≫ i₂) :
      eqToHom (congrArg B₀ hm.symm) ≫ i₁ = i₂ := by
    subst hm
    have hp : p₁ = p₂ := (equivShrink.{w} (X ⟶ B₀ m₁)).injective (eq_of_heq hp_sh)
    subst hp
    simpa using (cancel_epi p₁).1 hpi₁
  let S₀ : Set J := {botJ} ∪ ⋃ (ω : Set.range ψ), Set.range (seq (jOfω ω))
  have hRange_ν' : HasCardinalLT (Set.range ψ) ν' :=
    (hΩ_θ.of_le hθν'.lt.le).of_injective Subtype.val Subtype.val_injective
  have hSeq_ν' (ω : Set.range ψ) : HasCardinalLT (Set.range (seq (jOfω ω))) ν' :=
    (hNat_lt.of_le hμν'.lt.le).of_surjective
      (fun n : ULift.{w} ℕ ↦ ⟨seq (jOfω ω) n.down, n.down, rfl⟩)
      fun ⟨_, n, hn⟩ ↦ ⟨ULift.up n, Subtype.ext hn⟩
  have hS₀_ν' : HasCardinalLT S₀ ν' :=
    hasCardinalLT_union hν'_inf (hasCardinalLT_of_finite _ ν' hν'_inf)
      (hasCardinalLT_iUnion _ hRange_ν' hSeq_ν')
  obtain ⟨Astar', hS₀_Astar', hMono_πStar'⟩ :=
    exists_mono_subset_of_isCardinalLocallyPresentable hμν' hθν'.lt.le hP_gen eι hg_pres hι_θ hB₀
      hG_B₀ pY S₀ hS₀_ν'
  have hmem_Astar' (ω : Set.range ψ) (n : ℕ) : seq (jOfω ω) n ∈ Astar'.val :=
    hS₀_Astar' (Or.inr (Set.mem_iUnion.2 ⟨ω, n, rfl⟩))
  have _ : IsCardinalFiltered Astar'.val μ := Astar'.prop.1
  have _ : HasColimitsOfShape Astar'.val C :=
    HasCardinalFilteredColimits.hasColimitsOfShape C μ Astar'.val
  let πStar : colimit μ ν' pY Astar' ⟶ Y := colimit.π μ ν' pY Astar'
  have hIso_πStar : IsIso πStar := by
    refine hP_gen.isIso_of_mono πStar fun G hG h ↦ ?_
    have _ : IsCardinalPresentable G κ := hP_pres G hG
    have _ : IsCardinalPresentable G μ := isCardinalPresentable_of_le G hκμ
    obtain ⟨j, h₁, hh₁⟩ := IsCardinalPresentable.exists_hom_of_isColimit μ pY.isColimit h
    let ω : Set.range ψ := ⟨ψ j, ⟨j, rfl⟩⟩
    have hm_eq : m_sub (jOfω ω) = m_sub j := congrArg Sigma.fst (hjOfω ω)
    let toStar : Z (jOfω ω) ⟶ colimit μ ν' pY Astar' :=
      Limits.colimit.desc (K (jOfω ω) ⋙ pY.diag)
        { pt := colimit μ ν' pY Astar'
          ι :=
            { app n := colimit.ι μ ν' pY Astar' (seq (jOfω ω) n.down) (hmem_Astar' ω n.down)
              naturality {n₁ n₂} f := by
                dsimp [K]
                rw [Category.comp_id]
                exact Limits.colimit.w (Astar'.val.subtypeVal_monotone.functor ⋙ pY.diag)
                  (homOfLE (hseq_uLift (jOfω ω) (leOfHom f)) :
                    (⟨seq (jOfω ω) n₁.down, hmem_Astar' ω n₁.down⟩ : Astar'.val) ⟶
                      ⟨seq (jOfω ω) n₂.down, hmem_Astar' ω n₂.down⟩) } }
    have htoStar_π : toStar ≫ πStar = iZ (jOfω ω) := by
      apply Limits.colimit.hom_ext
      intro n
      dsimp [toStar, πStar, iZ]
      rw [Limits.colimit.ι_desc_assoc, Limits.colimit.ι_desc,
        Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.ι_π]
    let ι₀_j : pY.diag.obj j ⟶ Z j := Limits.colimit.ι (K j ⋙ pY.diag) (ULift.up 0)
    let l : G ⟶ colimit μ ν' pY Astar' :=
      (h₁ ≫ ι₀_j ≫ (iso_sub j).inv) ≫
        eqToHom (congrArg B₀ hm_eq.symm) ≫ (iso_sub (jOfω ω)).hom ≫ toStar
    refine ⟨l, ?_⟩
    have _ : Epi (p_sub (jOfω ω)) := hp_sub_epi (jOfω ω)
    have hi_cast :
        eqToHom (congrArg B₀ hm_eq.symm) ≫ i_sub (jOfω ω) = i_sub j :=
      hcancel hm_eq (Sigma.mk.inj (hjOfω ω)).2 ((hpi_sub (jOfω ω)).trans (hpi_sub j).symm)
    calc
      l ≫ πStar = (h₁ ≫ ι₀_j ≫ (iso_sub j).inv) ≫
          eqToHom (congrArg B₀ hm_eq.symm) ≫ (iso_sub (jOfω ω)).hom ≫ (toStar ≫ πStar) := by
        simp [l, Category.assoc]
      _ = (h₁ ≫ ι₀_j ≫ (iso_sub j).inv) ≫
          (eqToHom (congrArg B₀ hm_eq.symm) ≫ i_sub (jOfω ω)) := by
        simp [htoStar_π, i_sub, Category.assoc]
      _ = h₁ ≫ ι₀_j ≫ ((iso_sub j).inv ≫ i_sub j) := by
        simp [hi_cast, Category.assoc]
      _ = h₁ ≫ pY.ι.app j := by
        dsimp [i_sub, ι₀_j, iZ]
        rw [Iso.inv_hom_id_assoc, Limits.colimit.ι_desc]
        rfl
      _ = h := hh₁
  have _ : IsCardinalPresentable (colimit μ ν' pY Astar') ν' :=
    isCardinalPresentable_colimit_subset hμν'.lt.le pY Astar'
  exact isCardinalPresentable_of_iso (asIso πStar) ν'

end Aux

/-- In any locally `κ`-presentable category `C` (`κ : Cardinal.{w}` regular), the opposite
subobject poset `Subobject X` of every object `X : Cᵒᵖ` is `w`-small. -/
theorem small_subobject_op_of_isCardinalLocallyPresentable {C : Type u} [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ] (X : Cᵒᵖ) :
    Small.{w} (Subobject X) := by
  obtain ⟨ν', _, hpres⟩ := exists_isCardinalPresentable_of_epi κ X.unop
  let μ : Cardinal.{w} := κ ⊔ ν'
  have _ : Fact μ.IsRegular := ⟨max_rec' Cardinal.IsRegular Fact.out Fact.out⟩
  have _ : IsCardinalLocallyPresentable C μ :=
    IsCardinalLocallyPresentable.of_le C (le_max_left κ ν')
  obtain ⟨ι, B, hB⟩ :=
    ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w}
      (isCardinalPresentable.{w} C μ)
  let Ω : Type w := Σ (m : ι), Shrink.{w} (X.unop ⟶ B m)
  have hrep (S : Subobject X) : ∃ (m : ι) (p : X.unop ⟶ B m) (i : B m ≅ unop (S : Cᵒᵖ)),
      p ≫ i.hom = S.arrow.unop := by
    have _ : IsCardinalPresentable (unop (S : Cᵒᵖ)) ν' := hpres _ S.arrow.unop
    have hS : IsCardinalPresentable (unop (S : Cᵒᵖ)) μ :=
      isCardinalPresentable_of_le _ (le_max_right κ ν')
    obtain ⟨_, ⟨m⟩, ⟨iso⟩⟩ : (ObjectProperty.ofObj B).isoClosure (unop (S : Cᵒᵖ)) := hB ▸ hS
    exact ⟨m, S.arrow.unop ≫ iso.hom, iso.symm, by simp⟩
  choose m_rep p_rep i_rep hpi_rep using hrep
  have hinj {S₁ S₂ : Subobject X} {m₁ m₂ : ι}
      {p₁ : X.unop ⟶ B m₁} {p₂ : X.unop ⟶ B m₂}
      {i₁ : B m₁ ≅ unop (S₁ : Cᵒᵖ)} {i₂ : B m₂ ≅ unop (S₂ : Cᵒᵖ)}
      (hm : m₁ = m₂)
      (hp_sh : HEq (equivShrink.{w} (X.unop ⟶ B m₁) p₁) (equivShrink.{w} (X.unop ⟶ B m₂) p₂))
      (hpi₁ : p₁ ≫ i₁.hom = S₁.arrow.unop) (hpi₂ : p₂ ≫ i₂.hom = S₂.arrow.unop) :
      S₁ = S₂ := by
    subst hm
    have hp : p₁ = p₂ := (equivShrink.{w} (X.unop ⟶ B m₁)).injective (eq_of_heq hp_sh)
    subst hp
    refine Subobject.eq_of_comm (i₂.symm ≪≫ i₁).op (Quiver.Hom.unop_inj ?_)
    simp [← hpi₁, ← hpi₂]
  let Φ (S : Subobject X) : Ω := ⟨m_rep S, equivShrink.{w} _ (p_rep S)⟩
  exact small_of_injective (f := Φ) fun S₁ S₂ hEq ↦
    hinj (congrArg Sigma.fst hEq) (Sigma.mk.inj hEq).2 (hpi_rep S₁) (hpi_rep S₂)

/-- In any locally presentable category `C` (relative to universe `w`), the opposite subobject
poset `Subobject X` of every object `X : Cᵒᵖ` is `w`-small. -/
theorem small_subobject_op_of_isLocallyPresentable {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (X : Cᵒᵖ) :
    Small.{w} (Subobject X) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  exact small_subobject_op_of_isCardinalLocallyPresentable κ X

/-- Every locally `κ`-presentable category `C` (`κ : Cardinal.{w}` regular) is `w`-well-copowered
whenever `Cᵒᵖ` is locally `w`-small. -/
theorem wellCopowered_of_isCardinalLocallyPresentable (C : Type u) [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ]
    [LocallySmall.{w} Cᵒᵖ] :
    WellPowered.{w} Cᵒᵖ :=
  { subobject_small := small_subobject_op_of_isCardinalLocallyPresentable κ }

/-- Every locally presentable category `C` (relative to universe `v`) is well-copowered
(`WellPowered.{v} Cᵒᵖ`). -/
theorem wellCopowered_of_isLocallyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyPresentable.{v} C] :
    WellPowered.{v} Cᵒᵖ :=
  { subobject_small := small_subobject_op_of_isLocallyPresentable }

/-- Every locally `κ`-presentable category `C` (`κ : Cardinal.{v}` regular) admits all `v`-small
limits. -/
theorem hasLimits_of_isCardinalLocallyPresentable (C : Type u) [Category.{v} C]
    (κ : Cardinal.{v}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ] :
    HasLimitsOfSize.{v, v} C := by
  have _ : WellPowered.{v} Cᵒᵖ := wellCopowered_of_isCardinalLocallyPresentable C κ
  obtain ⟨P, _, hP, _⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C κ).1 inferInstance
  exact Limits.hasLimits_of_hasColimits_of_isSeparating hP.isSeparating

/-- Every locally presentable category `C` (relative to universe `v`) admits all `v`-small
limits. -/
theorem hasLimits_of_isLocallyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyPresentable.{v} C] :
    HasLimitsOfSize.{v, v} C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} C
  exact hasLimits_of_isCardinalLocallyPresentable C κ

/-- Every locally finitely presentable category `C` (relative to universe `v`) admits all
`v`-small limits. -/
theorem hasLimits_of_isLocallyFinitelyPresentable' (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] :
    HasLimitsOfSize.{v, v} C := by
  let _ : Fact Cardinal.aleph0.{v}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact hasLimits_of_isCardinalLocallyPresentable C Cardinal.aleph0.{v}

/-- In a locally finitely presentable category `C` (relative to universe `v`), the colimit functor
`colim : (J ⥤ C) ⥤ C` indexed by any `v`-small filtered category `J` preserves finite limits. -/
theorem preservesFiniteLimits_colim_of_isLocallyFinitelyPresentable
    (C : Type u) [Category.{v} C] [IsLocallyFinitelyPresentable.{v} C]
    (J : Type v) [SmallCategory J] [IsFiltered J] :
    PreservesFiniteLimits (colim : (J ⥤ C) ⥤ C) := by
  let _ : Fact Cardinal.aleph0.{v}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : IsCardinalFiltered J Cardinal.aleph0.{v} :=
    (isCardinalFiltered_aleph0_iff J).2 inferInstance
  have _ : HasLimitsOfSize.{v, v} C := hasLimits_of_isLocallyFinitelyPresentable' C
  have _ : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize C
  obtain ⟨P, _, hP_gen, hP_fp⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C Cardinal.aleph0.{v}).1
      inferInstance
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{v}
  intro K _ _
  refine ⟨fun {F} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
  let l := limit.cone (F ⋙ colim)
  let hl := limit.isLimit (F ⋙ colim)
  let φ : colim.obj c.pt ⟶ l.pt := hl.lift (colim.mapCone c)
  have hIso_φ : IsIso φ := by
    have hbij (G : C) (hG : P G) :
        Function.Bijective ((coyoneda.obj (op G)).map φ) := by
      have _ : IsFinitelyPresentable.{v} G := hP_fp G hG
      have _ : PreservesColimitsOfShape J (coyoneda.obj (op G)) :=
        preservesColimitsOfShape_of_isCardinalPresentable G Cardinal.aleph0.{v} J
      let compIso : colim ⋙ coyoneda.obj (op G) ≅
          (Functor.whiskeringRight J C (Type v)).obj (coyoneda.obj (op G)) ⋙ colim :=
        preservesColimitNatIso (coyoneda.obj (op G))
      have _ : PreservesLimitsOfShape K (colim ⋙ coyoneda.obj (op G)) :=
        preservesLimitsOfShape_of_natIso compIso.symm
      have hc1 : IsLimit ((coyoneda.obj (op G)).mapCone (colim.mapCone c)) :=
        isLimitOfPreserves (colim ⋙ coyoneda.obj (op G)) hc
      have hc2 : IsLimit ((coyoneda.obj (op G)).mapCone l) :=
        isLimitOfPreserves (coyoneda.obj (op G)) hl
      have hcomm : (coyoneda.obj (op G)).map φ = (hc1.conePointUniqueUpToIso hc2).hom := by
        apply hc2.hom_ext
        intro k
        rw [hc1.conePointUniqueUpToIso_hom_comp]
        dsimp [Functor.mapCone]
        ext g
        dsimp
        rw [Category.assoc]
        congr 1
        exact hl.fac (colim.mapCone c) k
      rw [hcomm, ← isIso_iff_bijective]
      infer_instance
    have _ : Mono φ := by
      rw [hP_gen.isSeparating.mono_iff]
      intro G hG u v huv
      exact (hbij G hG).1 huv
    exact hP_gen.isIso_of_mono φ fun G hG ↦ (hbij G hG).2
  exact ⟨IsLimit.ofIsoLimit hl (Cone.ext (asIso φ).symm fun k ↦ by
    change limit.π (F ⋙ colim) k = (asIso φ).inv ≫ colimMap (c.π.app k)
    rw [Iso.eq_inv_comp]
    exact hl.fac (colim.mapCone c) k)⟩

end WellCopoweredAndComplete

section Witnesses

/-- Concrete witness: the category `Type u` is well-copowered (`WellPowered.{u} (Type u)ᵒᵖ`). -/
theorem wellCopowered_type : WellPowered.{u} (Type u)ᵒᵖ :=
  wellCopowered_of_isLocallyPresentable (Type u)

/-- Non-degeneracy witness in `(Type u)ᵒᵖ`: the opposite subobject poset of `op (ULift.{u} Bool)`
is nontrivial (having at least two distinct quotients, corresponding to the identity and the
collapse to a singleton). -/
theorem nontrivial_subobject_op_ulift_bool : Nontrivial (Subobject (op (ULift.{u} Bool))) := by
  let q : ULift.{u} Bool ⟶ ULift.{u} PUnit := TypeCat.ofHom fun _ ↦ ULift.up PUnit.unit
  have _ : Epi q := (epi_iff_surjective q).2 fun ⟨⟨⟩⟩ ↦ ⟨ULift.up false, rfl⟩
  have _ : Mono q.op := inferInstance
  refine ⟨Subobject.mk q.op, Subobject.mk (𝟙 (op (ULift.{u} Bool))), fun h ↦ ?_⟩
  let e : (op (ULift.{u} PUnit) : (Type u)ᵒᵖ) ≅ op (ULift.{u} Bool) :=
    Subobject.isoOfMkEqMk q.op (𝟙 (op (ULift.{u} Bool))) h
  have hbij : Function.Bijective e.unop.hom := (isIso_iff_bijective e.unop.hom).1 inferInstance
  have hft : e.unop.hom (ULift.up false) = e.unop.hom (ULift.up true) := Subsingleton.elim _ _
  exact Bool.false_ne_true (ULift.up_injective (hbij.1 hft))

/-- Concrete witness: the two-sorted functor category `Discrete (ULift.{u} Bool) ⥤ Type u` is
well-copowered. -/
theorem wellCopowered_discrete_bool_functor_type :
    WellPowered.{u} (Discrete (ULift.{u} Bool) ⥤ Type u)ᵒᵖ :=
  wellCopowered_of_isLocallyPresentable (Discrete (ULift.{u} Bool) ⥤ Type u)

/-- Concrete witness: filtered colimit functors on the two-sorted functor category
`Discrete (ULift.{u} Bool) ⥤ Type u` preserve all finite limits. -/
theorem preservesFiniteLimits_colim_discrete_bool_functor_type
    (J : Type u) [SmallCategory J] [IsFiltered J] :
    PreservesFiniteLimits
      (colim : (J ⥤ Discrete (ULift.{u} Bool) ⥤ Type u) ⥤ Discrete (ULift.{u} Bool) ⥤ Type u) :=
  preservesFiniteLimits_colim_of_isLocallyFinitelyPresentable
    (Discrete (ULift.{u} Bool) ⥤ Type u) J

end Witnesses

end CategoryTheory
