module

public import PaperLib.CategoryTheory.RegularCategory.Homological
public import PaperLib.CategoryTheory.RegularCategory.RegularQuotient

/-!
# Posets and Lattices of Normal Subobjects

This module develops the Borceux--Bourn poset of normal subobjects `NormalSubobject X` (ordered by
subobject inclusion, with canonical order embedding into `Subobject X`), the canonical order
isomorphisms `RegQuot X ≃o NormalSubobject X` and `EffEqRel X ≃o NormalSubobject X` in homological
categories, functorial transport of normal monomorphisms and normal subobjects along target
isomorphisms and categorical equivalences, and the meet-semilattice and lattice structures on
`NormalSubobject X`, `RegQuot X`, and `EffEqRel X`.

## Main declarations
- `CategoryTheory.IsNormalMono`, `CategoryTheory.NormalSubobject`,
  `CategoryTheory.NormalSubobject.mk`, `CategoryTheory.NormalSubobject.ofKernel`,
  `CategoryTheory.NormalSubobject.toSubobject`: normal monomorphisms, normal subobjects, and their
  order embedding into `Subobject X`.
- `CategoryTheory.IsNormalMono.hasCokernel_and_isShortExact`,
  `CategoryTheory.regQuotOrderIsoNormalSubobject`,
  `CategoryTheory.effEqRelOrderIsoNormalSubobject`: normal subobject classification in homological
  categories.
- `CategoryTheory.Over.instHasZeroMorphismsInitial`, `CategoryTheory.IsNormalMono.comp_iso`,
  `CategoryTheory.IsNormalMono.map_of_isEquivalence`,
  `CategoryTheory.NormalSubobject.orderIsoOfIso`,
  `CategoryTheory.NormalSubobject.orderIsoOfEquivalence`: slice zero morphisms over `⊥_ A` and
  transport of normal subobjects along target isomorphisms and categorical equivalences.
- `CategoryTheory.IsNormalMono.pullback_comp`, `CategoryTheory.NormalSubobject.instSemilatticeInf`,
  `CategoryTheory.RegQuot.semilatticeInf`, `CategoryTheory.EffEqRel.semilatticeInf`,
  `CategoryTheory.IsHomological.hasPushoutsOfRegularEpis_of_isBarrExact`,
  `CategoryTheory.RegQuot.lattice`, `CategoryTheory.NormalSubobject.lattice`,
  `CategoryTheory.NormalSubobject.latticeOfIsBarrExact`, `CategoryTheory.EffEqRel.lattice`:
  meet-semilattice and lattice structures on normal subobjects, regular quotients, and effective
  equivalence relations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CategoryTheory

section NormalSubobjectPoset
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A morphism `k : K ⟶ X` is a normal monomorphism if `NormalMono k` is nonempty. -/
def IsNormalMono {K X : C} (k : K ⟶ X) : Prop := Nonempty (NormalMono k)

/-- Definitional characterization of `CategoryTheory.IsNormalMono`. -/
@[simp, grind =]
lemma isNormalMono_iff {K X : C} (k : K ⟶ X) : IsNormalMono k ↔ Nonempty (NormalMono k) := Iff.rfl

/-- Every normal monomorphism is a monomorphism. -/
lemma IsNormalMono.mono {K X : C} {k : K ⟶ X} (hk : IsNormalMono k) : Mono k :=
  let _ := hk.some; (NormalMono.regularMono k).mono

/-- For any morphism `f : X ⟶ Y` admitting a kernel, `kernel.ι f` is a normal monomorphism. -/
lemma isNormalMono_kernel_ι {X Y : C} (f : X ⟶ Y) [HasKernel f] : IsNormalMono (kernel.ι f) :=
  ⟨{ Z := Y, g := f, w := kernel.condition f, isLimit := kernelIsKernel f }⟩

/-- Subtype of normal monomorphisms in `MonoOver X`, preordered by subobject inclusion. -/
abbrev NormalMonoRep (X : C) : Type (max u v) := { d : MonoOver X // IsNormalMono d.arrow }

namespace NormalMonoRep

/-- Preorder on normal monomorphisms into `X` given by subobject factorization. -/
instance instPreorder (X : C) : Preorder (NormalMonoRep X) where
  le x y := ∃ u : (x.val : C) ⟶ (y.val : C), u ≫ y.val.arrow = x.val.arrow
  le_refl x := ⟨𝟙 (x.val : C), id_comp _⟩
  le_trans _ _ _ := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ⟨u₁ ≫ u₂, by rw [assoc, hu₂, hu₁]⟩

end NormalMonoRep

/-- Poset `NormalSubobject X` of normal subobjects of `X` ordered by subobject inclusion. -/
def NormalSubobject (X : C) : Type (max u v) := Antisymmetrization (NormalMonoRep X) (· ≤ ·)

/-- Definitional unfolding of `CategoryTheory.NormalSubobject`. -/
lemma normalSubobject_def (X : C) :
    NormalSubobject X = Antisymmetrization (NormalMonoRep X) (· ≤ ·) := rfl

namespace NormalSubobject

/-- Partial order on `NormalSubobject X` ordered by subobject factorization. -/
instance instPartialOrder (X : C) : PartialOrder (NormalSubobject X) :=
  inferInstanceAs (PartialOrder (Antisymmetrization (NormalMonoRep X) (· ≤ ·)))

/-- Equivalence class in `NormalSubobject X` of a normal monomorphism `k : K ⟶ X`. -/
def mk {K X : C} (k : K ⟶ X) (hk : IsNormalMono k) : NormalSubobject X :=
  toAntisymmetrization (· ≤ ·)
    ⟨{ obj := { left := K, right := ⟨⟨⟩⟩, hom := k }, property := hk.mono }, hk⟩

/-- Definitional unfolding of `CategoryTheory.NormalSubobject.mk`. -/
lemma mk_def {K X : C} (k : K ⟶ X) (hk : IsNormalMono k) :
    mk k hk = toAntisymmetrization (· ≤ ·)
      ⟨{ obj := { left := K, right := ⟨⟨⟩⟩, hom := k }, property := hk.mono }, hk⟩ := rfl

/-- Induction principle for predicates on `NormalSubobject X`. -/
@[elab_as_elim]
lemma ind {X : C} {motive : NormalSubobject X → Prop}
    (h : ∀ ⦃K : C⦄ (k : K ⟶ X) (hk : IsNormalMono k), motive (mk k hk))
    (x : NormalSubobject X) : motive x :=
  Quotient.ind (fun r ↦
    have hr : mk r.val.arrow r.property = toAntisymmetrization (· ≤ ·) r :=
      Quotient.sound ⟨⟨𝟙 (r.val : C), id_comp _⟩, ⟨𝟙 (r.val : C), id_comp _⟩⟩
    Eq.mp (congrArg motive hr) (h r.val.arrow r.property)) x

/-- Binary induction principle for predicates on `NormalSubobject X`. -/
@[elab_as_elim]
lemma ind₂ {X : C} {motive : NormalSubobject X → NormalSubobject X → Prop}
    (h : ∀ ⦃K₁ K₂ : C⦄ (k₁ : K₁ ⟶ X) (hk₁ : IsNormalMono k₁) (k₂ : K₂ ⟶ X)
      (hk₂ : IsNormalMono k₂), motive (mk k₁ hk₁) (mk k₂ hk₂))
    (x y : NormalSubobject X) : motive x y :=
  ind (fun _ k₁ hk₁ ↦ ind (fun _ k₂ hk₂ ↦ h k₁ hk₁ k₂ hk₂) y) x

/-- Ternary induction principle for predicates on `NormalSubobject X`. -/
@[elab_as_elim]
lemma ind₃ {X : C} {motive : NormalSubobject X → NormalSubobject X → NormalSubobject X → Prop}
    (h : ∀ ⦃K₁ K₂ K₃ : C⦄ (k₁ : K₁ ⟶ X) (hk₁ : IsNormalMono k₁) (k₂ : K₂ ⟶ X)
      (hk₂ : IsNormalMono k₂) (k₃ : K₃ ⟶ X) (hk₃ : IsNormalMono k₃),
      motive (mk k₁ hk₁) (mk k₂ hk₂) (mk k₃ hk₃))
    (x y z : NormalSubobject X) : motive x y z :=
  ind₂ (fun _ _ k₁ hk₁ k₂ hk₂ ↦ ind (fun _ k₃ hk₃ ↦ h k₁ hk₁ k₂ hk₂ k₃ hk₃) z) x y

/-- Inclusion `[k₁] ≤ [k₂]` in `NormalSubobject X` holds iff `∃ u, u ≫ k₂ = k₁`. -/
@[simp, grind =]
lemma mk_le_mk_iff {K₁ K₂ X : C} {k₁ : K₁ ⟶ X} (hk₁ : IsNormalMono k₁)
    {k₂ : K₂ ⟶ X} (hk₂ : IsNormalMono k₂) :
    mk k₁ hk₁ ≤ mk k₂ hk₂ ↔ ∃ u : K₁ ⟶ K₂, u ≫ k₂ = k₁ := Iff.rfl

/-- Equality `[k₁] = [k₂]` in `NormalSubobject X` holds iff `∃ e : K₁ ≅ K₂, e.hom ≫ k₂ = k₁`. -/
@[simp, grind =]
lemma mk_eq_mk_iff {K₁ K₂ X : C} {k₁ : K₁ ⟶ X} (hk₁ : IsNormalMono k₁)
    {k₂ : K₂ ⟶ X} (hk₂ : IsNormalMono k₂) :
    mk k₁ hk₁ = mk k₂ hk₂ ↔ ∃ e : K₁ ≅ K₂, e.hom ≫ k₂ = k₁ := by
  rw [le_antisymm_iff, mk_le_mk_iff, mk_le_mk_iff]
  refine ⟨fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ?_,
    fun ⟨e, he⟩ ↦ ⟨⟨e.hom, he⟩, ⟨e.inv, by rw [← he, e.inv_hom_id_assoc]⟩⟩⟩
  have := hk₁.mono; have := hk₂.mono
  exact ⟨⟨u, v, (cancel_mono k₁).mp (by rw [assoc, hv, hu, id_comp]),
    (cancel_mono k₂).mp (by rw [assoc, hu, hv, id_comp])⟩, hu⟩

/-- The kernel `kernel.ι f` of a morphism `f : X ⟶ Y` as a normal subobject of `X`. -/
noncomputable def ofKernel {X Y : C} (f : X ⟶ Y) [HasKernel f] : NormalSubobject X :=
  mk (kernel.ι f) (isNormalMono_kernel_ι f)

/-- Definitional unfolding of `CategoryTheory.NormalSubobject.ofKernel`. -/
lemma ofKernel_def {X Y : C} (f : X ⟶ Y) [HasKernel f] :
    ofKernel f = mk (kernel.ι f) (isNormalMono_kernel_ι f) := rfl

/-- Canonical order embedding from `NormalSubobject X` into `Subobject X`. -/
noncomputable def toSubobject {X : C} : NormalSubobject X ↪o Subobject X where
  toFun := Quotient.lift
      (fun r : NormalMonoRep X ↦ @Subobject.mk _ _ _ _ r.val.arrow r.property.mono)
    (fun r₁ r₂ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by
      have := r₁.property.mono; have := r₂.property.mono
      exact le_antisymm (Subobject.mk_le_mk_of_comm u hu) (Subobject.mk_le_mk_of_comm v hv))
  inj' x y hxy := by
    induction x, y using ind₂ with | h k₁ hk₁ k₂ hk₂ =>
    have := hk₁.mono; have := hk₂.mono
    exact le_antisymm
      ((mk_le_mk_iff hk₁ hk₂).mpr ⟨Subobject.ofMkLEMk k₁ k₂ hxy.le, Subobject.ofMkLEMk_comp hxy.le⟩)
      ((mk_le_mk_iff hk₂ hk₁).mpr ⟨Subobject.ofMkLEMk k₂ k₁ hxy.ge, Subobject.ofMkLEMk_comp hxy.ge⟩)
  map_rel_iff' {x y} := by
    induction x, y using ind₂ with | h k₁ hk₁ k₂ hk₂ =>
    have := hk₁.mono; have := hk₂.mono
    exact ⟨fun hle ↦ (mk_le_mk_iff hk₁ hk₂).mpr
      ⟨Subobject.ofMkLEMk k₁ k₂ hle, Subobject.ofMkLEMk_comp hle⟩,
      fun ⟨u, hu⟩ ↦ Subobject.mk_le_mk_of_comm u hu⟩

/-- Definitional unfolding of `CategoryTheory.NormalSubobject.toSubobject`. -/
lemma toSubobject_def {X : C} (n : NormalSubobject X) :
    toSubobject n = @Quotient.lift _ _ (AntisymmRel.setoid (NormalMonoRep X) (· ≤ ·))
      (fun r : NormalMonoRep X ↦ @Subobject.mk _ _ _ _ r.val.arrow r.property.mono)
      (fun r₁ r₂ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ le_antisymm
        (@Subobject.mk_le_mk_of_comm _ _ _ _ _ r₁.val.arrow r₂.val.arrow r₁.property.mono
            r₂.property.mono u hu)
        (@Subobject.mk_le_mk_of_comm _ _ _ _ _ r₂.val.arrow r₁.val.arrow r₂.property.mono
            r₁.property.mono v hv)) n :=
  rfl

/-- Evaluation of `NormalSubobject.toSubobject` on `NormalSubobject.mk k hk`. -/
lemma toSubobject_mk {K X : C} (k : K ⟶ X) (hk : IsNormalMono k) :
    toSubobject (mk k hk) = @Subobject.mk _ _ _ _ k hk.mono := rfl

/-- With ambient `[Mono k]`, `NormalSubobject.toSubobject` sends `mk k hk` to `Subobject.mk k`. -/
@[simp, grind =]
lemma toSubobject_mk_of_mono {K X : C} (k : K ⟶ X) [Mono k] (hk : IsNormalMono k) :
    toSubobject (mk k hk) = Subobject.mk k := rfl

end NormalSubobject
end NormalSubobjectPoset
section HomologicalNormalSubobjectOrderIso
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

private lemma isShortExact_kernel_of_isRegularEpi [Regular C]
    {X Q : C} (q : X ⟶ Q) [IsRegularEpi q] : IsShortExact (kernel.ι q) q :=
  (isShortExact_iff _ _).mpr ⟨kernel.condition q, ⟨kernelIsKernel q⟩, inferInstance⟩

/-- In regular pointed-protomodular `C`, normal mono `k` admits a short exact cokernel. -/
lemma IsNormalMono.hasCokernel_and_isShortExact [Regular C] (hP : IsProtomodular C)
    {K X : C} {k : K ⟶ X} (hk : IsNormalMono k) :
    ∃ hcok : HasCokernel k, IsShortExact k (@cokernel.π _ _ _ _ _ k hcok) := by
  obtain ⟨nm⟩ := hk
  let fac := Regular.strongEpiMonoFactorisation nm.g
  have hke : k ≫ fac.e = 0 := by rw [← cancel_mono fac.m, assoc, fac.fac, nm.w, zero_comp]
  have hk_lim : IsLimit (KernelFork.ofι k hke) := KernelFork.IsLimit.ofι _ _
    (fun x hx ↦ (KernelFork.IsLimit.lift' nm.isLimit x
      (by rw [← fac.fac, ← assoc, hx, zero_comp])).val)
    (fun x hx ↦ (KernelFork.IsLimit.lift' nm.isLimit x _).property)
    (fun x _ _ hm ↦ Fork.IsLimit.hom_ext nm.isLimit
      (hm.trans (KernelFork.IsLimit.lift' nm.isLimit x _).property.symm))
  have hse : IsShortExact k fac.e := (isShortExact_iff _ _).mpr ⟨hke, ⟨hk_lim⟩, inferInstance⟩
  let hc : IsColimit (CokernelCofork.ofπ fac.e hke) := hse.isColimitCokernelCofork hP
  have hcok : HasCokernel k := ⟨⟨⟨_, hc⟩⟩⟩
  refine ⟨hcok, ?_⟩
  have : Epi fac.e := hse.epi_f; have : Epi (cokernel.π k) := inferInstance
  let d₁ : fac.I ⟶ cokernel k := hc.desc (CokernelCofork.ofπ (cokernel.π k) (cokernel.condition k))
  let d₂ : cokernel k ⟶ fac.I := cokernel.desc k fac.e hke
  have hd₁ : fac.e ≫ d₁ = cokernel.π k := Cofork.IsColimit.π_desc hc
  have hd₂ : cokernel.π k ≫ d₂ = fac.e := cokernel.π_desc k fac.e hke
  let eQ : fac.I ≅ cokernel k :=
    { hom := d₁, inv := d₂,
      hom_inv_id := (cancel_epi fac.e).mp (by rw [← assoc, hd₁, hd₂, comp_id]),
      inv_hom_id := (cancel_epi (cokernel.π k)).mp (by rw [← assoc, hd₂, hd₁, comp_id]) }
  have : IsRegularEpi (cokernel.π k) :=
    ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk (Iso.refl X) eQ ((id_comp _).trans hd₁.symm))
      (IsRegularEpi.getStruct fac.e)⟩⟩
  have hk_cok : IsLimit (KernelFork.ofι k (cokernel.condition k)) := KernelFork.IsLimit.ofι _ _
    (fun x hx ↦ (KernelFork.IsLimit.lift' hk_lim x (by rw [← hd₂, ← assoc, hx, zero_comp])).val)
    (fun x _ ↦ (KernelFork.IsLimit.lift' hk_lim x _).property)
    (fun x _ _ hm ↦ Fork.IsLimit.hom_ext hk_lim
      (hm.trans (KernelFork.IsLimit.lift' hk_lim x _).property.symm))
  exact (isShortExact_iff _ _).mpr ⟨cokernel.condition k, ⟨hk_cok⟩, inferInstance⟩

/-- Canonical order isomorphism `RegQuot X ≃o NormalSubobject X` in a homological category. -/
noncomputable def regQuotOrderIsoNormalSubobject (hC : IsHomological C) (X : C) :
    RegQuot X ≃o NormalSubobject X := by
  have := hC.hasZeroObject; have := hC.regular; have hP := hC.isProtomodular
  exact
    { toFun := Quotient.lift (fun x : RegEpiRep X ↦ NormalSubobject.ofKernel x.val.hom)
        (fun x y ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
          ((NormalSubobject.mk_le_mk_iff _ _).mpr
            ⟨kernel.lift y.val.hom (kernel.ι x.val.hom)
              (by rw [← hh₁, ← assoc, kernel.condition, zero_comp]), kernel.lift_ι _ _ _⟩)
          ((NormalSubobject.mk_le_mk_iff _ _).mpr
            ⟨kernel.lift x.val.hom (kernel.ι y.val.hom)
              (by rw [← hh₂, ← assoc, kernel.condition, zero_comp]), kernel.lift_ι _ _ _⟩))
      invFun := Quotient.lift
        (fun r : NormalMonoRep X ↦
          let _ := (r.property.hasCokernel_and_isShortExact hP).1
          let _ := (r.property.hasCokernel_and_isShortExact hP).2.isRegularEpi_f
          RegQuot.mk (cokernel.π r.val.arrow))
        (fun r₁ r₂ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by
          have := (r₁.property.hasCokernel_and_isShortExact hP).1
          have := (r₂.property.hasCokernel_and_isShortExact hP).1
          have := (r₁.property.hasCokernel_and_isShortExact hP).2.isRegularEpi_f
          have := (r₂.property.hasCokernel_and_isShortExact hP).2.isRegularEpi_f
          exact le_antisymm
            ((RegQuot.mk_le_mk_iff _ _).mpr
              ⟨cokernel.desc r₁.val.arrow (cokernel.π r₂.val.arrow)
                (by rw [← hu, assoc, cokernel.condition, comp_zero]), cokernel.π_desc _ _ _⟩)
            ((RegQuot.mk_le_mk_iff _ _).mpr
              ⟨cokernel.desc r₂.val.arrow (cokernel.π r₁.val.arrow)
                (by rw [← hv, assoc, cokernel.condition, comp_zero]), cokernel.π_desc _ _ _⟩))
      left_inv := fun x ↦ by
        induction x using RegQuot.ind with | h q =>
        have hse : IsShortExact (kernel.ι q) q := isShortExact_kernel_of_isRegularEpi q
        let hc_q : IsColimit (CokernelCofork.ofπ q hse.w) := hse.isColimitCokernelCofork hP
        have : HasCokernel (kernel.ι q) :=
          ((isNormalMono_kernel_ι q).hasCokernel_and_isShortExact hP).1
        let π := cokernel.π (kernel.ι q)
        have : IsRegularEpi π :=
          ((isNormalMono_kernel_ι q).hasCokernel_and_isShortExact hP).2.isRegularEpi_f
        exact le_antisymm
          ((RegQuot.mk_le_mk_iff π q).mpr
            ⟨cokernel.desc (kernel.ι q) q (kernel.condition q), cokernel.π_desc (kernel.ι q) q _⟩)
          ((RegQuot.mk_le_mk_iff q π).mpr
            ⟨hc_q.desc (CokernelCofork.ofπ π (cokernel.condition (kernel.ι q))),
              Cofork.IsColimit.π_desc hc_q⟩)
      right_inv := fun y ↦ by
        induction y using NormalSubobject.ind with | h k hk =>
        obtain ⟨hcok, hse⟩ := hk.hasCokernel_and_isShortExact hP
        exact le_antisymm
          ((NormalSubobject.mk_le_mk_iff _ hk).mpr
            ⟨(KernelFork.IsLimit.lift' hse.isLimitKernelFork (kernel.ι (cokernel.π k))
              (kernel.condition (cokernel.π k))).val,
              (KernelFork.IsLimit.lift' hse.isLimitKernelFork _ _).property⟩)
          ((NormalSubobject.mk_le_mk_iff hk _).mpr
            ⟨kernel.lift (cokernel.π k) k (cokernel.condition k), kernel.lift_ι _ _ _⟩)
      map_rel_iff' := fun {x y} ↦ by
        induction x, y using RegQuot.ind₂ with | h q₁ q₂ =>
        change NormalSubobject.ofKernel q₁ ≤ NormalSubobject.ofKernel q₂ ↔
          RegQuot.mk q₁ ≤ RegQuot.mk q₂
        rw [NormalSubobject.ofKernel_def, NormalSubobject.ofKernel_def,
          NormalSubobject.mk_le_mk_iff, RegQuot.mk_le_mk_iff]
        refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ?_⟩
        · let hc₁ := (isShortExact_kernel_of_isRegularEpi q₁).isColimitCokernelCofork hP
          have hw₂ : kernel.ι q₁ ≫ q₂ = 0 := by rw [← hu, assoc, kernel.condition, comp_zero]
          exact ⟨hc₁.desc (CokernelCofork.ofπ q₂ hw₂), Cofork.IsColimit.π_desc hc₁⟩
        · exact ⟨kernel.lift q₂ (kernel.ι q₁) (by rw [← hh, ← assoc, kernel.condition, zero_comp]),
            kernel.lift_ι _ _ _⟩ }

/-- Definitional unfolding of `CategoryTheory.regQuotOrderIsoNormalSubobject`. -/
lemma regQuotOrderIsoNormalSubobject_def [HasFiniteLimits C]
    (hC : IsHomological C) (X : C) (x : RegQuot X) :
    regQuotOrderIsoNormalSubobject hC X x =
      @Quotient.lift _ _ (AntisymmRel.setoid (RegEpiRep X) (· ≤ ·))
        (fun r : RegEpiRep X ↦ NormalSubobject.ofKernel r.val.hom)
        (fun r₁ r₂ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
          ((NormalSubobject.mk_le_mk_iff _ _).mpr
            ⟨kernel.lift r₂.val.hom (kernel.ι r₁.val.hom)
              (by rw [← hh₁, ← assoc, kernel.condition, zero_comp]), kernel.lift_ι _ _ _⟩)
          ((NormalSubobject.mk_le_mk_iff _ _).mpr
            ⟨kernel.lift r₁.val.hom (kernel.ι r₂.val.hom)
              (by rw [← hh₂, ← assoc, kernel.condition, zero_comp]), kernel.lift_ι _ _ _⟩)) x := rfl

/-- `regQuotOrderIsoNormalSubobject hC X` sends `[q]` to `NormalSubobject.ofKernel q`. -/
@[simp, grind =]
lemma regQuotOrderIsoNormalSubobject_mk (hC : IsHomological C) {X Q : C} (q : X ⟶ Q)
    [IsRegularEpi q] [HasKernel q] :
    regQuotOrderIsoNormalSubobject hC X (RegQuot.mk q) = NormalSubobject.ofKernel q := by
  have hfl : HasFiniteLimits C := hC.hasFiniteLimits; have hz : HasZeroObject C := hC.hasZeroObject
  have hhk : HasKernels C := hasKernels_of_hasEqualizers C
  let ι₁ := @kernel.ι _ _ _ _ _ q (@HasKernels.has_limit _ _ _ hhk _ _ q)
  exact le_antisymm
    ((NormalSubobject.mk_le_mk_iff _ _).mpr
      ⟨kernel.lift q ι₁ (@kernel.condition _ _ _ _ _ q (@HasKernels.has_limit _ _ _ hhk _ _ q)),
        kernel.lift_ι q ι₁ _⟩)
    ((NormalSubobject.mk_le_mk_iff _ _).mpr
      ⟨@kernel.lift _ _ _ _ _ q (@HasKernels.has_limit _ _ _ hhk _ _ q) _ (kernel.ι q)
        (kernel.condition q),
        @kernel.lift_ι _ _ _ _ _ q (@HasKernels.has_limit _ _ _ hhk _ _ q) _ (kernel.ι q) _⟩)

/-- `(regQuotOrderIsoNormalSubobject hC X).symm` sends `[k]` to `RegQuot.mk (cokernel.π k)`. -/
@[simp, grind =]
lemma regQuotOrderIsoNormalSubobject_symm_mk (hC : IsHomological C) {K X : C}
    (k : K ⟶ X) [HasCokernel k] [IsRegularEpi (cokernel.π k)] (hk : IsNormalMono k) :
    (regQuotOrderIsoNormalSubobject hC X).symm (NormalSubobject.mk k hk) =
      RegQuot.mk (cokernel.π k) := by
  have : Regular C := hC.regular
  obtain ⟨hcok, hse⟩ := hk.hasCokernel_and_isShortExact hC.isProtomodular
  let π₁ := @cokernel.π _ _ _ _ _ k hcok; have : IsRegularEpi π₁ := hse.isRegularEpi_f
  exact le_antisymm
    ((RegQuot.mk_le_mk_iff π₁ (cokernel.π k)).mpr
      ⟨@cokernel.desc _ _ _ _ _ k hcok _ (cokernel.π k) (cokernel.condition k),
        @cokernel.π_desc _ _ _ _ _ k hcok _ (cokernel.π k) _⟩)
    ((RegQuot.mk_le_mk_iff (cokernel.π k) π₁).mpr
      ⟨cokernel.desc k π₁ (@cokernel.condition _ _ _ _ _ k hcok), cokernel.π_desc k π₁ _⟩)

/-- Canonical order isomorphism `EffEqRel X ≃o NormalSubobject X` in a homological category. -/
noncomputable def effEqRelOrderIsoNormalSubobject (hC : IsHomological C) (X : C) :
    EffEqRel X ≃o NormalSubobject X :=
  (@regQuotOrderIsoEffEqRel C _ hC.regular X).symm.trans (regQuotOrderIsoNormalSubobject hC X)

/-- Definitional unfolding of `CategoryTheory.effEqRelOrderIsoNormalSubobject`. -/
lemma effEqRelOrderIsoNormalSubobject_def (hC : IsHomological C) (X : C) :
    effEqRelOrderIsoNormalSubobject hC X = (@regQuotOrderIsoEffEqRel C _ hC.regular X).symm.trans
      (regQuotOrderIsoNormalSubobject hC X) := rfl

/-- Evaluation of `effEqRelOrderIsoNormalSubobject` via `regQuotOrderIsoEffEqRel`. -/
@[simp, grind =]
lemma effEqRelOrderIsoNormalSubobject_apply (hC : IsHomological C) {X : C} (r : EffEqRel X) :
    effEqRelOrderIsoNormalSubobject hC X r =
      regQuotOrderIsoNormalSubobject hC X ((@regQuotOrderIsoEffEqRel C _ hC.regular X).symm r) :=
  rfl

/-- Evaluation of `(effEqRelOrderIsoNormalSubobject hC X).symm`. -/
@[simp, grind =]
lemma effEqRelOrderIsoNormalSubobject_symm_apply (hC : IsHomological C) {X : C}
    (n : NormalSubobject X) :
    (effEqRelOrderIsoNormalSubobject hC X).symm n =
      @regQuotOrderIsoEffEqRel C _ hC.regular X ((regQuotOrderIsoNormalSubobject hC X).symm n) :=
  rfl

/-- `effEqRelOrderIsoNormalSubobject hC X` sends `[r₀, r₁]` to `ofKernel (coequalizer.π r₀ r₁)`. -/
lemma effEqRelOrderIsoNormalSubobject_mk (hC : IsHomological C) {R X : C} (r₀ r₁ : R ⟶ X)
    [HasCoequalizer r₀ r₁] [HasKernel (coequalizer.π r₀ r₁)] (hr : IsEffectiveEqRel r₀ r₁) :
    effEqRelOrderIsoNormalSubobject hC X (EffEqRel.mk r₀ r₁ hr) =
      NormalSubobject.ofKernel (coequalizer.π r₀ r₁) := by
  have : Regular C := hC.regular
  have : IsRegularEpi (coequalizer.π r₀ r₁) := ⟨⟨coequalizerRegular r₀ r₁⟩⟩
  simp

/-- `(effEqRelOrderIsoNormalSubobject hC X).symm` sends `[k]` to `ofKernelPair (cokernel.π k)`. -/
lemma effEqRelOrderIsoNormalSubobject_symm_mk (hC : IsHomological C) {K X : C} (k : K ⟶ X)
    [HasCokernel k] [HasPullback (cokernel.π k) (cokernel.π k)] (hk : IsNormalMono k) :
    (effEqRelOrderIsoNormalSubobject hC X).symm (NormalSubobject.mk k hk) =
      EffEqRel.ofKernelPair (cokernel.π k) := by
  have : Regular C := hC.regular; simp

end HomologicalNormalSubobjectOrderIso
section NormalSubobjectTransport
universe v₁ v₂ u₁ u₂

namespace Over

/-- Canonical zero-morphisms structure on `Over (⊥_ A)` via zero object `Over.mk (𝟙 (⊥_ A))`. -/
noncomputable instance instHasZeroMorphismsInitial {A : Type u₁} [Category.{v₁} A]
    [HasInitial A] : HasZeroMorphisms (Over (⊥_ A)) :=
  have : HasZeroObject (Over (⊥_ A)) := ⟨⟨Over.mk (𝟙 (⊥_ A)),
    ⟨fun Y ↦ ⟨⟨Over.homMk (initial.to Y.left) (initial.hom_ext _ _)⟩,
        fun _ ↦ Over.OverMorphism.ext (initial.hom_ext _ _)⟩,
     fun Y ↦ ⟨⟨Over.homMk Y.hom (comp_id _)⟩,
        fun m ↦ Over.OverMorphism.ext ((comp_id m.left).symm.trans (Over.w m))⟩⟩⟩⟩
  HasZeroObject.zeroMorphismsOfZeroObject

end Over
/-- Postcomposing a normal monomorphism with an isomorphism yields a normal monomorphism. -/
lemma IsNormalMono.comp_iso {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
    {K X Y : C} {k : K ⟶ X} (hk : IsNormalMono k) (e : X ≅ Y) : IsNormalMono (k ≫ e.hom) := by
  rw [isNormalMono_iff] at hk ⊢; obtain ⟨nm⟩ := hk
  exact ⟨NormalMono.ofArrowIso nm (Arrow.isoMk (Iso.refl K) e (id_comp _))⟩

/-- Equivalences between categories with zero morphisms preserve normal monomorphisms. -/
lemma IsNormalMono.map_of_isEquivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.IsEquivalence] {K X : C} {k : K ⟶ X} (hk : IsNormalMono k) :
    IsNormalMono (F.map k) := by
  have : F.PreservesZeroMorphisms := inferInstance
  let nm : NormalMono k := ((isNormalMono_iff k).mp hk).some
  have hw : F.map k ≫ F.map nm.g = 0 := by rw [← F.map_comp, nm.w, F.map_zero]
  let cF : KernelFork (F.map nm.g) := KernelFork.ofι (F.map k) hw
  let eDiag : parallelPair nm.g 0 ⋙ F ≅ parallelPair (F.map nm.g) 0 :=
    NatIso.ofComponents (fun j ↦ by cases j <;> exact Iso.refl _) (fun u ↦ by cases u <;> simp)
  have hcPost : IsLimit ((Cone.postcompose eDiag.hom).obj (F.mapCone (KernelFork.ofι k nm.w))) :=
    (IsLimit.postcomposeHomEquiv eDiag _).symm (isLimitOfPreserves F nm.isLimit)
  have hcF : IsLimit cF := IsLimit.ofIsoLimit hcPost
    (Cone.ext (Iso.refl _) fun j ↦ by cases j <;> simp [cF, eDiag])
  exact ⟨{ Z := F.obj nm.Z, g := F.map nm.g, w := hw, isLimit := hcF }⟩

private lemma normalSubobjectCongr_wd {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
    {X Y : C} (e : X ≅ Y) (r₁ r₂ : NormalMonoRep X) (h : AntisymmRel (· ≤ ·) r₁ r₂) :
    NormalSubobject.mk (r₁.val.arrow ≫ e.hom) (r₁.property.comp_iso e) =
      NormalSubobject.mk (r₂.val.arrow ≫ e.hom) (r₂.property.comp_iso e) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  exact le_antisymm ((NormalSubobject.mk_le_mk_iff _ _).mpr ⟨u, by rw [← assoc, hu]⟩)
    ((NormalSubobject.mk_le_mk_iff _ _).mpr ⟨v, by rw [← assoc, hv]⟩)

/-- Canonical order isomorphism `NormalSubobject X ≃o NormalSubobject Y` along `e : X ≅ Y`. -/
noncomputable def NormalSubobject.orderIsoOfIso {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
    {X Y : C} (e : X ≅ Y) : NormalSubobject X ≃o NormalSubobject Y where
  toFun := Quotient.lift
    (fun r : NormalMonoRep X ↦ NormalSubobject.mk (r.val.arrow ≫ e.hom) (r.property.comp_iso e))
    (fun r₁ r₂ h ↦ by exact normalSubobjectCongr_wd e r₁ r₂ h)
  invFun := Quotient.lift
    (fun s : NormalMonoRep Y ↦ NormalSubobject.mk (s.val.arrow ≫ e.inv)
        (s.property.comp_iso e.symm))
    (fun s₁ s₂ h ↦ by exact normalSubobjectCongr_wd e.symm s₁ s₂ h)
  left_inv x := by
    induction x using NormalSubobject.ind with | h k hk =>
    rename_i K
    exact (NormalSubobject.mk_eq_mk_iff _ _).mpr
      ⟨Iso.refl K,
        by change 𝟙 K ≫ k = (k ≫ e.hom) ≫ e.inv; rw [id_comp, assoc, e.hom_inv_id, comp_id]⟩
  right_inv y := by
    induction y using NormalSubobject.ind with | h k hk =>
    rename_i K
    exact (NormalSubobject.mk_eq_mk_iff _ _).mpr
      ⟨Iso.refl K,
        by change 𝟙 K ≫ k = (k ≫ e.inv) ≫ e.hom; rw [id_comp, assoc, e.inv_hom_id, comp_id]⟩
  map_rel_iff' {x y} := by
    induction x, y using NormalSubobject.ind₂ with | h k₁ hk₁ k₂ hk₂ =>
    change NormalSubobject.mk (k₁ ≫ e.hom) _ ≤ NormalSubobject.mk (k₂ ≫ e.hom) _ ↔
      NormalSubobject.mk k₁ hk₁ ≤ NormalSubobject.mk k₂ hk₂
    rw [NormalSubobject.mk_le_mk_iff, NormalSubobject.mk_le_mk_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, (cancel_mono e.hom).mp (by rw [assoc, hu])⟩,
      fun ⟨u, hu⟩ ↦ ⟨u, by rw [← assoc, hu]⟩⟩

/-- Definitional unfolding of `CategoryTheory.NormalSubobject.orderIsoOfIso`. -/
lemma NormalSubobject.orderIsoOfIso_def {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
    {X Y : C} (e : X ≅ Y) (x : NormalSubobject X) :
    NormalSubobject.orderIsoOfIso e x =
      @Quotient.lift _ _ (AntisymmRel.setoid (NormalMonoRep X) (· ≤ ·))
        (fun r : NormalMonoRep X ↦ NormalSubobject.mk (r.val.arrow ≫ e.hom) (r.property.comp_iso e))
        (fun r₁ r₂ h ↦ by exact normalSubobjectCongr_wd e r₁ r₂ h) x := rfl

/-- `NormalSubobject.orderIsoOfIso e` sends `[k]` to `[k ≫ e.hom]`. -/
@[simp, grind =]
lemma NormalSubobject.orderIsoOfIso_mk {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
    {K X Y : C} (e : X ≅ Y) (k : K ⟶ X) (hk : IsNormalMono k) :
    NormalSubobject.orderIsoOfIso e (NormalSubobject.mk k hk) =
      NormalSubobject.mk (k ≫ e.hom) (hk.comp_iso e) := rfl

/-- `(NormalSubobject.orderIsoOfIso e).symm` sends `[k]` to `[k ≫ e.inv]`. -/
@[simp, grind =]
lemma NormalSubobject.orderIsoOfIso_symm_mk {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
    {K X Y : C} (e : X ≅ Y) (k : K ⟶ Y) (hk : IsNormalMono k) :
    (NormalSubobject.orderIsoOfIso e).symm (NormalSubobject.mk k hk) =
      NormalSubobject.mk (k ≫ e.inv) (hk.comp_iso e.symm) := rfl

private lemma normalSubobjectEquiv_wd {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.IsEquivalence] (X : C)
    (r₁ r₂ : NormalMonoRep X) (h : AntisymmRel (· ≤ ·) r₁ r₂) :
    NormalSubobject.mk (F.map r₁.val.arrow) (r₁.property.map_of_isEquivalence F) =
      NormalSubobject.mk (F.map r₂.val.arrow) (r₂.property.map_of_isEquivalence F) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  exact le_antisymm ((NormalSubobject.mk_le_mk_iff _ _).mpr ⟨F.map u, by rw [← F.map_comp, hu]⟩)
    ((NormalSubobject.mk_le_mk_iff _ _).mpr ⟨F.map v, by rw [← F.map_comp, hv]⟩)

private lemma normalSubobjectInvEquiv_wd {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (e : C ≌ D) (X : C)
    (s₁ s₂ : NormalMonoRep (e.functor.obj X)) (h : AntisymmRel (· ≤ ·) s₁ s₂) :
    NormalSubobject.mk (e.inverse.map s₁.val.arrow ≫ e.unitIso.inv.app X)
        ((s₁.property.map_of_isEquivalence e.inverse).comp_iso (e.unitIso.symm.app X)) =
      NormalSubobject.mk (e.inverse.map s₂.val.arrow ≫ e.unitIso.inv.app X)
        ((s₂.property.map_of_isEquivalence e.inverse).comp_iso (e.unitIso.symm.app X)) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  exact le_antisymm
    ((NormalSubobject.mk_le_mk_iff _ _).mpr
      ⟨e.inverse.map u, by rw [← assoc, ← e.inverse.map_comp, hu]⟩)
    ((NormalSubobject.mk_le_mk_iff _ _).mpr
      ⟨e.inverse.map v, by rw [← assoc, ← e.inverse.map_comp, hv]⟩)

private lemma normalSubobjectEquiv_right_inv {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (e : C ≌ D) (X : C) (y : NormalSubobject (e.functor.obj X)) :
    Quotient.lift
      (fun r : NormalMonoRep X ↦
        NormalSubobject.mk (e.functor.map r.val.arrow) (r.property.map_of_isEquivalence e.functor))
      (fun r₁ r₂ h ↦ by exact normalSubobjectEquiv_wd e.functor X r₁ r₂ h)
      (Quotient.lift
        (fun s : NormalMonoRep (e.functor.obj X) ↦
          NormalSubobject.mk (e.inverse.map s.val.arrow ≫ e.unitIso.inv.app X)
            ((s.property.map_of_isEquivalence e.inverse).comp_iso (e.unitIso.symm.app X)))
        (fun s₁ s₂ h ↦ by exact normalSubobjectInvEquiv_wd e X s₁ s₂ h) y) = y := by
  induction y using NormalSubobject.ind with | h k hk =>
  rename_i K
  change NormalSubobject.mk (e.functor.map (e.inverse.map k ≫ e.unitIso.inv.app X)) _ =
    NormalSubobject.mk k hk
  let uHom : X ⟶ e.inverse.obj (e.functor.obj X) := (e.unitIso.app X).hom
  let uInv : e.inverse.obj (e.functor.obj X) ⟶ X := (e.unitIso.app X).inv
  let cFX : e.functor.obj (e.inverse.obj (e.functor.obj X)) ⟶ e.functor.obj X :=
    (e.counitIso.app (e.functor.obj X)).hom
  have hfid : e.functor.map uHom ≫ e.functor.map uInv = 𝟙 (e.functor.obj X) :=
    (e.functor.map_comp uHom uInv).symm.trans
      ((congrArg (fun m ↦ e.functor.map m) (e.unitIso.app X).hom_inv_id).trans (e.functor.map_id X))
  have hIso : IsIso (e.functor.map uHom) := (e.functor.mapIso (e.unitIso.app X)).isIso_hom
  have heq : e.functor.map uInv = cFX :=
    (cancel_epi (e.functor.map uHom)).mp (hfid.trans (e.functor_unitIso_comp X).symm)
  exact (NormalSubobject.mk_eq_mk_iff _ _).mpr ⟨e.counitIso.app K,
    (e.counitIso.hom.naturality k).symm.trans
      ((congrArg (e.functor.map (e.inverse.map k) ≫ ·) heq.symm).trans
        (e.functor.map_comp (e.inverse.map k) uInv).symm)⟩

/-- Order isomorphism `NormalSubobject X ≃o NormalSubobject (e.functor.obj X)` along `e : C ≌ D`. -/
noncomputable def NormalSubobject.orderIsoOfEquivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (e : C ≌ D) (X : C) : NormalSubobject X ≃o NormalSubobject (e.functor.obj X) where
  toFun := Quotient.lift
    (fun r : NormalMonoRep X ↦
      NormalSubobject.mk (e.functor.map r.val.arrow) (r.property.map_of_isEquivalence e.functor))
    (fun r₁ r₂ h ↦ by exact normalSubobjectEquiv_wd e.functor X r₁ r₂ h)
  invFun := Quotient.lift
    (fun s : NormalMonoRep (e.functor.obj X) ↦
      NormalSubobject.mk (e.inverse.map s.val.arrow ≫ e.unitIso.inv.app X)
        ((s.property.map_of_isEquivalence e.inverse).comp_iso (e.unitIso.symm.app X)))
    (fun s₁ s₂ h ↦ by exact normalSubobjectInvEquiv_wd e X s₁ s₂ h)
  left_inv x := by
    induction x using NormalSubobject.ind with | h k hk =>
    exact (NormalSubobject.mk_eq_mk_iff _ _).mpr
      ⟨(e.unitIso.app _).symm, (e.unitIso.inv.naturality k).symm⟩
  right_inv y := by exact normalSubobjectEquiv_right_inv e X y
  map_rel_iff' {x₁ x₂} := by
    induction x₁, x₂ using NormalSubobject.ind₂ with | h k₁ hk₁ k₂ hk₂ =>
    change NormalSubobject.mk (e.functor.map k₁) _ ≤ NormalSubobject.mk (e.functor.map k₂) _ ↔
      NormalSubobject.mk k₁ hk₁ ≤ NormalSubobject.mk k₂ hk₂
    rw [NormalSubobject.mk_le_mk_iff, NormalSubobject.mk_le_mk_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨e.functor.preimage u,
        e.functor.map_injective (by rw [e.functor.map_comp, e.functor.map_preimage, hu])⟩,
      fun ⟨u, hu⟩ ↦ ⟨e.functor.map u, by rw [← e.functor.map_comp, hu]⟩⟩

/-- Definitional unfolding of `CategoryTheory.NormalSubobject.orderIsoOfEquivalence`. -/
lemma NormalSubobject.orderIsoOfEquivalence_def {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (e : C ≌ D) (X : C) (x : NormalSubobject X) :
    NormalSubobject.orderIsoOfEquivalence e X x =
      @Quotient.lift _ _ (AntisymmRel.setoid (NormalMonoRep X) (· ≤ ·))
        (fun r : NormalMonoRep X ↦
          NormalSubobject.mk (e.functor.map r.val.arrow)
              (r.property.map_of_isEquivalence e.functor))
        (fun r₁ r₂ h ↦ by exact normalSubobjectEquiv_wd e.functor X r₁ r₂ h) x := rfl

/-- `NormalSubobject.orderIsoOfEquivalence e X` sends `[k]` to `[e.functor.map k]`. -/
@[simp, grind =]
lemma NormalSubobject.orderIsoOfEquivalence_mk {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (e : C ≌ D) {K X : C} (k : K ⟶ X) (hk : IsNormalMono k) :
    NormalSubobject.orderIsoOfEquivalence e X (NormalSubobject.mk k hk) =
      NormalSubobject.mk (e.functor.map k) (hk.map_of_isEquivalence e.functor) := rfl

/-- `(NormalSubobject.orderIsoOfEquivalence e X).symm` sends `[k]` to `[e.inverse.map k ≫ η⁻¹]`. -/
@[simp, grind =]
lemma NormalSubobject.orderIsoOfEquivalence_symm_mk {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (e : C ≌ D) {X : C} {K : D} (k : K ⟶ e.functor.obj X) (hk : IsNormalMono k) :
    (NormalSubobject.orderIsoOfEquivalence e X).symm (NormalSubobject.mk k hk) =
      NormalSubobject.mk (e.inverse.map k ≫ e.unitIso.inv.app X)
        ((hk.map_of_isEquivalence e.inverse).comp_iso (e.unitIso.symm.app X)) := rfl

end NormalSubobjectTransport
section NormalSubobjectSemilatticeInf
universe v u
attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasFiniteLimits C]

/-- Pullback intersection `pullback.fst k₁ k₂ ≫ k₁` of normal monomorphisms is a normal mono. -/
lemma IsNormalMono.pullback_comp {K₁ K₂ X : C}
    {k₁ : K₁ ⟶ X} {k₂ : K₂ ⟶ X} (hk₁ : IsNormalMono k₁) (hk₂ : IsNormalMono k₂) :
    IsNormalMono (pullback.fst k₁ k₂ ≫ k₁) := by
  have hm₁ : Mono k₁ := hk₁.mono; have hm₂ : Mono k₂ := hk₂.mono
  obtain ⟨nm₁⟩ := hk₁; obtain ⟨nm₂⟩ := hk₂
  let gProd : X ⟶ Limits.prod nm₁.Z nm₂.Z := Limits.prod.lift nm₁.g nm₂.g
  have hcomm : (pullback.fst k₁ k₂ ≫ k₁) ≫ gProd = 0 := Limits.prod.hom_ext
    (by dsimp [gProd]; rw [assoc, assoc, Limits.prod.lift_fst, nm₁.w, comp_zero, zero_comp])
    (by dsimp [gProd]
        rw [assoc, assoc, Limits.prod.lift_snd, ← assoc, pullback.condition, assoc, nm₂.w,
          comp_zero, zero_comp])
  have hx₁ {W : C} {x : W ⟶ X} (hx : x ≫ gProd = 0) : x ≫ nm₁.g = 0 := by
    simpa only [gProd, assoc, Limits.prod.lift_fst, zero_comp] using hx =≫ Limits.prod.fst
  have hx₂ {W : C} {x : W ⟶ X} (hx : x ≫ gProd = 0) : x ≫ nm₂.g = 0 := by
    simpa only [gProd, assoc, Limits.prod.lift_snd, zero_comp] using hx =≫ Limits.prod.snd
  have hl₁ {W : C} {x : W ⟶ X} (hx : x ≫ gProd = 0) :
      (KernelFork.IsLimit.lift' nm₁.isLimit x (hx₁ hx)).val ≫ k₁ = x :=
    (KernelFork.IsLimit.lift' nm₁.isLimit x (hx₁ hx)).property
  have hl₂ {W : C} {x : W ⟶ X} (hx : x ≫ gProd = 0) :
      (KernelFork.IsLimit.lift' nm₂.isLimit x (hx₂ hx)).val ≫ k₂ = x :=
    (KernelFork.IsLimit.lift' nm₂.isLimit x (hx₂ hx)).property
  exact ⟨{
    Z := Limits.prod nm₁.Z nm₂.Z
    g := gProd
    w := hcomm
    isLimit := KernelFork.IsLimit.ofι _ _
      (fun x hx ↦ pullback.lift (KernelFork.IsLimit.lift' nm₁.isLimit x (hx₁ hx)).val
        (KernelFork.IsLimit.lift' nm₂.isLimit x (hx₂ hx)).val ((hl₁ hx).trans (hl₂ hx).symm))
      (fun _ hx ↦ (pullback.lift_fst_assoc _ _ _ _).trans (hl₁ hx))
      (fun _ hx m hm ↦ pullback.hom_ext
        (((cancel_mono k₁).mp ((assoc m _ _).trans (hm.trans (hl₁ hx).symm))).trans
          (pullback.lift_fst _ _ _).symm)
        (((cancel_mono k₂).mp ((assoc m _ _).trans
          (((m ≫= pullback.condition.symm).trans hm).trans (hl₂ hx).symm))).trans
          (pullback.lift_snd _ _ _).symm)) }⟩

namespace NormalSubobject

/-- Meet-semilattice structure on `NormalSubobject X` given by pullback intersection. -/
noncomputable instance instSemilatticeInf (X : C) :
    SemilatticeInf (NormalSubobject X) where
  inf := Quotient.lift₂
    (fun r₁ r₂ : NormalMonoRep X ↦
      NormalSubobject.mk (pullback.fst r₁.val.arrow r₂.val.arrow ≫ r₁.val.arrow)
        (r₁.property.pullback_comp r₂.property))
    (fun r₁ r₂ s₁ s₂ ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ ↦ le_antisymm
      ((NormalSubobject.mk_le_mk_iff _ _).mpr
        ⟨pullback.lift (pullback.fst _ _ ≫ u₁) (pullback.snd _ _ ≫ u₂)
          (by rw [assoc, hu₁, assoc, hu₂, pullback.condition]),
          by rw [pullback.lift_fst_assoc, assoc, hu₁]⟩)
      ((NormalSubobject.mk_le_mk_iff _ _).mpr
        ⟨pullback.lift (pullback.fst _ _ ≫ v₁) (pullback.snd _ _ ≫ v₂)
          (by rw [assoc, hv₁, assoc, hv₂, pullback.condition]),
          by rw [pullback.lift_fst_assoc, assoc, hv₁]⟩))
  inf_le_left x y := NormalSubobject.ind₂
    (fun _ _ k₁ hk₁ k₂ _ ↦ (NormalSubobject.mk_le_mk_iff _ hk₁).mpr ⟨pullback.fst k₁ k₂, rfl⟩) x y
  inf_le_right x y := NormalSubobject.ind₂ (fun _ _ k₁ _ k₂ hk₂ ↦
    (NormalSubobject.mk_le_mk_iff _ hk₂).mpr ⟨pullback.snd k₁ k₂, pullback.condition.symm⟩) x y
  le_inf x y z := NormalSubobject.ind₃ (fun _ _ _ _ hk _ _ _ _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦
    (NormalSubobject.mk_le_mk_iff hk _).mpr
      ⟨pullback.lift u₁ u₂ (hu₁.trans hu₂.symm), by rw [pullback.lift_fst_assoc, hu₁]⟩) x y z

end NormalSubobject
/-- Meet `[k₁] ⊓ [k₂]` in `NormalSubobject X` is `[pullback.fst k₁ k₂ ≫ k₁]`. -/
@[simp, grind =]
lemma NormalSubobject.mk_inf_mk {K₁ K₂ X : C} (k₁ : K₁ ⟶ X) (hk₁ : IsNormalMono k₁)
    (k₂ : K₂ ⟶ X) (hk₂ : IsNormalMono k₂) :
    NormalSubobject.mk k₁ hk₁ ⊓ NormalSubobject.mk k₂ hk₂ =
      NormalSubobject.mk (pullback.fst k₁ k₂ ≫ k₁) (hk₁.pullback_comp hk₂) := rfl

end NormalSubobjectSemilatticeInf
section HomologicalSemilatticeInf
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Meet-semilattice on `RegQuot X` in homological `C` via `regQuotOrderIsoNormalSubobject`. -/
@[instance_reducible]
noncomputable def RegQuot.semilatticeInf (hC : IsHomological C) (X : C) :
    SemilatticeInf (RegQuot X) where
  __ := RegQuot.instPartialOrder X
  inf a b := (regQuotOrderIsoNormalSubobject hC X).symm
    ((@NormalSubobject.instSemilatticeInf C _ _ hC.hasFiniteLimits X).inf
      (regQuotOrderIsoNormalSubobject hC X a) (regQuotOrderIsoNormalSubobject hC X b))
  inf_le_left a _ := by
    have : HasFiniteLimits C := hC.hasFiniteLimits
    exact (regQuotOrderIsoNormalSubobject hC X).symm_apply_le.mpr
      (inf_le_left (a := regQuotOrderIsoNormalSubobject hC X a))
  inf_le_right _ b := by
    have : HasFiniteLimits C := hC.hasFiniteLimits
    exact (regQuotOrderIsoNormalSubobject hC X).symm_apply_le.mpr
      (inf_le_right (b := regQuotOrderIsoNormalSubobject hC X b))
  le_inf _ _ _ hab hac := by
    have : HasFiniteLimits C := hC.hasFiniteLimits
    exact (regQuotOrderIsoNormalSubobject hC X).le_symm_apply.mpr
      (le_inf ((regQuotOrderIsoNormalSubobject hC X).monotone hab)
        ((regQuotOrderIsoNormalSubobject hC X).monotone hac))

/-- Evaluation of `(RegQuot.semilatticeInf hC X).inf` via `regQuotOrderIsoNormalSubobject`. -/
@[simp, grind =]
lemma RegQuot.semilatticeInf_inf (hC : IsHomological C) (X : C) (a b : RegQuot X) :
    (RegQuot.semilatticeInf hC X).inf a b = (regQuotOrderIsoNormalSubobject hC X).symm
      ((@NormalSubobject.instSemilatticeInf C _ _ hC.hasFiniteLimits X).inf
        (regQuotOrderIsoNormalSubobject hC X a) (regQuotOrderIsoNormalSubobject hC X b)) := rfl

/-- Definitional unfolding of `CategoryTheory.RegQuot.semilatticeInf`. -/
lemma RegQuot.semilatticeInf_def [HasFiniteLimits C] (hC : IsHomological C) (X : C) :
    RegQuot.semilatticeInf hC X =
      { __ := RegQuot.instPartialOrder X
        inf := fun a b ↦ (regQuotOrderIsoNormalSubobject hC X).symm
          (regQuotOrderIsoNormalSubobject hC X a ⊓ regQuotOrderIsoNormalSubobject hC X b)
        inf_le_left := fun _ _ ↦ (regQuotOrderIsoNormalSubobject hC X).symm_apply_le.mpr inf_le_left
        inf_le_right := fun _ _ ↦
          (regQuotOrderIsoNormalSubobject hC X).symm_apply_le.mpr inf_le_right
        le_inf := fun _ _ _ hab hac ↦ (regQuotOrderIsoNormalSubobject hC X).le_symm_apply.mpr
          (le_inf ((regQuotOrderIsoNormalSubobject hC X).monotone hab)
            ((regQuotOrderIsoNormalSubobject hC X).monotone hac)) } := rfl

/-- Meet-semilattice on `EffEqRel X` in homological `C` via `effEqRelOrderIsoNormalSubobject`. -/
@[instance_reducible]
noncomputable def EffEqRel.semilatticeInf (hC : IsHomological C) (X : C) :
    SemilatticeInf (EffEqRel X) where
  __ := EffEqRel.instPartialOrder X
  inf a b := (effEqRelOrderIsoNormalSubobject hC X).symm
    ((@NormalSubobject.instSemilatticeInf C _ _ hC.hasFiniteLimits X).inf
      (effEqRelOrderIsoNormalSubobject hC X a) (effEqRelOrderIsoNormalSubobject hC X b))
  inf_le_left a _ := by
    have : HasFiniteLimits C := hC.hasFiniteLimits
    exact (effEqRelOrderIsoNormalSubobject hC X).symm_apply_le.mpr
      (inf_le_left (a := effEqRelOrderIsoNormalSubobject hC X a))
  inf_le_right _ b := by
    have : HasFiniteLimits C := hC.hasFiniteLimits
    exact (effEqRelOrderIsoNormalSubobject hC X).symm_apply_le.mpr
      (inf_le_right (b := effEqRelOrderIsoNormalSubobject hC X b))
  le_inf _ _ _ hab hac := by
    have : HasFiniteLimits C := hC.hasFiniteLimits
    exact (effEqRelOrderIsoNormalSubobject hC X).le_symm_apply.mpr
      (le_inf ((effEqRelOrderIsoNormalSubobject hC X).monotone hab)
        ((effEqRelOrderIsoNormalSubobject hC X).monotone hac))

/-- Evaluation of `(EffEqRel.semilatticeInf hC X).inf` via `effEqRelOrderIsoNormalSubobject`. -/
@[simp, grind =]
lemma EffEqRel.semilatticeInf_inf (hC : IsHomological C) (X : C) (a b : EffEqRel X) :
    (EffEqRel.semilatticeInf hC X).inf a b = (effEqRelOrderIsoNormalSubobject hC X).symm
      ((@NormalSubobject.instSemilatticeInf C _ _ hC.hasFiniteLimits X).inf
        (effEqRelOrderIsoNormalSubobject hC X a) (effEqRelOrderIsoNormalSubobject hC X b)) := rfl

/-- Definitional unfolding of `CategoryTheory.EffEqRel.semilatticeInf`. -/
lemma EffEqRel.semilatticeInf_def [HasFiniteLimits C] (hC : IsHomological C) (X : C) :
    EffEqRel.semilatticeInf hC X =
      { __ := EffEqRel.instPartialOrder X
        inf := fun a b ↦ (effEqRelOrderIsoNormalSubobject hC X).symm
          (effEqRelOrderIsoNormalSubobject hC X a ⊓ effEqRelOrderIsoNormalSubobject hC X b)
        inf_le_left := fun _ _ ↦
          (effEqRelOrderIsoNormalSubobject hC X).symm_apply_le.mpr inf_le_left
        inf_le_right := fun _ _ ↦
          (effEqRelOrderIsoNormalSubobject hC X).symm_apply_le.mpr inf_le_right
        le_inf := fun _ _ _ hab hac ↦ (effEqRelOrderIsoNormalSubobject hC X).le_symm_apply.mpr
          (le_inf ((effEqRelOrderIsoNormalSubobject hC X).monotone hab)
            ((effEqRelOrderIsoNormalSubobject hC X).monotone hac)) } := rfl

end HomologicalSemilatticeInf
section NormalSubobjectLattices
universe v u
variable {C : Type u} [Category.{v} C]

/-- Every homological Barr-exact category admits pushouts of regular epimorphisms. -/
theorem IsHomological.hasPushoutsOfRegularEpis_of_isBarrExact (hHom : IsHomological C)
    (hExact : IsBarrExact C) : HasPushoutsOfRegularEpis C :=
  hExact.hasPushoutsOfRegularEpis_of_isBournProtomodular fun {_} ↦ hHom.isBournProtomodular

/-- Lattice structure on `RegQuot X` in homological `C` with pushouts of regular epimorphisms. -/
@[instance_reducible]
noncomputable def RegQuot.lattice [HasZeroMorphisms C] (hC : IsHomological C)
    (hPush : HasPushoutsOfRegularEpis C) (X : C) : Lattice (RegQuot X) where
  __ := RegQuot.instPartialOrder X
  sup := (@RegQuot.semilatticeSup C _ hC.regular hPush X).sup
  le_sup_left := (@RegQuot.semilatticeSup C _ hC.regular hPush X).le_sup_left
  le_sup_right := (@RegQuot.semilatticeSup C _ hC.regular hPush X).le_sup_right
  sup_le := (@RegQuot.semilatticeSup C _ hC.regular hPush X).sup_le
  inf := (RegQuot.semilatticeInf hC X).inf
  inf_le_left := (RegQuot.semilatticeInf hC X).inf_le_left
  inf_le_right := (RegQuot.semilatticeInf hC X).inf_le_right
  le_inf := (RegQuot.semilatticeInf hC X).le_inf

/-- Join operation of `RegQuot.lattice` agrees with `RegQuot.semilatticeSup`. -/
@[simp, grind =]
lemma RegQuot.lattice_sup [HasZeroMorphisms C] (hC : IsHomological C)
    (hPush : HasPushoutsOfRegularEpis C) (X : C) (a b : RegQuot X) :
    (RegQuot.lattice hC hPush X).sup a b =
      (@RegQuot.semilatticeSup C _ hC.regular hPush X).sup a b := rfl

/-- Meet operation of `RegQuot.lattice` agrees with `RegQuot.semilatticeInf`. -/
@[simp, grind =]
lemma RegQuot.lattice_inf [HasZeroMorphisms C] (hC : IsHomological C)
    (hPush : HasPushoutsOfRegularEpis C) (X : C) (a b : RegQuot X) :
    (RegQuot.lattice hC hPush X).inf a b = (RegQuot.semilatticeInf hC X).inf a b := rfl

/-- Definitional unfolding of `CategoryTheory.RegQuot.lattice`. -/
lemma RegQuot.lattice_def [HasZeroMorphisms C] [Regular C] (hC : IsHomological C)
    (hPush : HasPushoutsOfRegularEpis C) (X : C) :
    RegQuot.lattice hC hPush X =
      { __ := RegQuot.instPartialOrder X, sup := (RegQuot.semilatticeSup hPush X).sup,
        le_sup_left := (RegQuot.semilatticeSup hPush X).le_sup_left,
        le_sup_right := (RegQuot.semilatticeSup hPush X).le_sup_right,
        sup_le := (RegQuot.semilatticeSup hPush X).sup_le,
        inf := (RegQuot.semilatticeInf hC X).inf,
        inf_le_left := (RegQuot.semilatticeInf hC X).inf_le_left,
        inf_le_right := (RegQuot.semilatticeInf hC X).inf_le_right,
        le_inf := (RegQuot.semilatticeInf hC X).le_inf } := rfl

/-- Lattice structure on `NormalSubobject X` in homological `C` with regular-epi pushouts. -/
@[instance_reducible]
noncomputable def NormalSubobject.lattice [HasZeroMorphisms C] (hC : IsHomological C)
    (hPush : HasPushoutsOfRegularEpis C) (X : C) : Lattice (NormalSubobject X) where
  __ := @NormalSubobject.instSemilatticeInf C _ _ hC.hasFiniteLimits X
  sup a b := regQuotOrderIsoNormalSubobject hC X
    ((@RegQuot.semilatticeSup C _ hC.regular hPush X).sup
      ((regQuotOrderIsoNormalSubobject hC X).symm a) ((regQuotOrderIsoNormalSubobject hC X).symm b))
  le_sup_left _ _ := (regQuotOrderIsoNormalSubobject hC X).symm.le_symm_apply.mpr
    ((@RegQuot.semilatticeSup C _ hC.regular hPush X).le_sup_left _ _)
  le_sup_right _ _ := (regQuotOrderIsoNormalSubobject hC X).symm.le_symm_apply.mpr
    ((@RegQuot.semilatticeSup C _ hC.regular hPush X).le_sup_right _ _)
  sup_le _ _ _ hac hbc := (regQuotOrderIsoNormalSubobject hC X).symm.symm_apply_le.mpr
    ((@RegQuot.semilatticeSup C _ hC.regular hPush X).sup_le _ _ _
      ((regQuotOrderIsoNormalSubobject hC X).symm.monotone hac)
      ((regQuotOrderIsoNormalSubobject hC X).symm.monotone hbc))

/-- Join operation of `NormalSubobject.lattice` via `regQuotOrderIsoNormalSubobject`. -/
@[simp, grind =]
lemma NormalSubobject.lattice_sup [HasZeroMorphisms C] (hC : IsHomological C)
    (hPush : HasPushoutsOfRegularEpis C) (X : C) (a b : NormalSubobject X) :
    (NormalSubobject.lattice hC hPush X).sup a b = regQuotOrderIsoNormalSubobject hC X
      ((@RegQuot.semilatticeSup C _ hC.regular hPush X).sup
        ((regQuotOrderIsoNormalSubobject hC X).symm a)
        ((regQuotOrderIsoNormalSubobject hC X).symm b)) := rfl

/-- Meet operation of `NormalSubobject.lattice` agrees with `NormalSubobject.instSemilatticeInf`. -/
@[simp, grind =]
lemma NormalSubobject.lattice_inf [HasZeroMorphisms C] (hC : IsHomological C)
    (hPush : HasPushoutsOfRegularEpis C) (X : C) (a b : NormalSubobject X) :
    (NormalSubobject.lattice hC hPush X).inf a b =
      (@NormalSubobject.instSemilatticeInf C _ _ hC.hasFiniteLimits X).inf a b := rfl

/-- Definitional unfolding of `CategoryTheory.NormalSubobject.lattice`. -/
lemma NormalSubobject.lattice_def [HasZeroMorphisms C] [Regular C] (hC : IsHomological C)
    (hPush : HasPushoutsOfRegularEpis C) (X : C) :
    NormalSubobject.lattice hC hPush X =
      { __ := NormalSubobject.instSemilatticeInf X
        sup := fun a b ↦ regQuotOrderIsoNormalSubobject hC X
          ((RegQuot.semilatticeSup hPush X).sup ((regQuotOrderIsoNormalSubobject hC X).symm a)
            ((regQuotOrderIsoNormalSubobject hC X).symm b))
        le_sup_left := fun _ _ ↦ (regQuotOrderIsoNormalSubobject hC X).symm.le_symm_apply.mpr
          ((RegQuot.semilatticeSup hPush X).le_sup_left _ _)
        le_sup_right := fun _ _ ↦ (regQuotOrderIsoNormalSubobject hC X).symm.le_symm_apply.mpr
          ((RegQuot.semilatticeSup hPush X).le_sup_right _ _)
        sup_le := fun _ _ _ hac hbc ↦ (regQuotOrderIsoNormalSubobject hC X).symm.symm_apply_le.mpr
          ((RegQuot.semilatticeSup hPush X).sup_le _ _ _
            ((regQuotOrderIsoNormalSubobject hC X).symm.monotone hac)
            ((regQuotOrderIsoNormalSubobject hC X).symm.monotone hbc)) } := rfl

/-- Unconditional lattice structure on `NormalSubobject X` in homological Barr-exact `C`. -/
@[instance_reducible]
noncomputable def NormalSubobject.latticeOfIsBarrExact [HasZeroMorphisms C] (hC : IsHomological C)
    (hExact : IsBarrExact C) (X : C) : Lattice (NormalSubobject X) :=
  NormalSubobject.lattice hC (hC.hasPushoutsOfRegularEpis_of_isBarrExact hExact) X

/-- Join operation of `NormalSubobject.latticeOfIsBarrExact`. -/
@[simp, grind =]
lemma NormalSubobject.latticeOfIsBarrExact_sup [HasZeroMorphisms C] (hC : IsHomological C)
    (hExact : IsBarrExact C) (X : C) (a b : NormalSubobject X) :
    (NormalSubobject.latticeOfIsBarrExact hC hExact X).sup a b =
      (NormalSubobject.lattice hC (hC.hasPushoutsOfRegularEpis_of_isBarrExact hExact) X).sup a b :=
  rfl

/-- Meet operation of `NormalSubobject.latticeOfIsBarrExact`. -/
@[simp, grind =]
lemma NormalSubobject.latticeOfIsBarrExact_inf [HasZeroMorphisms C] (hC : IsHomological C)
    (hExact : IsBarrExact C) (X : C) (a b : NormalSubobject X) :
    (NormalSubobject.latticeOfIsBarrExact hC hExact X).inf a b =
      (NormalSubobject.lattice hC (hC.hasPushoutsOfRegularEpis_of_isBarrExact hExact) X).inf a b :=
  rfl

/-- Definitional unfolding of `CategoryTheory.NormalSubobject.latticeOfIsBarrExact`. -/
lemma NormalSubobject.latticeOfIsBarrExact_def [HasZeroMorphisms C] (hC : IsHomological C)
    (hExact : IsBarrExact C) (X : C) :
    NormalSubobject.latticeOfIsBarrExact hC hExact X =
      NormalSubobject.lattice hC (hC.hasPushoutsOfRegularEpis_of_isBarrExact hExact) X := rfl

/-- Lattice structure on `EffEqRel X` in homological `C` with pushouts of regular epimorphisms. -/
@[instance_reducible]
noncomputable def EffEqRel.lattice [HasZeroMorphisms C] (hC : IsHomological C)
    (hPush : HasPushoutsOfRegularEpis C) (X : C) : Lattice (EffEqRel X) where
  __ := EffEqRel.instPartialOrder X
  sup a b := @regQuotOrderIsoEffEqRel C _ hC.regular X
    ((RegQuot.lattice hC hPush X).sup ((@regQuotOrderIsoEffEqRel C _ hC.regular X).symm a)
      ((@regQuotOrderIsoEffEqRel C _ hC.regular X).symm b))
  le_sup_left _ _ := (@regQuotOrderIsoEffEqRel C _ hC.regular X).symm.le_symm_apply.mpr
    ((RegQuot.lattice hC hPush X).le_sup_left _ _)
  le_sup_right _ _ := (@regQuotOrderIsoEffEqRel C _ hC.regular X).symm.le_symm_apply.mpr
    ((RegQuot.lattice hC hPush X).le_sup_right _ _)
  sup_le _ _ _ hac hbc := (@regQuotOrderIsoEffEqRel C _ hC.regular X).symm.symm_apply_le.mpr
    ((RegQuot.lattice hC hPush X).sup_le _ _ _
      ((@regQuotOrderIsoEffEqRel C _ hC.regular X).symm.monotone hac)
      ((@regQuotOrderIsoEffEqRel C _ hC.regular X).symm.monotone hbc))
  inf a b := @regQuotOrderIsoEffEqRel C _ hC.regular X
    ((RegQuot.lattice hC hPush X).inf ((@regQuotOrderIsoEffEqRel C _ hC.regular X).symm a)
      ((@regQuotOrderIsoEffEqRel C _ hC.regular X).symm b))
  inf_le_left _ _ := (@regQuotOrderIsoEffEqRel C _ hC.regular X).symm.symm_apply_le.mpr
    ((RegQuot.lattice hC hPush X).inf_le_left _ _)
  inf_le_right _ _ := (@regQuotOrderIsoEffEqRel C _ hC.regular X).symm.symm_apply_le.mpr
    ((RegQuot.lattice hC hPush X).inf_le_right _ _)
  le_inf _ _ _ hab hac := (@regQuotOrderIsoEffEqRel C _ hC.regular X).symm.le_symm_apply.mpr
    ((RegQuot.lattice hC hPush X).le_inf _ _ _
      ((@regQuotOrderIsoEffEqRel C _ hC.regular X).symm.monotone hab)
      ((@regQuotOrderIsoEffEqRel C _ hC.regular X).symm.monotone hac))

/-- Join operation of `EffEqRel.lattice` via `regQuotOrderIsoEffEqRel` and `RegQuot.lattice`. -/
@[simp, grind =]
lemma EffEqRel.lattice_sup [HasZeroMorphisms C] (hC : IsHomological C)
    (hPush : HasPushoutsOfRegularEpis C) (X : C) (a b : EffEqRel X) :
    (EffEqRel.lattice hC hPush X).sup a b = @regQuotOrderIsoEffEqRel C _ hC.regular X
      ((RegQuot.lattice hC hPush X).sup ((@regQuotOrderIsoEffEqRel C _ hC.regular X).symm a)
        ((@regQuotOrderIsoEffEqRel C _ hC.regular X).symm b)) := rfl

/-- Meet operation of `EffEqRel.lattice` via `regQuotOrderIsoEffEqRel` and `RegQuot.lattice`. -/
@[simp, grind =]
lemma EffEqRel.lattice_inf [HasZeroMorphisms C] (hC : IsHomological C)
    (hPush : HasPushoutsOfRegularEpis C) (X : C) (a b : EffEqRel X) :
    (EffEqRel.lattice hC hPush X).inf a b = @regQuotOrderIsoEffEqRel C _ hC.regular X
      ((RegQuot.lattice hC hPush X).inf ((@regQuotOrderIsoEffEqRel C _ hC.regular X).symm a)
        ((@regQuotOrderIsoEffEqRel C _ hC.regular X).symm b)) := rfl

/-- Definitional unfolding of `CategoryTheory.EffEqRel.lattice`. -/
lemma EffEqRel.lattice_def [HasZeroMorphisms C] [Regular C] (hC : IsHomological C)
    (hPush : HasPushoutsOfRegularEpis C) (X : C) :
    EffEqRel.lattice hC hPush X =
      { __ := EffEqRel.instPartialOrder X
        sup := fun a b ↦ regQuotOrderIsoEffEqRel X ((RegQuot.lattice hC hPush X).sup
          ((regQuotOrderIsoEffEqRel X).symm a) ((regQuotOrderIsoEffEqRel X).symm b))
        le_sup_left := fun _ _ ↦ (regQuotOrderIsoEffEqRel X).symm.le_symm_apply.mpr
          ((RegQuot.lattice hC hPush X).le_sup_left _ _)
        le_sup_right := fun _ _ ↦ (regQuotOrderIsoEffEqRel X).symm.le_symm_apply.mpr
          ((RegQuot.lattice hC hPush X).le_sup_right _ _)
        sup_le := fun _ _ _ hac hbc ↦ (regQuotOrderIsoEffEqRel X).symm.symm_apply_le.mpr
          ((RegQuot.lattice hC hPush X).sup_le _ _ _ ((regQuotOrderIsoEffEqRel X).symm.monotone hac)
            ((regQuotOrderIsoEffEqRel X).symm.monotone hbc))
        inf := fun a b ↦ regQuotOrderIsoEffEqRel X ((RegQuot.lattice hC hPush X).inf
          ((regQuotOrderIsoEffEqRel X).symm a) ((regQuotOrderIsoEffEqRel X).symm b))
        inf_le_left := fun _ _ ↦ (regQuotOrderIsoEffEqRel X).symm.symm_apply_le.mpr
          ((RegQuot.lattice hC hPush X).inf_le_left _ _)
        inf_le_right := fun _ _ ↦ (regQuotOrderIsoEffEqRel X).symm.symm_apply_le.mpr
          ((RegQuot.lattice hC hPush X).inf_le_right _ _)
        le_inf := fun _ _ _ hab hac ↦ (regQuotOrderIsoEffEqRel X).symm.le_symm_apply.mpr
          ((RegQuot.lattice hC hPush X).le_inf _ _ _ ((regQuotOrderIsoEffEqRel X).symm.monotone hab)
            ((regQuotOrderIsoEffEqRel X).symm.monotone hac)) } := rfl

end NormalSubobjectLattices
section NormalSubobjectWitnesses

/-- Positive non-vacuity witness: `NormalSubobject (ModuleCat.of ℤ ℤ)` is nontrivial. -/
lemma NormalSubobject.nontrivial_int : Nontrivial (NormalSubobject (ModuleCat.of ℤ ℤ)) :=
  have := RegQuot.nontrivial_int
  (regQuotOrderIsoNormalSubobject (isHomological_of_abelian (ModuleCat.{0} ℤ))
    (ModuleCat.of ℤ ℤ)).symm.toEquiv.nontrivial

/-- Positive non-vacuity witness: non-isomorphism normal monomorphism of nontrivial groups. -/
lemma exists_nontrivial_isNormalMono :
    ∃ (K X : GrpCat.{0}) (_ : Nontrivial K) (_ : Nontrivial X) (k : K ⟶ X) (_ : ¬ IsIso k),
      IsNormalMono k := by
  let G := Equiv.Perm (Fin 3)
  have hswap : (Equiv.swap (0 : Fin 3) 1 : G) ≠ 1 := by decide
  have : Nontrivial G := ⟨1, Equiv.swap 0 1, hswap.symm⟩
  let K : GrpCat.{0} := GrpCat.of G; let X : GrpCat.{0} := GrpCat.of (G × G)
  let k : K ⟶ X := GrpCat.ofHom (MonoidHom.inr G G)
  let g : X ⟶ K := GrpCat.ofHom (MonoidHom.fst G G)
  have hnot_iso : ¬ IsIso k := fun _ ↦
    hswap (ConcreteCategory.congr_hom ((cancel_epi k).mp rfl : g = 0) (Equiv.swap 0 1, 1))
  exact ⟨K, X, inferInstance, inferInstance, k, hnot_iso, ⟨{
    Z := K, g := g, w := rfl,
    isLimit := KernelFork.IsLimit.ofι _ _
      (fun u _ ↦ GrpCat.ofHom ((MonoidHom.snd G G).comp u.hom))
      (fun u hu ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        Prod.ext (ConcreteCategory.congr_hom hu w).symm rfl)
      (fun _ _ _ hm ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        congr_arg (fun p : G × G ↦ p.2) (ConcreteCategory.congr_hom hm w)) }⟩⟩

/-- Negative non-tautology witness: `0 : ℤ ⟶ ℤ` is not a normal monomorphism. -/
lemma not_isNormalMono_zero_int : ¬ IsNormalMono (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) :=
  fun h ↦ by
    have : Mono (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) := h.mono
    exact not_id_eq_zero_int ((cancel_mono (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)).mp (by simp))

end NormalSubobjectWitnesses
end CategoryTheory
