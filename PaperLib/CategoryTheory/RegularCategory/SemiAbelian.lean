module

public import PaperLib.CategoryTheory.RegularCategory.Protomodular
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.RegularCategory.Basic

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.GroupTheory.Coprod.Basic

/-!
# Regular Short Exact Sequences, Barr-Exact Categories, and Semi-Abelian Categories

This module develops regular short exact sequences and their cokernel characterization, internal
equivalence relations, Barr-exact and semi-abelian categories, the Regular Short Five Lemma, Bourn
regular pushouts and the $3 \times 3$ Short Exact Lemma, and realizations in `GrpCat` and
`ModuleCat R`.

## Main declarations
- `CategoryTheory.IsShortExact`, `CategoryTheory.IsShortExact.isColimitCokernelCofork`: regular
  short exact sequences and their cokernel characterization in protomodular categories.
- `CategoryTheory.IsInternalEqRel`, `CategoryTheory.IsBarrExact`, `CategoryTheory.IsSemiAbelian`:
  internal equivalence relations, Barr-exact categories, and semi-abelian categories.
- `CategoryTheory.IsShortExact.isIso_mid_of_isProtomodular`, `CategoryTheory.IsRegularPushout`,
  `CategoryTheory.isShortExact_top_iff_isShortExact_bot_of_three_by_three`: the Regular Short Five
  Lemma, regular pushout squares, and the Bourn $3 \times 3$ Short Exact Lemma.
- `GrpCat.regular`, `GrpCat.isBarrExact`, `GrpCat.isSemiAbelian`,
  `ModuleCat.isShortExact_ofHom_iff_exact`: group semi-abelianity and module short exactness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open ZeroObject

namespace CategoryTheory
universe v u
attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc

section RegularShortExactSequences
variable {C : Type u} [Category.{v} C]

/-- `(k, f)` is regular short exact if `k ≫ f = 0`, `k = ker(f)`, and `f` is a regular epi. -/
def IsShortExact [HasZeroMorphisms C] {K A B : C} (k : K ⟶ A) (f : A ⟶ B) : Prop :=
  ∃ w : k ≫ f = 0, Nonempty (IsLimit (KernelFork.ofι k w)) ∧ IsRegularEpi f

/-- Definitional characterization of `CategoryTheory.IsShortExact`. -/
@[grind =] lemma isShortExact_iff [HasZeroMorphisms C] {K A B : C} (k : K ⟶ A) (f : A ⟶ B) :
    IsShortExact k f ↔
      ∃ w : k ≫ f = 0, Nonempty (IsLimit (KernelFork.ofι k w)) ∧ IsRegularEpi f := Iff.rfl

/-- Every split short exact sequence `(k, f, s)` is a regular short exact sequence `(k, f)`. -/
lemma IsSplitShortExact.isShortExact [HasZeroMorphisms C] {K A B : C}
    {k : K ⟶ A} {f : A ⟶ B} {s : B ⟶ A} (h : IsSplitShortExact k f s) : IsShortExact k f := by
  have : IsSplitEpi f := ⟨⟨{ section_ := s, id := h.sec }⟩⟩
  exact ⟨h.w, ⟨h.isKernel⟩, inferInstance⟩
namespace IsShortExact
variable [HasZeroMorphisms C] {K A B : C} {k : K ⟶ A} {f : A ⟶ B}

/-- In a regular short exact sequence `(k, f)`, the composite `k ≫ f` is zero. -/
@[reassoc] lemma w (h : IsShortExact k f) : k ≫ f = 0 := h.choose

/-- In a regular short exact sequence `(k, f)`, `f` is a regular epimorphism. -/
lemma isRegularEpi_f (h : IsShortExact k f) : IsRegularEpi f := h.choose_spec.2

/-- A choice of limit witness exhibiting `k` as a kernel of `f`. -/
noncomputable abbrev isLimitKernelFork (h : IsShortExact k f) :
    IsLimit (KernelFork.ofι k h.w) := h.choose_spec.1.some

/-- A choice of `RegularEpi f` structure for a short exact sequence `(k, f)`. -/
noncomputable abbrev regularEpiF (h : IsShortExact k f) : RegularEpi f :=
  let _ := h.isRegularEpi_f; IsRegularEpi.getStruct f

/-- In a short exact sequence `(k, f)`, the kernel morphism `k` is a monomorphism. -/
lemma mono_k (h : IsShortExact k f) : Mono k := (Fork.IsLimit.regularMono h.isLimitKernelFork).mono

/-- In a short exact sequence `(k, f)`, the quotient morphism `f` is an epimorphism. -/
lemma epi_f (h : IsShortExact k f) : Epi f := h.regularEpiF.epi

/-- If `k` is a kernel of `f` and `f` is a cokernel of `k`, then `(k, f)` is short exact. -/
lemma of_isKernel_of_isCokernel {w : k ≫ f = 0}
    (hk : IsLimit (KernelFork.ofι k w)) (hf : IsColimit (CokernelCofork.ofπ f w)) :
    IsShortExact k f := by
  have : Epi f := epi_of_isColimit_cofork hf
  refine ⟨w, ⟨hk⟩, ⟨⟨{
    W := K, left := k, right := 0, w := by simp [w]
    isColimit := Cofork.IsColimit.mk _
      (fun s ↦ hf.desc (CokernelCofork.ofπ s.π (by simp [s.condition])))
      (fun s ↦ Cofork.IsColimit.π_desc hf)
      (fun s m hm ↦ (cancel_epi f).mp (hm.trans
        (Cofork.IsColimit.π_desc hf : f ≫ hf.desc (CokernelCofork.ofπ s.π _) = _).symm)) }⟩⟩⟩

/-- In a category with zero morphisms and equalizers satisfying `IsProtomodular C`, the right-hand
morphism `f` (admitting a kernel pair `pullback f f`) of any short exact sequence `(k, f)` is a
cokernel of `k`. -/
noncomputable abbrev isColimitCokernelCofork [HasEqualizers C] (hC : IsProtomodular C)
    [HasPullback f f] (h : IsShortExact k f) : IsColimit (CokernelCofork.ofπ f h.w) := by
  let hc : IsColimit (Cofork.ofπ f (pullback.condition (f := f) (g := f))) :=
    (effectiveEpiStructOfRegularEpi h.regularEpiF).isColimitCoforkOfIsPullback
      (IsPullback.of_hasPullback f f)
  let S := SplitShortExact.ofKernelPair h.isLimitKernelFork
  have hcoeq (s : CokernelCofork k) : pullback.fst f f ≫ s.π = pullback.snd f f ≫ s.π :=
    S.hom_ext_of_isProtomodular hC
      (by change pullback.lift 0 k (by simp [h.w]) ≫ pullback.fst f f ≫ s.π =
            pullback.lift 0 k (by simp [h.w]) ≫ pullback.snd f f ≫ s.π
          simp [CokernelCofork.condition])
      (by change pullback.lift (𝟙 A) (𝟙 A) rfl ≫ pullback.fst f f ≫ s.π =
            pullback.lift (𝟙 A) (𝟙 A) rfl ≫ pullback.snd f f ≫ s.π
          simp)
  exact Cofork.IsColimit.mk _ (fun s ↦ hc.desc (Cofork.ofπ s.π (hcoeq s)))
    (fun s ↦ Cofork.IsColimit.π_desc hc) (fun s m hm ↦ by
      have := h.epi_f
      exact (cancel_epi f).mp (hm.trans (Cofork.IsColimit.π_desc hc : f ≫ _ = s.π).symm))
end IsShortExact

/-- In a category with zero morphisms and equalizers satisfying `IsProtomodular C`, when `k` is a
kernel of `f` (`w : k ≫ f = 0`) and `f` admits a kernel pair `pullback f f`, `(k, f)` is short
exact if and only if `f` is a cokernel of `k`. -/
lemma isShortExact_iff_nonempty_isColimit_cokernelCofork [HasZeroMorphisms C] [HasEqualizers C]
    (hC : IsProtomodular C) {K A B : C} {k : K ⟶ A} {f : A ⟶ B} [HasPullback f f]
    {w : k ≫ f = 0} (hk : IsLimit (KernelFork.ofι k w)) :
    IsShortExact k f ↔ Nonempty (IsColimit (CokernelCofork.ofπ f w)) :=
  ⟨fun h ↦ ⟨h.isColimitCokernelCofork hC⟩, fun ⟨hf⟩ ↦ .of_isKernel_of_isCokernel hk hf⟩

/-- In an abelian category, `IsShortExact S.f S.g` holds if and only if `S.ShortExact` holds. -/
lemma ShortComplex.isShortExact_iff_shortExact [Abelian C] (S : ShortComplex C) :
    IsShortExact S.f S.g ↔ S.ShortExact :=
  ⟨fun h ↦ ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel h.isLimitKernelFork)
    h.mono_k h.epi_f, fun h ↦ IsShortExact.of_isKernel_of_isCokernel h.fIsKernel h.gIsCokernel⟩

end RegularShortExactSequences
section BarrExactAndSemiAbelianCategories
variable {C : Type u} [Category.{v} C]

/-- A parallel pair `r₁, r₂ : R ⟶ X` is an internal equivalence relation if it is jointly monic,
reflexive, symmetric, and internally transitive. -/
def IsInternalEqRel {R X : C} (r₁ r₂ : R ⟶ X) : Prop :=
  (∀ ⦃W : C⦄ ⦃u v : W ⟶ R⦄, u ≫ r₁ = v ≫ r₁ → u ≫ r₂ = v ≫ r₂ → u = v) ∧
    (∃ δ : X ⟶ R, δ ≫ r₁ = 𝟙 X ∧ δ ≫ r₂ = 𝟙 X) ∧ (∃ σ : R ⟶ R, σ ≫ r₁ = r₂ ∧ σ ≫ r₂ = r₁) ∧
    (∀ ⦃W : C⦄ (a b : W ⟶ R), a ≫ r₂ = b ≫ r₁ → ∃ c : W ⟶ R, c ≫ r₁ = a ≫ r₁ ∧ c ≫ r₂ = b ≫ r₂)

/-- Definitional characterization of `CategoryTheory.IsInternalEqRel`. -/
@[grind =] lemma isInternalEqRel_iff {R X : C} (r₁ r₂ : R ⟶ X) :
    IsInternalEqRel r₁ r₂ ↔
      (∀ ⦃W : C⦄ ⦃u v : W ⟶ R⦄, u ≫ r₁ = v ≫ r₁ → u ≫ r₂ = v ≫ r₂ → u = v) ∧
        (∃ δ : X ⟶ R, δ ≫ r₁ = 𝟙 X ∧ δ ≫ r₂ = 𝟙 X) ∧ (∃ σ : R ⟶ R, σ ≫ r₁ = r₂ ∧ σ ≫ r₂ = r₁) ∧
        (∀ ⦃W : C⦄ (a b : W ⟶ R), a ≫ r₂ = b ≫ r₁ →
          ∃ c : W ⟶ R, c ≫ r₁ = a ≫ r₁ ∧ c ≫ r₂ = b ≫ r₂) := Iff.rfl

/-- Any internal equivalence relation `(r₁, r₂)` is jointly monomorphic. -/
lemma IsInternalEqRel.hom_ext {R X W : C} {r₁ r₂ : R ⟶ X} (h : IsInternalEqRel r₁ r₂)
    {u v : W ⟶ R} (h₁ : u ≫ r₁ = v ≫ r₁) (h₂ : u ≫ r₂ = v ≫ r₂) : u = v := h.1 h₁ h₂

/-- Any internal equivalence relation `(r₁, r₂)` admits a common reflexivity section `δ`. -/
lemma IsInternalEqRel.refl {R X : C} {r₁ r₂ : R ⟶ X} (h : IsInternalEqRel r₁ r₂) :
    ∃ δ : X ⟶ R, δ ≫ r₁ = 𝟙 X ∧ δ ≫ r₂ = 𝟙 X := h.2.1

/-- Any internal equivalence relation `(r₁, r₂)` admits a symmetry morphism `σ`. -/
lemma IsInternalEqRel.symm {R X : C} {r₁ r₂ : R ⟶ X} (h : IsInternalEqRel r₁ r₂) :
    ∃ σ : R ⟶ R, σ ≫ r₁ = r₂ ∧ σ ≫ r₂ = r₁ := h.2.2.1

/-- Internal transitivity witness for composable morphisms into an internal equivalence relation. -/
lemma IsInternalEqRel.trans {R X W : C} {r₁ r₂ : R ⟶ X} (h : IsInternalEqRel r₁ r₂)
    (a b : W ⟶ R) (hab : a ≫ r₂ = b ≫ r₁) :
    ∃ c : W ⟶ R, c ≫ r₁ = a ≫ r₁ ∧ c ≫ r₂ = b ≫ r₂ := h.2.2.2 a b hab

/-- Every kernel pair `IsKernelPair f r₁ r₂` is an internal equivalence relation on `X`. -/
lemma IsKernelPair.isInternalEqRel {R X Y : C} {f : X ⟶ Y} {r₁ r₂ : R ⟶ X}
    (h : IsKernelPair f r₁ r₂) : IsInternalEqRel r₁ r₂ :=
  ⟨fun _ _ _ h₁ h₂ ↦ h.hom_ext h₁ h₂, ⟨h.lift (𝟙 X) (𝟙 X) rfl, h.lift_fst _ _ _, h.lift_snd _ _ _⟩,
    ⟨h.lift r₂ r₁ h.w.symm, h.lift_fst _ _ _, h.lift_snd _ _ _⟩, fun _ a b hab ↦
      ⟨h.lift (a ≫ r₁) (b ≫ r₂) (by rw [assoc, h.w, ← assoc, hab, assoc, h.w, assoc]),
        h.lift_fst _ _ _, h.lift_snd _ _ _⟩⟩

variable (C) in
/-- `C` is Barr-exact if it is regular and every internal equivalence relation is a kernel pair. -/
def IsBarrExact : Prop :=
  Nonempty (Regular C) ∧
    ∀ ⦃R X : C⦄ (r₁ r₂ : R ⟶ X), IsInternalEqRel r₁ r₂ → ∃ (Y : C) (f : X ⟶ Y), IsKernelPair f r₁ r₂

/-- Definitional characterization of `CategoryTheory.IsBarrExact`. -/
@[grind =] lemma isBarrExact_iff :
    IsBarrExact C ↔ Nonempty (Regular C) ∧ ∀ ⦃R X : C⦄ (r₁ r₂ : R ⟶ X), IsInternalEqRel r₁ r₂ →
      ∃ (Y : C) (f : X ⟶ Y), IsKernelPair f r₁ r₂ := Iff.rfl

/-- Every Barr-exact category is a regular category. -/
lemma IsBarrExact.regular (h : IsBarrExact C) : Regular C := h.1.some

/-- In a Barr-exact category, every internal equivalence relation is a kernel pair. -/
lemma IsBarrExact.exists_isKernelPair (h : IsBarrExact C) {R X : C} {r₁ r₂ : R ⟶ X}
    (hr : IsInternalEqRel r₁ r₂) : ∃ (Y : C) (f : X ⟶ Y), IsKernelPair f r₁ r₂ := h.2 r₁ r₂ hr

/-- Every abelian category is a regular category. -/
instance instRegularOfAbelian [Abelian C] : Regular C where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback sq hg := by
        simp only [MorphismProperty.regularEpi_iff] at hg ⊢
        have : Epi _ := hg.regularEpi.some.epi
        have : Epi _ := (MorphismProperty.epimorphisms C).of_isPullback sq (by simpa using this)
        exact IsRegularEpiCategory.regularEpiOfEpi _ }

variable (C) in
/-- Every abelian category is Barr-exact. -/
lemma isBarrExact_of_abelian [Abelian C] : IsBarrExact C := by
  refine ⟨⟨inferInstance⟩, fun {R X} r₁ r₂ hr ↦ ?_⟩
  obtain ⟨δ, hδ₁, hδ₂⟩ := hr.refl
  let k : kernel r₁ ⟶ R := kernel.ι r₁
  have : Mono (k ≫ r₂) := ⟨fun {W} u v huv ↦ (cancel_mono k).1
    (hr.hom_ext (by simp [k, kernel.condition]) (by simpa [assoc] using huv))⟩
  let nm : NormalMono (k ≫ r₂) := normalMonoOfMono (k ≫ r₂)
  have hw_eq : r₁ ≫ nm.g = r₂ ≫ nm.g := by
    let l : R ⟶ kernel r₁ := kernel.lift r₁ (𝟙 R - r₁ ≫ δ)
      (by rw [sub_comp, id_comp, assoc, hδ₁, comp_id, sub_self])
    have hli : l ≫ (k ≫ r₂) = r₂ - r₁ := by
      rw [← assoc, kernel.lift_ι, sub_comp, id_comp, assoc, hδ₂, comp_id]
    have hdiff : (r₂ - r₁) ≫ nm.g = 0 := by rw [← hli, assoc, nm.w, comp_zero]
    exact (sub_eq_zero.mp (by rwa [sub_comp] at hdiff)).symm
  let lsub (s : PullbackCone nm.g nm.g) := KernelFork.IsLimit.lift' nm.isLimit (s.snd - s.fst)
    (by rw [sub_comp, s.condition, sub_self])
  have hfac (s : PullbackCone nm.g nm.g) : (lsub s).val ≫ (k ≫ r₂) = s.snd - s.fst :=
      (lsub s).property
  refine ⟨nm.Z, nm.g, ⟨⟨hw_eq⟩, ⟨PullbackCone.IsLimit.mk hw_eq
    (fun s ↦ s.fst ≫ δ + (lsub s).val ≫ k)
    (fun s ↦ by rw [add_comp, assoc, hδ₁, comp_id, assoc, kernel.condition, comp_zero, add_zero])
    (fun s ↦ by rw [add_comp, assoc, hδ₂, comp_id, assoc, hfac s, add_sub_cancel])
    (fun s m hm₁ hm₂ ↦ hr.hom_ext
      (by rw [hm₁, add_comp, assoc, hδ₁, comp_id, assoc, kernel.condition, comp_zero, add_zero])
      (by rw [hm₂, add_comp, assoc, hδ₂, comp_id, assoc, hfac s, add_sub_cancel]))⟩⟩⟩

variable (C) in
/-- A category `C` with zero morphisms is semi-abelian if it has a zero object, is
pointed-protomodular and Barr-exact, and has binary coproducts and cokernels. -/
def IsSemiAbelian [HasZeroMorphisms C] : Prop :=
  Nonempty (HasZeroObject C) ∧ IsProtomodular C ∧ IsBarrExact C ∧
    HasBinaryCoproducts C ∧ HasCokernels C

/-- Definitional characterization of `CategoryTheory.IsSemiAbelian`. -/
@[grind =] lemma isSemiAbelian_iff [HasZeroMorphisms C] :
    IsSemiAbelian C ↔ Nonempty (HasZeroObject C) ∧ IsProtomodular C ∧ IsBarrExact C ∧
      HasBinaryCoproducts C ∧ HasCokernels C := Iff.rfl

namespace IsSemiAbelian
variable [HasZeroMorphisms C]
/-- Every semi-abelian category has a zero object. -/
lemma hasZeroObject (h : IsSemiAbelian C) : HasZeroObject C := h.1.some

/-- Every semi-abelian category is pointed-protomodular. -/
lemma isProtomodular (h : IsSemiAbelian C) : IsProtomodular C := h.2.1

/-- Every semi-abelian category is Barr-exact. -/
lemma isBarrExact (h : IsSemiAbelian C) : IsBarrExact C := h.2.2.1

/-- Every semi-abelian category is a regular category. -/
lemma regular (h : IsSemiAbelian C) : Regular C := h.isBarrExact.regular

/-- Every semi-abelian category has binary coproducts. -/
lemma hasBinaryCoproducts (h : IsSemiAbelian C) : HasBinaryCoproducts C := h.2.2.2.1

/-- Every semi-abelian category has cokernels. -/
lemma hasCokernels (h : IsSemiAbelian C) : HasCokernels C := h.2.2.2.2
end IsSemiAbelian

variable (C) in
/-- Every abelian category is semi-abelian. -/
lemma isSemiAbelian_of_abelian [Abelian C] : IsSemiAbelian C :=
  ⟨⟨inferInstance⟩, isProtomodular_of_abelian C, isBarrExact_of_abelian C,
    inferInstance, inferInstance⟩

end BarrExactAndSemiAbelianCategories
section RegularShortFiveLemma
variable {C : Type u} [Category.{v} C]

/-- In a regular category, every strong epimorphism is a regular epimorphism. -/
lemma isRegularEpi_of_strongEpi [Regular C] {X Y : C} (f : X ⟶ Y) [StrongEpi f] :
    IsRegularEpi f := by
  let F := Regular.strongEpiMonoFactorisation f
  have : StrongEpi (F.e ≫ F.m) := by rwa [F.fac]
  have : StrongEpi F.m := strongEpi_of_strongEpi F.e F.m; have := isIso_of_mono_of_strongEpi F.m
  let eArrow : Arrow.mk F.e ≅ Arrow.mk f :=
    Arrow.isoMk (Iso.refl X) (asIso F.m) (by dsimp [Arrow.mk]; simp [F.fac])
  exact ⟨⟨RegularEpi.ofArrowIso eArrow (IsRegularEpi.getStruct F.e)⟩⟩

/-- If `k₀ = ker(f₀)` and `hp : IsPullback p₁ p₂ f₀ b`, then `hp.lift k₀ 0 _` is `ker(p₂)`. -/
noncomputable abbrev IsPullback.isLimitKernelForkLift [HasZeroMorphisms C] {K₀ A₀ B₀ B₁ P : C}
    {k₀ : K₀ ⟶ A₀} {f₀ : A₀ ⟶ B₀} {b : B₁ ⟶ B₀} {p₁ : P ⟶ A₀} {p₂ : P ⟶ B₁}
    {w₀ : k₀ ≫ f₀ = 0} (hk₀ : IsLimit (KernelFork.ofι k₀ w₀)) (hp : IsPullback p₁ p₂ f₀ b) :
    IsLimit (KernelFork.ofι (hp.lift k₀ 0 (by simp [w₀])) (hp.lift_snd k₀ 0 (by simp [w₀]))) := by
  let l {W : C} (x : W ⟶ P) (hx : x ≫ p₂ = 0) :=
    KernelFork.IsLimit.lift' hk₀ (x ≫ p₁) (by rw [assoc, hp.w, ← assoc, hx, zero_comp])
  exact KernelFork.IsLimit.ofι _ _ (fun x hx ↦ (l x hx).val)
    (fun x hx ↦ hp.hom_ext (by rw [assoc, hp.lift_fst]; exact (l x hx).property)
      (by rw [assoc, hp.lift_snd, comp_zero, hx]))
    (fun x hx m hm ↦ Fork.IsLimit.hom_ext hk₀
      ((by simpa using hm =≫ p₁ : m ≫ k₀ = x ≫ p₁).trans (l x hx).property.symm))

/-- Pulling back a short exact sequence `(k₀, f₀)` along `b` in a regular category yields a short
exact sequence with kernel `K₀`. -/
lemma IsShortExact.of_isPullback [HasZeroMorphisms C] [Regular C] {K₀ A₀ B₀ B₁ P : C}
    {k₀ : K₀ ⟶ A₀} {f₀ : A₀ ⟶ B₀} {b : B₁ ⟶ B₀} {p₁ : P ⟶ A₀} {p₂ : P ⟶ B₁}
    (h₀ : IsShortExact k₀ f₀) (hp : IsPullback p₁ p₂ f₀ b) :
    IsShortExact (hp.lift k₀ 0 (by simp [h₀.w])) p₂ :=
  ⟨hp.lift_snd k₀ 0 (by simp [h₀.w]), ⟨hp.isLimitKernelForkLift h₀.isLimitKernelFork⟩,
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback hp h₀.isRegularEpi_f⟩

/-- In a commutative diagram with kernel rows `k₁ = ker(f₁)` and `k₀ = ker(f₀)` and a pullback
`hp : IsPullback p₁ p₂ f₀ b`, the induced square on kernels and `hp.lift a f₁ comm_f` is a
pullback square. -/
lemma isPullback_kernel_of_isPullback [HasZeroMorphisms C] {K₁ A₁ B₁ K₀ A₀ B₀ P : C}
    {k₁ : K₁ ⟶ A₁} {f₁ : A₁ ⟶ B₁} {k₀ : K₀ ⟶ A₀} {f₀ : A₀ ⟶ B₀} {k : K₁ ⟶ K₀} {a : A₁ ⟶ A₀}
    {b : B₁ ⟶ B₀} {p₁ : P ⟶ A₀} {p₂ : P ⟶ B₁} {w₁ : k₁ ≫ f₁ = 0} {w₀ : k₀ ≫ f₀ = 0}
    (hk₁ : IsLimit (KernelFork.ofι k₁ w₁)) (hk₀ : IsLimit (KernelFork.ofι k₀ w₀))
    (comm_k : k ≫ k₀ = k₁ ≫ a) (comm_f : a ≫ f₀ = f₁ ≫ b) (hp : IsPullback p₁ p₂ f₀ b) :
    IsPullback k₁ k (hp.lift a f₁ comm_f) (hp.lift k₀ 0 (by simp [w₀])) := by
  have : Mono k₀ := (Fork.IsLimit.regularMono hk₀).mono
  have hcomm : k₁ ≫ hp.lift a f₁ comm_f = k ≫ hp.lift k₀ 0 (by simp [w₀]) :=
    hp.hom_ext (by simp [comm_k]) (by simp [w₁])
  let l (s : PullbackCone (hp.lift a f₁ comm_f) (hp.lift k₀ 0 (by simp [w₀]))) :=
    KernelFork.IsLimit.lift' hk₁ s.fst (by simpa using s.condition =≫ p₂)
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm (fun s ↦ (l s).val) (fun s ↦ (l s).property)
    (fun s ↦ by rw [← cancel_mono k₀, assoc, comm_k, ← assoc]
                exact ((l s).property =≫ a).trans (by simpa using s.condition =≫ p₁))
    (fun s m hm₁ _ ↦ Fork.IsLimit.hom_ext hk₁ (hm₁.trans (l s).property.symm))⟩⟩

/-- In a regular category, if `hp.lift a f₁ comm_f : A₁ ⟶ P` in a commutative diagram with kernel
rows `k₁ = ker(f₁)` and `k₀ = ker(f₀)` is a regular epimorphism, then `k : K₁ ⟶ K₀` is a regular
epimorphism. -/
lemma isRegularEpi_kernel_of_isRegularEpi_lift [HasZeroMorphisms C] [Regular C]
    {K₁ A₁ B₁ K₀ A₀ B₀ P : C} {k₁ : K₁ ⟶ A₁} {f₁ : A₁ ⟶ B₁} {k₀ : K₀ ⟶ A₀} {f₀ : A₀ ⟶ B₀}
    {k : K₁ ⟶ K₀} {a : A₁ ⟶ A₀} {b : B₁ ⟶ B₀} {p₁ : P ⟶ A₀} {p₂ : P ⟶ B₁}
    {w₁ : k₁ ≫ f₁ = 0} {w₀ : k₀ ≫ f₀ = 0} (hk₁ : IsLimit (KernelFork.ofι k₁ w₁))
    (hk₀ : IsLimit (KernelFork.ofι k₀ w₀)) (comm_k : k ≫ k₀ = k₁ ≫ a) (comm_f : a ≫ f₀ = f₁ ≫ b)
    (hp : IsPullback p₁ p₂ f₀ b) [hr : IsRegularEpi (hp.lift a f₁ comm_f)] : IsRegularEpi k :=
  Regular.regularEpiIsStableUnderBaseChange.of_isPullback
    (isPullback_kernel_of_isPullback hk₁ hk₀ comm_k comm_f hp) hr
namespace IsShortExact
variable [HasZeroMorphisms C] {K₁ A₁ B₁ K₂ A₂ B₂ : C}
  {k₁ : K₁ ⟶ A₁} {f₁ : A₁ ⟶ B₁} {k₂ : K₂ ⟶ A₂} {f₂ : A₂ ⟶ B₂}

/-- Monomorphism part of the Short Five Lemma in a pointed category satisfying `IsProtomodular C`:
if `τK` and `τB` are monomorphisms and `τA` admits a kernel pair, then `τA` is a monomorphism. -/
lemma mono_mid_of_isProtomodular [HasZeroObject C] (hC : IsProtomodular C)
    (h₁ : IsShortExact k₁ f₁) (h₂ : IsShortExact k₂ f₂) (τK : K₁ ⟶ K₂) (τA : A₁ ⟶ A₂)
    (τB : B₁ ⟶ B₂) [HasPullback τA τA] (comm_k : τK ≫ k₂ = k₁ ≫ τA) (comm_f : τA ≫ f₂ = f₁ ≫ τB)
    [Mono τK] [Mono τB] : Mono τA := by
  have := h₂.mono_k
  refine mono_of_zero_kernel_of_isProtomodular hC τA fun {W} u hu ↦ ?_
  have hu_f₁ : u ≫ f₁ = 0 := by
    rw [← cancel_mono τB, assoc, ← comm_f, ← assoc, hu, zero_comp, zero_comp]
  obtain ⟨l, hl : l ≫ k₁ = u⟩ := KernelFork.IsLimit.lift' h₁.isLimitKernelFork u hu_f₁
  have hl_zero : l = 0 := by
    rw [← cancel_mono τK, ← cancel_mono k₂, assoc, comm_k, ← assoc, hl, hu, zero_comp, zero_comp]
  rw [← hl, hl_zero, zero_comp]

/-- Regular-epimorphism part of the Regular Short Five Lemma in a regular category with zero
morphisms satisfying `IsProtomodular C`: if `τK` is a regular epimorphism and `τB` is an
isomorphism, then `τA` is a regular epimorphism. -/
lemma isRegularEpi_mid_of_isProtomodular [Regular C] (hC : IsProtomodular C)
    (h₁ : IsShortExact k₁ f₁) (h₂ : IsShortExact k₂ f₂) (τK : K₁ ⟶ K₂) (τA : A₁ ⟶ A₂)
    (τB : B₁ ⟶ B₂) (comm_k : τK ≫ k₂ = k₁ ≫ τA) (comm_f : τA ≫ f₂ = f₁ ≫ τB)
    [IsRegularEpi τK] [IsIso τB] : IsRegularEpi τA := by
  have := h₁.isRegularEpi_f
  let F := Regular.strongEpiMonoFactorisation τA
  have hsq : CommSq (k₁ ≫ F.e) τK F.m k₂ := ⟨by rw [assoc, F.fac, comm_k]⟩
  let p₁ := pullback.fst (f₁ ≫ τB) f₂; let p₂ := pullback.snd (f₁ ≫ τB) f₂
  have hp : IsPullback p₁ p₂ (f₁ ≫ τB) f₂ := IsPullback.of_hasPullback (f₁ ≫ τB) f₂
  have : IsRegularEpi (f₁ ≫ τB) :=
    ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk (Iso.refl A₁) (asIso τB) (by simp)) h₁.regularEpiF⟩⟩
  have : IsRegularEpi p₂ := inferInstance
  let S : SplitShortExact C :=
    ⟨hp.flip.lift k₂ 0 (by simp [h₂.w]), p₁, pullback.lift (𝟙 A₁) τA (by simp [comm_f]),
      hp.flip.lift_snd k₂ 0 (by simp [h₂.w]), hp.flip.isLimitKernelForkLift h₂.isLimitKernelFork,
      pullback.lift_fst _ _ _⟩
  let mP := pullback.fst p₂ F.m; let pI := pullback.snd p₂ F.m
  have : IsIso mP := SplitShortExact.isIso_of_mono_of_fac_of_isProtomodular hC S mP
    (pullback.lift S.k hsq.lift (by simp [S, hsq.fac_right]))
    (pullback.lift S.s F.e (by simp [S, p₂, F.fac]))
    (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
  have : IsRegularEpi (mP ≫ p₂) :=
    ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk (asIso mP).symm (Iso.refl A₂) (by simp))
      (IsRegularEpi.getStruct p₂)⟩⟩
  have : StrongEpi (pI ≫ F.m) := by rw [← pullback.condition (f := p₂) (g := F.m)]; infer_instance
  have : StrongEpi F.m := strongEpi_of_strongEpi pI F.m; have := isIso_of_mono_of_strongEpi F.m
  have : StrongEpi τA := by rw [← F.fac]; exact strongEpi_comp F.e F.m
  exact isRegularEpi_of_strongEpi τA

/-- The Regular Short Five Lemma in a pointed regular category satisfying `IsProtomodular C`. -/
theorem isIso_mid_of_isProtomodular [HasZeroObject C] [Regular C] (hC : IsProtomodular C)
    (h₁ : IsShortExact k₁ f₁) (h₂ : IsShortExact k₂ f₂) (τK : K₁ ⟶ K₂) (τA : A₁ ⟶ A₂)
    (τB : B₁ ⟶ B₂) (comm_k : τK ≫ k₂ = k₁ ≫ τA) (comm_f : τA ≫ f₂ = f₁ ≫ τB)
    [IsIso τK] [IsIso τB] : IsIso τA := by
  have : IsRegularEpi τK := ⟨⟨RegularEpi.ofIso (asIso τK)⟩⟩
  have : IsRegularEpi τA := h₁.isRegularEpi_mid_of_isProtomodular hC h₂ τK τA τB comm_k comm_f
  have : Mono τA := h₁.mono_mid_of_isProtomodular hC h₂ τK τA τB comm_k comm_f
  exact isIso_of_mono_of_strongEpi τA

/-- The Regular Short Five Lemma in a semi-abelian category. -/
theorem isIso_mid_of_isSemiAbelian (hC : IsSemiAbelian C)
    (h₁ : IsShortExact k₁ f₁) (h₂ : IsShortExact k₂ f₂) (τK : K₁ ⟶ K₂) (τA : A₁ ⟶ A₂)
    (τB : B₁ ⟶ B₂) (comm_k : τK ≫ k₂ = k₁ ≫ τA) (comm_f : τA ≫ f₂ = f₁ ≫ τB)
    [IsIso τK] [IsIso τB] : IsIso τA := by
  have := hC.hasZeroObject; have := hC.regular
  exact h₁.isIso_mid_of_isProtomodular hC.isProtomodular h₂ τK τA τB comm_k comm_f
end IsShortExact
end RegularShortFiveLemma
section RegularPushoutsAndThreeByThree
variable {C : Type u} [Category.{v} C]

/-- A commutative square `(f₁ : A₁ ⟶ B₁, a : A₁ ⟶ A₀, b : B₁ ⟶ B₀, f₀ : A₀ ⟶ B₀)` in `C` is a
regular pushout (double extension) if `f₁ ≫ b = a ≫ f₀`, all four morphisms are regular
epimorphisms, and for some pullback cone `(P, p₁, p₂)` of `(f₀, b)`, `hp.lift a f₁ w.symm : A₁ ⟶ P`
is a regular epimorphism. -/
def IsRegularPushout {A₁ B₁ A₀ B₀ : C} (f₁ : A₁ ⟶ B₁) (a : A₁ ⟶ A₀)
    (b : B₁ ⟶ B₀) (f₀ : A₀ ⟶ B₀) : Prop :=
  ∃ w : f₁ ≫ b = a ≫ f₀, IsRegularEpi f₁ ∧ IsRegularEpi a ∧ IsRegularEpi b ∧ IsRegularEpi f₀ ∧
    ∃ (P : C) (p₁ : P ⟶ A₀) (p₂ : P ⟶ B₁) (hp : IsPullback p₁ p₂ f₀ b),
      IsRegularEpi (hp.lift a f₁ w.symm)

/-- Definitional characterization of `CategoryTheory.IsRegularPushout`. -/
@[grind =] lemma isRegularPushout_iff {A₁ B₁ A₀ B₀ : C} (f₁ : A₁ ⟶ B₁) (a : A₁ ⟶ A₀)
    (b : B₁ ⟶ B₀) (f₀ : A₀ ⟶ B₀) :
    IsRegularPushout f₁ a b f₀ ↔ ∃ w : f₁ ≫ b = a ≫ f₀,
      IsRegularEpi f₁ ∧ IsRegularEpi a ∧ IsRegularEpi b ∧ IsRegularEpi f₀ ∧
        ∃ (P : C) (p₁ : P ⟶ A₀) (p₂ : P ⟶ B₁) (hp : IsPullback p₁ p₂ f₀ b),
          IsRegularEpi (hp.lift a f₁ w.symm) := Iff.rfl
namespace IsRegularPushout
variable {A₁ B₁ A₀ B₀ : C} {f₁ : A₁ ⟶ B₁} {a : A₁ ⟶ A₀} {b : B₁ ⟶ B₀} {f₀ : A₀ ⟶ B₀}

/-- Commutativity `f₁ ≫ b = a ≫ f₀` of a regular pushout square. -/
@[reassoc] lemma w (h : IsRegularPushout f₁ a b f₀) : f₁ ≫ b = a ≫ f₀ := h.choose

/-- The top morphism `f₁` of a regular pushout square is a regular epimorphism. -/
lemma isRegularEpi_top (h : IsRegularPushout f₁ a b f₀) : IsRegularEpi f₁ := h.choose_spec.1

/-- The left morphism `a` of a regular pushout square is a regular epimorphism. -/
lemma isRegularEpi_left (h : IsRegularPushout f₁ a b f₀) : IsRegularEpi a := h.choose_spec.2.1

/-- The right morphism `b` of a regular pushout square is a regular epimorphism. -/
lemma isRegularEpi_right (h : IsRegularPushout f₁ a b f₀) : IsRegularEpi b := h.choose_spec.2.2.1

/-- The bottom morphism `f₀` of a regular pushout square is a regular epimorphism. -/
lemma isRegularEpi_bot (h : IsRegularPushout f₁ a b f₀) : IsRegularEpi f₀ := h.choose_spec.2.2.2.1

/-- For any pullback cone `(P, p₁, p₂)` of `(f₀, b)`, `hp.lift a f₁ h.w.symm : A₁ ⟶ P` of a regular
pushout square is a regular epimorphism. -/
lemma isRegularEpi_lift (h : IsRegularPushout f₁ a b f₀)
    {P : C} {p₁ : P ⟶ A₀} {p₂ : P ⟶ B₁} (hp : IsPullback p₁ p₂ f₀ b) :
    IsRegularEpi (hp.lift a f₁ h.w.symm) := by
  obtain ⟨P₀, p₁₀, p₂₀, hp₀, _⟩ := h.choose_spec.2.2.2.2
  let e : P₀ ≅ P := hp₀.isLimit.conePointUniqueUpToIso hp.isLimit
  have he₁ : e.hom ≫ p₁ = p₁₀ := hp₀.isLimit.conePointUniqueUpToIso_hom_comp hp.isLimit .left
  have he₂ : e.hom ≫ p₂ = p₂₀ := hp₀.isLimit.conePointUniqueUpToIso_hom_comp hp.isLimit .right
  have h_fac : hp₀.lift a f₁ h.w.symm ≫ e.hom = hp.lift a f₁ h.w.symm :=
    hp.hom_ext (by rw [assoc, he₁, hp₀.lift_fst, hp.lift_fst])
      (by rw [assoc, he₂, hp₀.lift_snd, hp.lift_snd])
  exact ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk (Iso.refl A₁) e (by simp [h_fac]))
    (IsRegularEpi.getStruct (hp₀.lift a f₁ h.w.symm))⟩⟩

/-- Regular pushouts are symmetric: transposing `(f₁, a, b, f₀)` yields `(a, f₁, f₀, b)`. -/
lemma flip (h : IsRegularPushout f₁ a b f₀) : IsRegularPushout a f₁ f₀ b := by
  obtain ⟨P, p₁, p₂, hp, hr⟩ := h.choose_spec.2.2.2.2
  refine ⟨h.w.symm, h.isRegularEpi_left, h.isRegularEpi_top, h.isRegularEpi_bot,
    h.isRegularEpi_right, P, p₂, p₁, hp.flip, ?_⟩
  have h_eq : hp.flip.lift f₁ a h.w = hp.lift a f₁ h.w.symm := hp.hom_ext (by simp) (by simp)
  rwa [h_eq]

/-- The identity square `(f, 𝟙 A, 𝟙 B, f)` on a regular epimorphism `f` is a regular pushout. -/
lemma of_id_left {A B : C} (f : A ⟶ B) [IsRegularEpi f] : IsRegularPushout f (𝟙 A) (𝟙 B) f := by
  have hp : IsPullback (𝟙 A) f f (𝟙 B) := IsPullback.of_horiz_isIso ⟨by simp⟩
  refine ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance, A, 𝟙 A, f, hp, ?_⟩
  have h_eq : hp.lift (𝟙 A) f (by simp) = 𝟙 A := by simpa using hp.lift_fst (𝟙 A) f (by simp)
  rw [h_eq]; infer_instance

/-- In any regular category, every regular pushout square is a pushout square. -/
lemma isPushout [Regular C] (h : IsRegularPushout f₁ a b f₀) : IsPushout f₁ a b f₀ := by
  have := h.isRegularEpi_left; have := h.isRegularEpi_right; have := h.isRegularEpi_bot
  have := h.isRegularEpi_left.regularEpi.some.epi; have := h.isRegularEpi_right.regularEpi.some.epi
  have hp : IsPullback (pullback.fst f₀ b) (pullback.snd f₀ b) f₀ b := IsPullback.of_hasPullback _ _
  let r : A₁ ⟶ pullback f₀ b := hp.lift a f₁ h.w.symm
  have : IsRegularEpi r := h.isRegularEpi_lift hp
  have : IsRegularEpi (pullback.snd f₀ b) := inferInstance
  let hc : IsColimit (Cofork.ofπ b (pullback.condition (f := b) (g := b))) :=
    (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct b)).isColimitCoforkOfIsPullback
      (IsPullback.of_hasPullback b b)
  let u₁ := pullback.fst (pullback.fst b b) (pullback.snd f₀ b)
  let v₁ := pullback.snd (pullback.fst b b) (pullback.snd f₀ b)
  let v₂ := hp.lift (v₁ ≫ pullback.fst f₀ b) (u₁ ≫ pullback.snd b b) (by
    rw [assoc, hp.w, ← assoc, ← pullback.condition, assoc, pullback.condition (f := b), assoc])
  let w₁ := pullback.fst v₁ r; let w₂ := pullback.fst (w₁ ≫ v₂) r
  have : IsRegularEpi u₁ := inferInstance; have : IsRegularEpi w₁ := inferInstance
  have : IsRegularEpi w₂ := inferInstance
  have hcoeq (s : PushoutCocone f₁ a) : pullback.fst b b ≫ s.inl = pullback.snd b b ≫ s.inl := by
    rw [← cancel_epi u₁, ← cancel_epi w₁, ← cancel_epi w₂]
    have ht_a : (w₂ ≫ pullback.snd v₁ r) ≫ a = pullback.snd (w₁ ≫ v₂) r ≫ a := by
      calc (w₂ ≫ pullback.snd v₁ r) ≫ a
        _ = w₂ ≫ (pullback.snd v₁ r ≫ r) ≫ pullback.fst f₀ b := by simp [r]
        _ = (w₂ ≫ w₁ ≫ v₂) ≫ pullback.fst f₀ b := by
            simp [← pullback.condition (f := v₁) (g := r), v₂, w₁]
        _ = (pullback.snd (w₁ ≫ v₂) r ≫ r) ≫ pullback.fst f₀ b := by
            rw [pullback.condition (f := w₁ ≫ v₂) (g := r)]
        _ = pullback.snd (w₁ ≫ v₂) r ≫ a := by simp [r]
    calc w₂ ≫ w₁ ≫ u₁ ≫ pullback.fst b b ≫ s.inl
      _ = w₂ ≫ (w₁ ≫ v₁) ≫ pullback.snd f₀ b ≫ s.inl := by
          rw [← assoc u₁, pullback.condition (f := pullback.fst b b), assoc, assoc]
      _ = (w₂ ≫ pullback.snd v₁ r) ≫ a ≫ s.inr := by
          simp [w₁, pullback.condition (f := v₁) (g := r), r, s.condition]
      _ = pullback.snd (w₁ ≫ v₂) r ≫ f₁ ≫ s.inl := by rw [← assoc, ht_a, assoc, ← s.condition]
      _ = (pullback.snd (w₁ ≫ v₂) r ≫ r) ≫ pullback.snd f₀ b ≫ s.inl := by simp [r]
      _ = (w₂ ≫ w₁ ≫ v₂) ≫ pullback.snd f₀ b ≫ s.inl := by
          rw [← pullback.condition (f := w₁ ≫ v₂) (g := r)]
      _ = w₂ ≫ w₁ ≫ u₁ ≫ pullback.snd b b ≫ s.inl := by simp [v₂]
  refine ⟨⟨h.w⟩, ⟨PushoutCocone.IsColimit.mk h.w
    (fun s ↦ hc.desc (Cofork.ofπ s.inl (hcoeq s))) (fun s ↦ Cofork.IsColimit.π_desc hc)
    (fun s ↦ (cancel_epi a).mp
      (by rw [← assoc, ← h.w, assoc, (Cofork.IsColimit.π_desc hc : b ≫ _ = s.inl), s.condition]))
    (fun s m hm₁ _ ↦ (cancel_epi b).mp
      (hm₁.trans (Cofork.IsColimit.π_desc hc : b ≫ _ = s.inl).symm))⟩⟩
end IsRegularPushout

/-- Characterization of `IsRegularPushout` using the chosen pullback `pullback f₀ b`. -/
lemma isRegularPushout_iff_of_hasPullback {A₁ B₁ A₀ B₀ : C} (f₁ : A₁ ⟶ B₁) (a : A₁ ⟶ A₀)
    (b : B₁ ⟶ B₀) (f₀ : A₀ ⟶ B₀) [HasPullback f₀ b] :
    IsRegularPushout f₁ a b f₀ ↔ ∃ w : f₁ ≫ b = a ≫ f₀,
      IsRegularEpi f₁ ∧ IsRegularEpi a ∧ IsRegularEpi b ∧ IsRegularEpi f₀ ∧
        IsRegularEpi (pullback.lift a f₁ w.symm) := by
  have hp : IsPullback (pullback.fst f₀ b) (pullback.snd f₀ b) f₀ b := .of_hasPullback f₀ b
  have h_lift (w : a ≫ f₀ = f₁ ≫ b) : hp.lift a f₁ w = pullback.lift a f₁ w :=
    pullback.hom_ext (by simp) (by simp)
  refine ⟨fun h ↦ ⟨h.w, h.isRegularEpi_top, h.isRegularEpi_left, h.isRegularEpi_right,
    h.isRegularEpi_bot, by rw [← h_lift]; exact h.isRegularEpi_lift hp⟩,
    fun ⟨w, hf₁, ha, hb, hf₀, hr⟩ ↦ ⟨w, hf₁, ha, hb, hf₀, pullback f₀ b,
      pullback.fst f₀ b, pullback.snd f₀ b, hp, by rwa [h_lift]⟩⟩

/-- Kernel criterion for regular pushouts in a regular category with zero morphisms satisfying
`IsProtomodular C`: given short exact rows `h₁ : IsShortExact k₁ f₁` and `h₀ : IsShortExact k₀ f₀`
and regular epimorphisms `a` and `b`, `(f₁, a, b, f₀)` is a regular pushout if and only if the
induced morphism on kernels `k : K₁ ⟶ K₀` is a regular epimorphism. -/
theorem isRegularPushout_iff_isRegularEpi_kernel [HasZeroMorphisms C] [Regular C]
    (hC : IsProtomodular C) {K₁ A₁ B₁ K₀ A₀ B₀ : C}
    {k₁ : K₁ ⟶ A₁} {f₁ : A₁ ⟶ B₁} {k₀ : K₀ ⟶ A₀} {f₀ : A₀ ⟶ B₀}
    {k : K₁ ⟶ K₀} {a : A₁ ⟶ A₀} {b : B₁ ⟶ B₀} (h₁ : IsShortExact k₁ f₁) (h₀ : IsShortExact k₀ f₀)
    (comm_k : k ≫ k₀ = k₁ ≫ a) (comm_f : f₁ ≫ b = a ≫ f₀) [IsRegularEpi a] [IsRegularEpi b] :
    IsRegularPushout f₁ a b f₀ ↔ IsRegularEpi k := by
  have hp : IsPullback (pullback.fst f₀ b) (pullback.snd f₀ b) f₀ b := .of_hasPullback f₀ b
  have h_lift : hp.lift a f₁ comm_f.symm = pullback.lift a f₁ comm_f.symm :=
    pullback.hom_ext (by simp) (by simp)
  rw [isRegularPushout_iff_of_hasPullback]
  refine ⟨fun ⟨_, _, _, _, _, hr⟩ ↦ ?_,
    fun hk ↦ ⟨comm_f, h₁.isRegularEpi_f, inferInstance, inferInstance, h₀.isRegularEpi_f, ?_⟩⟩
  · have : IsRegularEpi (hp.lift a f₁ comm_f.symm) := by rwa [h_lift]
    exact isRegularEpi_kernel_of_isRegularEpi_lift
      h₁.isLimitKernelFork h₀.isLimitKernelFork comm_k comm_f.symm hp
  · rw [← h_lift]
    have hcomm_r : k ≫ hp.lift k₀ 0 (by simp [h₀.w]) = k₁ ≫ hp.lift a f₁ comm_f.symm :=
      hp.hom_ext (by simp [comm_k]) (by simp [h₁.w])
    exact h₁.isRegularEpi_mid_of_isProtomodular hC (h₀.of_isPullback hp) k
      (hp.lift a f₁ comm_f.symm) (𝟙 B₁) hcomm_r (by simp [hp.lift_snd])
section ThreeByThree
variable [HasZeroMorphisms C] [Regular C] {K₁ A₁ B₁ K₂ A₂ B₂ K₀ A₀ B₀ : C}
  {κ₁ : K₁ ⟶ A₁} {φ₁ : A₁ ⟶ B₁} {κ₂ : K₂ ⟶ A₂} {φ₂ : A₂ ⟶ B₂} {k₀ : K₀ ⟶ A₀} {f₀ : A₀ ⟶ B₀}
  {iK : K₁ ⟶ K₂} {pK : K₂ ⟶ K₀} {iA : A₁ ⟶ A₂} {pA : A₂ ⟶ A₀} {iB : B₁ ⟶ B₂} {pB : B₂ ⟶ B₀}

/-- Backward direction of the Bourn $3 \times 3$ Short Exact Lemma in a regular category with zero
morphisms satisfying `IsProtomodular C`: if the three columns, middle row, and bottom row are short
exact and `κ₁ ≫ φ₁ = 0`, then the top row `(κ₁, φ₁)` is short exact. -/
theorem IsShortExact.top_of_three_by_three_of_isProtomodular (hC : IsProtomodular C)
    (hColK : IsShortExact iK pK) (hColA : IsShortExact iA pA) (hColB : IsShortExact iB pB)
    (hRowMid : IsShortExact κ₂ φ₂) (comm_tl : κ₁ ≫ iA = iK ≫ κ₂) (comm_tr : φ₁ ≫ iB = iA ≫ φ₂)
    (comm_bl : pK ≫ k₀ = κ₂ ≫ pA) (comm_br : φ₂ ≫ pB = pA ≫ f₀)
    (w_top : κ₁ ≫ φ₁ = 0) (hBot : IsShortExact k₀ f₀) : IsShortExact κ₁ φ₁ := by
  have := hColA.isRegularEpi_f; have := hColB.isRegularEpi_f
  have := hRowMid.isRegularEpi_f; have := hBot.isRegularEpi_f
  have := hColK.mono_k; have := hColA.mono_k; have := hRowMid.mono_k; have := hBot.mono_k
  have hrp : IsRegularPushout φ₂ pA pB f₀ :=
    (isRegularPushout_iff_isRegularEpi_kernel hC hRowMid hBot comm_bl comm_br).2
      hColK.isRegularEpi_f
  have : IsRegularEpi φ₁ :=
    (isRegularPushout_iff_isRegularEpi_kernel hC hColA hColB comm_tr comm_br.symm).1 hrp.flip
  let u₂ {W : C} (x : W ⟶ A₁) (hx : x ≫ φ₁ = 0) :=
    KernelFork.IsLimit.lift' hRowMid.isLimitKernelFork (x ≫ iA)
      (by rw [assoc, ← comm_tr, ← assoc, hx, zero_comp])
  have hu₂ {W : C} (x : W ⟶ A₁) (hx : x ≫ φ₁ = 0) : (u₂ x hx).val ≫ κ₂ = x ≫ iA :=
      (u₂ x hx).property
  let u₁ {W : C} (x : W ⟶ A₁) (hx : x ≫ φ₁ = 0) :=
    KernelFork.IsLimit.lift' hColK.isLimitKernelFork (u₂ x hx).val
      (by rw [← cancel_mono k₀, assoc, comm_bl, ← assoc, hu₂ x hx, assoc, hColA.w, comp_zero,
            zero_comp])
  have hu₁ {W : C} (x : W ⟶ A₁) (hx : x ≫ φ₁ = 0) : (u₁ x hx).val ≫ iK = (u₂ x hx).val :=
      (u₁ x hx).property
  refine ⟨w_top, ⟨KernelFork.IsLimit.ofι _ _ (fun x hx ↦ (u₁ x hx).val)
    (fun x hx ↦ by rw [← cancel_mono iA, assoc, comm_tl, ← assoc, hu₁ x hx, hu₂ x hx])
    (fun x hx m hm ↦ by rw [← cancel_mono iK, ← cancel_mono κ₂, assoc, ← comm_tl, ← assoc, hm,
      hu₁ x hx, hu₂ x hx])⟩, inferInstance⟩

/-- Forward direction of the Bourn $3 \times 3$ Short Exact Lemma in a pointed regular category
satisfying `IsProtomodular C`: if the three columns, middle row, and top row are short exact and
`k₀ ≫ f₀ = 0`, then the bottom row `(k₀, f₀)` is short exact. -/
theorem IsShortExact.bot_of_three_by_three_of_isProtomodular [HasZeroObject C]
    (hC : IsProtomodular C) (hColK : IsShortExact iK pK) (hColA : IsShortExact iA pA)
    (hColB : IsShortExact iB pB) (hRowMid : IsShortExact κ₂ φ₂) (comm_tl : κ₁ ≫ iA = iK ≫ κ₂)
    (comm_tr : φ₁ ≫ iB = iA ≫ φ₂) (comm_bl : pK ≫ k₀ = κ₂ ≫ pA) (comm_br : φ₂ ≫ pB = pA ≫ f₀)
    (w_bot : k₀ ≫ f₀ = 0) (hTop : IsShortExact κ₁ φ₁) : IsShortExact k₀ f₀ := by
  have := hColK.isRegularEpi_f; have := hColA.isRegularEpi_f
  have := hColB.isRegularEpi_f; have := hRowMid.isRegularEpi_f
  have := hColB.mono_k; have := hRowMid.mono_k
  have : StrongEpi (pA ≫ f₀) := by rw [← comm_br]; exact strongEpi_comp φ₂ pB
  have := strongEpi_of_strongEpi pA f₀; have : IsRegularEpi f₀ := isRegularEpi_of_strongEpi f₀
  have hrp : IsRegularPushout pA φ₂ f₀ pB :=
    (isRegularPushout_iff_isRegularEpi_kernel hC hColA hColB comm_tr comm_br.symm).2
      hTop.isRegularEpi_f
  have : Mono k₀ := mono_of_zero_kernel_of_isProtomodular hC k₀ fun {W} u hu ↦ by
    have : Epi (pullback.snd pK u) := (IsRegularEpi.getStruct (pullback.snd pK u)).epi
    have hq_pA : (pullback.fst pK u ≫ κ₂) ≫ pA = 0 := by
      rw [assoc, ← comm_bl, ← assoc, pullback.condition, assoc, hu, comp_zero]
    obtain ⟨vA, hvA : vA ≫ iA = pullback.fst pK u ≫ κ₂⟩ :=
      KernelFork.IsLimit.lift' hColA.isLimitKernelFork _ hq_pA
    have hvA_φ₁ : vA ≫ φ₁ = 0 := by
      rw [← cancel_mono iB, assoc, comm_tr, ← assoc, hvA, assoc, hRowMid.w, comp_zero, zero_comp]
    obtain ⟨vK, hvK : vK ≫ κ₁ = vA⟩ := KernelFork.IsLimit.lift' hTop.isLimitKernelFork vA hvA_φ₁
    have hvK_iK : vK ≫ iK = pullback.fst pK u := by
      rw [← cancel_mono κ₂, assoc, ← comm_tl, ← assoc, hvK, hvA]
    rw [← cancel_epi (pullback.snd pK u), comp_zero, ← pullback.condition,
      ← hvK_iK, assoc, hColK.w, comp_zero]
  let m : K₀ ⟶ kernel f₀ := kernel.lift f₀ k₀ w_bot
  have hm : m ≫ kernel.ι f₀ = k₀ := kernel.lift_ι f₀ k₀ w_bot
  have : Mono (m ≫ kernel.ι f₀) := by rwa [hm]
  have : Mono m := mono_of_mono m (kernel.ι f₀)
  have : IsRegularEpi (pK ≫ m) :=
    (isRegularPushout_iff_isRegularEpi_kernel hC hRowMid
      ⟨kernel.condition f₀, ⟨kernelIsKernel f₀⟩, inferInstance⟩
      (by rw [assoc, hm, comm_bl]) comm_br).1 hrp.flip
  have := strongEpi_of_strongEpi pK m; have : IsIso m := isIso_of_mono_of_strongEpi m
  exact ⟨w_bot, ⟨KernelFork.IsLimit.ofι _ _ (fun {W} x hx ↦ kernel.lift f₀ x hx ≫ inv m)
    (fun {W} x hx ↦ by rw [assoc, ← hm, IsIso.inv_hom_id_assoc, kernel.lift_ι])
    (fun {W} x hx b hb ↦ by
      rw [← cancel_mono k₀, hb, assoc, ← hm, IsIso.inv_hom_id_assoc, kernel.lift_ι])⟩,
    inferInstance⟩

/-- The Bourn $3 \times 3$ Short Exact Lemma in a pointed regular category satisfying
`IsProtomodular C`. -/
theorem isShortExact_top_iff_isShortExact_bot_of_three_by_three [HasZeroObject C]
    (hC : IsProtomodular C) (hColK : IsShortExact iK pK) (hColA : IsShortExact iA pA)
    (hColB : IsShortExact iB pB) (hRowMid : IsShortExact κ₂ φ₂) (comm_tl : κ₁ ≫ iA = iK ≫ κ₂)
    (comm_tr : φ₁ ≫ iB = iA ≫ φ₂) (comm_bl : pK ≫ k₀ = κ₂ ≫ pA) (comm_br : φ₂ ≫ pB = pA ≫ f₀)
    (w_top : κ₁ ≫ φ₁ = 0) (w_bot : k₀ ≫ f₀ = 0) : IsShortExact κ₁ φ₁ ↔ IsShortExact k₀ f₀ :=
  ⟨IsShortExact.bot_of_three_by_three_of_isProtomodular hC hColK hColA hColB hRowMid
    comm_tl comm_tr comm_bl comm_br w_bot,
    IsShortExact.top_of_three_by_three_of_isProtomodular hC hColK hColA hColB hRowMid
    comm_tl comm_tr comm_bl comm_br w_top⟩

end ThreeByThree
end RegularPushoutsAndThreeByThree
end CategoryTheory
section GroupsAndModulesSemiAbelian
open Function
universe v u
namespace GrpCat
/-- Canonical morphism `ULift (Multiplicative ℤ) ⟶ G` representing an element `x : G`. -/
def elHom {G : GrpCat.{u}} (x : G) : of (ULift.{u} (Multiplicative ℤ)) ⟶ G :=
  ofHom ((zpowersHom G x).comp MulEquiv.ulift.toMonoidHom)

/-- Definitional unfolding of `GrpCat.elHom`. -/
lemma elHom_def {G : GrpCat.{u}} (x : G) :
    elHom x = ofHom ((zpowersHom G x).comp MulEquiv.ulift.toMonoidHom) := rfl

/-- Evaluating `GrpCat.elHom x` at the generator `1 : ℤ` yields `x`. -/
@[simp, grind =] lemma elHom_up_one {G : GrpCat.{u}} (x : G) :
    elHom x (ULift.up (Multiplicative.ofAdd (1 : ℤ))) = x := zpow_one x

/-- Composing `GrpCat.elHom x` with a morphism `f : G ⟶ H` gives `GrpCat.elHom (f x)`. -/
@[simp, reassoc, grind =]
lemma elHom_comp {G H : GrpCat.{u}} (x : G) (f : G ⟶ H) : elHom x ≫ f = elHom (f x) :=
  Hom.ext (MonoidHom.ext fun ⟨n⟩ ↦ map_zpow f.hom x (Multiplicative.toAdd n))

/-- Two group elements with equal `GrpCat.elHom` morphisms are equal. -/
lemma elHom_inj {G : GrpCat.{u}} {x y : G} (h : elHom x = elHom y) : x = y := by
  have h1 := ConcreteCategory.congr_hom h (ULift.up (Multiplicative.ofAdd (1 : ℤ)))
  rwa [elHom_up_one, elHom_up_one] at h1

/-- Binary coproducts in `GrpCat` are given by the free product of groups. -/
instance hasBinaryCoproducts : HasBinaryCoproducts GrpCat.{u} := by
  have : ∀ {X Y : GrpCat.{u}}, HasColimit (pair X Y) := fun {X Y} ↦
    ⟨⟨⟨BinaryCofan.mk (P := of (Monoid.Coprod X Y))
        (ofHom Monoid.Coprod.inl) (ofHom Monoid.Coprod.inr),
      BinaryCofan.IsColimit.mk _ (fun f g ↦ ofHom (Monoid.Coprod.lift f.hom g.hom))
        (fun f g ↦ Hom.ext (Monoid.Coprod.lift_comp_inl f.hom g.hom))
        (fun f g ↦ Hom.ext (Monoid.Coprod.lift_comp_inr f.hom g.hom))
        (fun f g m h₁ h₂ ↦ Hom.ext (Monoid.Coprod.hom_ext
          ((congr_arg Hom.hom h₁).trans (Monoid.Coprod.lift_comp_inl f.hom g.hom).symm)
          ((congr_arg Hom.hom h₂).trans (Monoid.Coprod.lift_comp_inr f.hom g.hom).symm)))⟩⟩⟩
  exact hasBinaryCoproducts_of_hasColimit_pair GrpCat.{u}

/-- Coequalizers in `GrpCat` exist via quotients modulo generated multiplicative congruences. -/
instance hasCoequalizers : HasCoequalizers GrpCat.{u} := by
  have : ∀ {X Y : GrpCat.{u}} {f g : X ⟶ Y}, HasColimit (parallelPair f g) := fun {X Y f g} ↦ by
    let c : Con Y := conGen fun y₁ y₂ ↦ ∃ x : X, f x = y₁ ∧ g x = y₂
    have hle (s : Cofork f g) : c ≤ Con.ker s.π.hom := Con.conGen_le.mpr fun _ _ ⟨x, hx₁, hx₂⟩ ↦ by
      rw [Con.ker_apply, ← hx₁, ← hx₂]; exact ConcreteCategory.congr_hom s.condition x
    exact ⟨⟨⟨Cofork.ofπ (P := of c.Quotient) (ofHom c.mk')
        (ConcreteCategory.hom_ext _ _ fun x ↦ (Con.eq c).mpr (ConGen.Rel.of _ _ ⟨x, rfl, rfl⟩)),
      Cofork.IsColimit.mk _ (fun s ↦ ofHom (c.lift s.π.hom (hle s)))
        (fun s ↦ Hom.ext (c.lift_comp_mk' (hle s)))
        (fun s m hm ↦ ConcreteCategory.hom_ext _ _ (Con.mk'_surjective.forall.mpr fun y ↦
          (ConcreteCategory.congr_hom hm y).trans (c.lift_mk' (hle s) y).symm))⟩⟩⟩
  exact hasCoequalizers_of_hasColimit_parallelPair GrpCat.{u}

/-- A morphism in `GrpCat` is a regular epimorphism if and only if it is surjective. -/
theorem isRegularEpi_iff_surjective {X Y : GrpCat.{u}} (f : X ⟶ Y) :
    IsRegularEpi f ↔ Surjective f := by
  refine ⟨fun h ↦ (epi_iff_surjective f).mp h.regularEpi.some.epi, fun hf ↦ ?_⟩
  have : Epi f := (epi_iff_surjective f).mpr hf
  let r₁ := pullback.fst f f; let r₂ := pullback.snd f f
  let u₁ := ULift.up (Multiplicative.ofAdd (1 : ℤ))
  have hrel {x₁ x₂ : X} (hx : f x₁ = f x₂) (s : Cofork r₁ r₂) : s.π x₁ = s.π x₂ := by
    have hcomm : elHom x₁ ≫ f = elHom x₂ ≫ f := by rw [elHom_comp, elHom_comp, hx]
    let z := pullback.lift (elHom x₁) (elHom x₂) hcomm u₁
    have hz₁ : r₁ z = x₁ := (ConcreteCategory.congr_hom
      (pullback.lift_fst (elHom x₁) (elHom x₂) hcomm) u₁).trans (elHom_up_one x₁)
    have hz₂ : r₂ z = x₂ := (ConcreteCategory.congr_hom
      (pullback.lift_snd (elHom x₁) (elHom x₂) hcomm) u₁).trans (elHom_up_one x₂)
    rw [← hz₁, ← hz₂]; exact ConcreteCategory.congr_hom s.condition z
  let hdesc (s : Cofork r₁ r₂) : Y ⟶ s.pt := ofHom
    { toFun y := s.π (Classical.choose (hf y))
      map_one' := (hrel ((Classical.choose_spec (hf 1)).trans (map_one f.hom).symm) s).trans
        (map_one s.π.hom)
      map_mul' y₁ y₂ := (hrel (by
        rw [Classical.choose_spec (hf (y₁ * y₂)), map_mul,
          Classical.choose_spec (hf y₁), Classical.choose_spec (hf y₂)]) s).trans
        (map_mul s.π.hom _ _) }
  have hfac (s : Cofork r₁ r₂) : f ≫ hdesc s = s.π :=
    ConcreteCategory.hom_ext _ _ fun x ↦ hrel (Classical.choose_spec (hf (f x))) s
  exact ⟨⟨{
    W := pullback f f, left := r₁, right := r₂, w := pullback.condition
    isColimit := Cofork.IsColimit.mk _ hdesc hfac
      (fun s m hm ↦ (cancel_epi f).mp (hm.trans (hfac s).symm)) }⟩⟩

/-- The category `GrpCat` of groups is a regular category. -/
instance regular : Regular GrpCat.{u} where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback {X Y Y' S f g f' g'} sq hg := by
        rw [MorphismProperty.regularEpi_iff, isRegularEpi_iff_surjective] at hg ⊢
        intro x; obtain ⟨y, hy⟩ := hg (f x)
        have hcomm : elHom y ≫ g = elHom x ≫ f := by rw [elHom_comp, elHom_comp, hy]
        refine ⟨sq.lift (elHom y) (elHom x) hcomm (ULift.up (Multiplicative.ofAdd (1 : ℤ))), ?_⟩
        exact (ConcreteCategory.congr_hom (sq.lift_snd (elHom y) (elHom x) hcomm)
          (ULift.up (Multiplicative.ofAdd (1 : ℤ)))).trans (elHom_up_one x) }

/-- Multiplicative congruence on `X` induced by an internal equivalence relation in `GrpCat`. -/
def internalEqRelCon {R X : GrpCat.{u}} {r₁ r₂ : R ⟶ X} (hr : IsInternalEqRel r₁ r₂) : Con X where
  r x₁ x₂ := ∃ z : R, r₁ z = x₁ ∧ r₂ z = x₂
  iseqv :=
    { refl x := let ⟨δ, hδ₁, hδ₂⟩ := hr.refl
        ⟨δ x, ConcreteCategory.congr_hom hδ₁ x, ConcreteCategory.congr_hom hδ₂ x⟩
      symm := fun ⟨z, hz₁, hz₂⟩ ↦ let ⟨σ, hσ₁, hσ₂⟩ := hr.symm
        ⟨σ z, (ConcreteCategory.congr_hom hσ₁ z).trans hz₂,
          (ConcreteCategory.congr_hom hσ₂ z).trans hz₁⟩
      trans := fun ⟨z, hz₁, hz₂⟩ ⟨w, hw₁, hw₂⟩ ↦ by
        obtain ⟨δ, hδ₁, hδ₂⟩ := hr.refl
        refine ⟨z * (δ (r₂ z))⁻¹ * w, ?_, ?_⟩
        · have hδr₁ : r₁ (δ (r₂ z)) = r₂ z := ConcreteCategory.congr_hom hδ₁ (r₂ z)
          rw [map_mul, map_mul, map_inv, hδr₁, hz₁, hz₂, hw₁, inv_mul_cancel_right]
        · have hδr₂ : r₂ (δ (r₂ z)) = r₂ z := ConcreteCategory.congr_hom hδ₂ (r₂ z)
          rw [map_mul, map_mul, map_inv, hδr₂, mul_inv_cancel, one_mul, hw₂] }
  mul' := fun ⟨z, hz₁, hz₂⟩ ⟨w, hw₁, hw₂⟩ ↦
    ⟨z * w, by rw [map_mul, hz₁, hw₁], by rw [map_mul, hz₂, hw₂]⟩

/-- Definitional unfolding of the underlying relation of `GrpCat.internalEqRelCon`. -/
lemma internalEqRelCon_def {R X : GrpCat.{u}} {r₁ r₂ : R ⟶ X} (hr : IsInternalEqRel r₁ r₂) :
    (internalEqRelCon hr).r = fun x₁ x₂ ↦ ∃ z : R, r₁ z = x₁ ∧ r₂ z = x₂ := rfl

/-- Two elements are related by `GrpCat.internalEqRelCon hr` iff a witness in `R` maps to them. -/
@[grind =]
lemma internalEqRelCon_iff {R X : GrpCat.{u}} {r₁ r₂ : R ⟶ X} (hr : IsInternalEqRel r₁ r₂)
    (x₁ x₂ : X) : internalEqRelCon hr x₁ x₂ ↔ ∃ z : R, r₁ z = x₁ ∧ r₂ z = x₂ := Iff.rfl

/-- The category `GrpCat` of (not necessarily abelian) groups is Barr-exact. -/
theorem isBarrExact : IsBarrExact GrpCat.{u} := by
  refine ⟨⟨inferInstance⟩, fun {R X} r₁ r₂ hr ↦ ?_⟩
  have hinj {z₁ z₂ : R} (h₁ : r₁ z₁ = r₁ z₂) (h₂ : r₂ z₁ = r₂ z₂) : z₁ = z₂ :=
    elHom_inj (hr.hom_ext (by rw [elHom_comp, elHom_comp, h₁]) (by rw [elHom_comp, elHom_comp, h₂]))
  let c := internalEqRelCon hr; let q : X ⟶ of c.Quotient := ofHom c.mk'
  have hw : r₁ ≫ q = r₂ ≫ q := ConcreteCategory.hom_ext _ _ fun z ↦
    (Con.eq c).mpr ((internalEqRelCon_iff hr _ _).mpr ⟨z, rfl, rfl⟩)
  have hex (s : PullbackCone q q) (w : s.pt) : ∃ z : R, r₁ z = s.fst w ∧ r₂ z = s.snd w :=
    (internalEqRelCon_iff hr _ _).mp ((Con.eq c).mp (ConcreteCategory.congr_hom s.condition w))
  let z (s : PullbackCone q q) (w : s.pt) : R := Classical.choose (hex s w)
  have hz₁ (s : PullbackCone q q) (w : s.pt) : r₁ (z s w) = s.fst w :=
    (Classical.choose_spec (hex s w)).1
  have hz₂ (s : PullbackCone q q) (w : s.pt) : r₂ (z s w) = s.snd w :=
    (Classical.choose_spec (hex s w)).2
  refine ⟨of c.Quotient, q, ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun s ↦ ofHom
      { toFun := z s
        map_one' := hinj ((hz₁ s 1).trans ((map_one s.fst.hom).trans (map_one r₁.hom).symm))
          ((hz₂ s 1).trans ((map_one s.snd.hom).trans (map_one r₂.hom).symm))
        map_mul' a b := hinj
          ((hz₁ s (a * b)).trans ((map_mul s.fst.hom a b).trans (by rw [map_mul, hz₁, hz₁])))
          ((hz₂ s (a * b)).trans ((map_mul s.snd.hom a b).trans (by rw [map_mul, hz₂, hz₂]))) })
    (fun s ↦ ConcreteCategory.hom_ext _ _ (hz₁ s))
    (fun s ↦ ConcreteCategory.hom_ext _ _ (hz₂ s))
    (fun s m hm₁ hm₂ ↦ ConcreteCategory.hom_ext _ _ fun w ↦ hinj
      ((ConcreteCategory.congr_hom hm₁ w).trans (hz₁ s w).symm)
      ((ConcreteCategory.congr_hom hm₂ w).trans (hz₂ s w).symm))⟩⟩⟩

/-- The category `GrpCat` of (not necessarily abelian) groups is semi-abelian. -/
theorem isSemiAbelian : IsSemiAbelian GrpCat.{u} :=
  ⟨⟨inferInstance⟩, isProtomodular, isBarrExact, inferInstance,
    hasCokernels_of_hasCoequalizers GrpCat.{u}⟩

/-- Non-diagonal kernel-pair witness for `MonoidHom.fst` on $S_3 \times S_3$ in `GrpCat.{0}`. -/
lemma exists_nontrivial_isKernelPair :
    ∃ (R X B₀ : GrpCat.{0}) (_ : Nontrivial R) (_ : Nontrivial X) (_ : Nontrivial B₀)
      (r₁ r₂ : R ⟶ X) (f₀ : X ⟶ B₀) (_ : r₁ ≠ r₂) (_ : IsRegularEpi f₀),
      IsKernelPair f₀ r₁ r₂ := by
  let G := Equiv.Perm (Fin 3)
  have hswap : (Equiv.swap (0 : Fin 3) 1 : G) ≠ 1 := by decide
  have : Nontrivial G := ⟨1, Equiv.swap 0 1, hswap.symm⟩
  let X : GrpCat.{0} := of (G × G); let B₀ : GrpCat.{0} := of G
  let f₀ : X ⟶ B₀ := ofHom (MonoidHom.fst G G)
  have hf₀ : IsRegularEpi f₀ := (isRegularEpi_iff_surjective f₀).mpr fun g ↦ ⟨(g, 1), rfl⟩
  let inrG : of G ⟶ X := ofHom (MonoidHom.inr G G)
  have hw : inrG ≫ f₀ = (0 : of G ⟶ X) ≫ f₀ := rfl
  let u : of G ⟶ pullback f₀ f₀ := pullback.lift inrG 0 hw
  have hu₁ : u ≫ pullback.fst f₀ f₀ = inrG := pullback.lift_fst inrG 0 hw
  have hu₂ : u ≫ pullback.snd f₀ f₀ = 0 := pullback.lift_snd inrG 0 hw
  have hne : pullback.fst f₀ f₀ ≠ pullback.snd f₀ f₀ := fun h ↦ by
    have hinr : inrG = 0 := hu₁.symm.trans ((u ≫= h).trans hu₂)
    exact hswap (congr_arg Prod.snd
      (DFunLike.congr_fun (congr_arg Hom.hom hinr) (Equiv.swap (0 : Fin 3) 1)))
  have hntR : Nontrivial (pullback f₀ f₀ : GrpCat.{0}) :=
    ⟨u (1 : G), u (Equiv.swap (0 : Fin 3) 1), fun h ↦ hswap (by
      have h1 := congr_arg (pullback.fst f₀ f₀) h.symm
      have h2 : inrG (Equiv.swap (0 : Fin 3) 1) = inrG (1 : G) :=
        (ConcreteCategory.congr_hom hu₁ (Equiv.swap (0 : Fin 3) 1)).symm.trans
          (h1.trans (ConcreteCategory.congr_hom hu₁ (1 : G)))
      exact congr_arg Prod.snd h2)⟩
  exact ⟨pullback f₀ f₀, X, B₀, hntR, inferInstance, inferInstance,
    pullback.fst f₀ f₀, pullback.snd f₀ f₀, f₀, hne, hf₀, IsKernelPair.of_hasPullback f₀⟩
end GrpCat
namespace ModuleCat
variable (R : Type u) [Ring R]

/-- For every ring `R`, `ModuleCat R` is pointed-protomodular. -/
theorem isProtomodular : IsProtomodular (ModuleCat.{v} R) := isProtomodular_of_abelian _

/-- For every ring `R`, `ModuleCat R` is Bourn-protomodular. -/
theorem isBournProtomodular : IsBournProtomodular (ModuleCat.{v} R) :=
  isBournProtomodular_iff_isProtomodular.mpr (isProtomodular R)

/-- For every ring `R`, `ModuleCat R` is semi-abelian. -/
theorem isSemiAbelian : IsSemiAbelian (ModuleCat.{v} R) := isSemiAbelian_of_abelian _

variable {R} {M₁ M₂ M₃ : Type v}
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- Two `R`-linear maps `k` and `f` form a regular short exact sequence in `ModuleCat R` if and only
if `k` is injective, `f` is surjective, and `Function.Exact k f`. -/
theorem isShortExact_ofHom_iff_exact (k : M₁ →ₗ[R] M₂) (f : M₂ →ₗ[R] M₃) :
    IsShortExact (ModuleCat.ofHom k) (ModuleCat.ofHom f) ↔
      Injective k ∧ Surjective f ∧ Exact k f := by
  refine ⟨fun h ↦ ?_, fun ⟨hinj, hsurj, hex⟩ ↦ ?_⟩
  · have hse := (ShortComplex.isShortExact_iff_shortExact (ShortComplex.mk _ _ h.w)).mp h
    exact ⟨hse.moduleCat_injective_f, hse.moduleCat_surjective_g,
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hse.exact⟩
  · have w : ModuleCat.ofHom k ≫ ModuleCat.ofHom f = 0 :=
      ModuleCat.hom_ext hex.linearMap_comp_eq_zero
    exact (ShortComplex.isShortExact_iff_shortExact (ShortComplex.mk _ _ w)).mpr
      (shortComplex_shortExact _ hex hinj hsurj)

/-- Two `R`-linear maps `k` and `f` form a regular short exact sequence in `ModuleCat R` if and only
if `k` is injective, `f` is surjective, and `LinearMap.range k = LinearMap.ker f`. -/
theorem isShortExact_ofHom_iff_range_eq_ker (k : M₁ →ₗ[R] M₂) (f : M₂ →ₗ[R] M₃) :
    IsShortExact (ModuleCat.ofHom k) (ModuleCat.ofHom f) ↔
      Injective k ∧ Surjective f ∧ LinearMap.range k = LinearMap.ker f := by
  rw [isShortExact_ofHom_iff_exact, LinearMap.exact_iff, eq_comm]
end ModuleCat
end GroupsAndModulesSemiAbelian
namespace CategoryTheory
section SemiAbelianWitnesses
attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

/-- Positive non-vacuity witness: $S_3 \rtimes S_3$ gives a nontrivial short exact sequence. -/
lemma exists_nontrivial_isShortExact :
    ∃ (K A B : GrpCat.{0}) (_ : Nontrivial K) (_ : Nontrivial B) (k : K ⟶ A) (f : A ⟶ B),
      IsShortExact k f := by
  have hswap : (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) ≠ 1 := by decide
  have hnt : Nontrivial (GrpCat.of (Equiv.Perm (Fin 3))) := ⟨1, Equiv.swap 0 1, hswap.symm⟩
  let S := GrpCat.semidirectSplitShortExact (MulAut.conj : Equiv.Perm (Fin 3) →* _)
  exact ⟨_, _, _, hnt, hnt, S.k, S.f, S.isSplitShortExact.isShortExact⟩

/-- Positive non-vacuity witness: non-diagonal internal equivalence relation on $S_3 \times S_3$. -/
lemma exists_nontrivial_isInternalEqRel :
    ∃ (R X : GrpCat.{0}) (_ : Nontrivial R) (_ : Nontrivial X) (r₁ r₂ : R ⟶ X) (_ : r₁ ≠ r₂),
      IsInternalEqRel r₁ r₂ := by
  obtain ⟨R, X, _, hR, hX, _, r₁, r₂, _, hne, _, hkp⟩ := GrpCat.exists_nontrivial_isKernelPair
  exact ⟨R, X, hR, hX, r₁, r₂, hne, hkp.isInternalEqRel⟩

/-- Positive non-vacuity witness: non-identity regular pushout of nontrivial non-abelian groups. -/
lemma exists_nontrivial_isRegularPushout :
    ∃ (A₁ X B₀ : GrpCat.{0}) (_ : Nontrivial A₁) (_ : Nontrivial X) (_ : Nontrivial B₀)
      (r₁ r₂ : A₁ ⟶ X) (f₀ : X ⟶ B₀) (_ : r₁ ≠ r₂), IsRegularPushout r₂ r₁ f₀ f₀ := by
  obtain ⟨A₁, X, B₀, hR, hX, hB, r₁, r₂, f₀, hne, hf₀, hkp⟩ := GrpCat.exists_nontrivial_isKernelPair
  have hr₁ := Regular.regularEpiIsStableUnderBaseChange.of_isPullback hkp.flip hf₀
  have hr₂ := Regular.regularEpiIsStableUnderBaseChange.of_isPullback hkp hf₀
  have hp : IsPullback r₁ r₂ f₀ f₀ := hkp
  refine ⟨A₁, X, B₀, hR, hX, hB, r₁, r₂, f₀, hne, hp.w.symm, hr₂, hr₁, hf₀, hf₀, A₁, r₁, r₂, hp, ?_⟩
  have hl : hp.lift r₁ r₂ hp.w.symm.symm = 𝟙 A₁ := hp.hom_ext (by simp) (by simp)
  rw [hl]; infer_instance

/-- Positive non-vacuity witness: `GrpCat.{0}` is a nontrivial Barr-exact category. -/
lemma exists_nontrivial_isBarrExact :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Nontrivial C), IsBarrExact C :=
  ⟨GrpCat.{0}, inferInstance, inferInstance, GrpCat.isBarrExact⟩

/-- Positive non-vacuity witness: `GrpCat.{0}` is a nontrivial semi-abelian category. -/
lemma exists_nontrivial_isSemiAbelian :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroMorphisms C) (_ : Nontrivial C),
      IsSemiAbelian C :=
  ⟨GrpCat.{0}, inferInstance, inferInstance, inferInstance, GrpCat.isSemiAbelian⟩

/-- The identity morphism on `ModuleCat.of ℤ ℤ` is nonzero. -/
lemma not_id_eq_zero_int : (𝟙 (ModuleCat.of ℤ ℤ)) ≠ 0 := fun h ↦
  one_ne_zero (DFunLike.congr_fun (congr_arg ModuleCat.Hom.hom h) (1 : ℤ))

/-- Negative non-tautology witness: identity morphisms on `ℤ` are not regular short exact. -/
lemma not_isShortExact_id_int :
    ¬ IsShortExact (𝟙 (ModuleCat.of ℤ ℤ)) (𝟙 (ModuleCat.of ℤ ℤ)) := fun h ↦
  not_id_eq_zero_int (by simpa using h.w)

/-- Negative non-tautology witness: zero morphisms on `ℤ` are not an internal equivalence. -/
lemma not_isInternalEqRel_zero_int :
    ¬ IsInternalEqRel (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) 0 :=
  fun ⟨_, ⟨_, hδ, _⟩, _⟩ ↦ not_id_eq_zero_int (by simpa using hδ.symm)

/-- Negative non-tautology witness: the zero square on `ℤ` is not a regular pushout. -/
lemma not_isRegularPushout_zero_int :
    ¬ IsRegularPushout (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)
      (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) 0 (0 : _ ⟶ ModuleCat.of ℤ ℤ) := fun h ↦ by
  have := h.isRegularEpi_top.regularEpi.some.epi
  exact not_id_eq_zero_int ((cancel_epi (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)).mp (by simp))

/-- Negative non-tautology witness: `Discrete Bool` is not Barr-exact. -/
lemma not_isBarrExact_discrete_bool : ¬ IsBarrExact (Discrete Bool) := fun h ↦ by
  have := h.regular.toHasFiniteLimits
  exact Bool.noConfusion ((Discrete.eq_of_hom (terminal.from (Discrete.mk true))).trans
    (Discrete.eq_of_hom (terminal.from (Discrete.mk false))).symm)

attribute [local instance] pointedHasZeroMorphisms in
/-- Negative non-tautology witness: `Pointed` is not semi-abelian. -/
lemma not_isSemiAbelian_pointed : ¬ IsSemiAbelian Pointed.{0} :=
  fun h ↦ not_isProtomodular_pointed h.isProtomodular
end SemiAbelianWitnesses
end CategoryTheory
