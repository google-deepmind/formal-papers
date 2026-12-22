module

public import PaperLib.CategoryTheory.RegularCategory.SemiAbelian

/-!
# Posets of Regular Quotients and Effective Equivalence Relations

This module develops the Borceux--Bourn posets of regular quotients `RegQuot A` (ordered by coslice
refinement `[q₁] ≤ [q₂] ↔ ∃ h, q₁ ≫ h = q₂`) and effective equivalence relations `EffEqRel A`
(ordered by relation inclusion), their canonical order isomorphism `RegQuot A ≃o EffEqRel A` in
regular categories, functorial transport of effective equivalence relations along right adjoints and
categorical equivalences, the Borceux--Bourn theorem that Bourn-protomodular Barr-exact categories
admit pushouts of regular epimorphisms along regular epimorphisms (proved via internal Mal'tsev
symmetry and transitivity of reflexive relations), and the join-semilattice structure on
`RegQuot X`.

## Main declarations
- `CategoryTheory.RegQuot`, `CategoryTheory.RegQuot.mk`, `CategoryTheory.RegQuot.instPartialOrder`,
  `CategoryTheory.RegQuot.instOrderBot`: poset of regular quotients of `A` with bottom `[𝟙 A]`.
- `CategoryTheory.IsEffectiveEqRel`, `CategoryTheory.EffEqRel`, `CategoryTheory.EffEqRel.mk`,
  `CategoryTheory.EffEqRel.ofKernelPair`: effective equivalence relations and their poset.
- `CategoryTheory.regQuotOrderIsoEffEqRel`: canonical order isomorphism `RegQuot A ≃o EffEqRel A`.
- `CategoryTheory.IsEffectiveEqRel.map_of_rightAdjoint`,
  `CategoryTheory.IsEffectiveEqRel.forget_hom`,
  `CategoryTheory.IsEffectiveEqRel.map_of_isEquivalence`,
  `CategoryTheory.IsEffectiveEqRel.of_iso_target`, `CategoryTheory.effEqRelOrderIsoOfEquivalence`:
  transport of effective equivalence relations along right adjoints and equivalences.
- `CategoryTheory.HasPushoutsOfRegularEpis`,
  `CategoryTheory.IsBarrExact.hasPushoutsOfRegularEpis_of_isBournProtomodular`,
  `CategoryTheory.RegQuot.semilatticeSup`: Borceux--Bourn pushouts and join-semilattice structure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CategoryTheory

section RegularQuotientPoset
universe v u
variable {C : Type u} [Category.{v} C]

/-- Subtype of regular epimorphisms in `Under A`, preordered by coslice refinement. -/
abbrev RegEpiRep (A : C) : Type (max u v) := { d : Under A // IsRegularEpi d.hom }

namespace RegEpiRep

/-- Preorder on regular epimorphisms out of `A` given by coslice factorization. -/
instance instPreorder (A : C) : Preorder (RegEpiRep A) where
  le x y := ∃ h : x.val.right ⟶ y.val.right, x.val.hom ≫ h = y.val.hom
  le_refl x := ⟨𝟙 x.val.right, comp_id _⟩
  le_trans _ _ _ := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₁ ≫ h₂, by rw [← assoc, hh₁, hh₂]⟩

end RegEpiRep

/-- The poset `RegQuot A` of regular quotients of `A : C`, defined as the antisymmetrization of
regular epimorphisms `q : A ⟶ Q` ordered by coslice refinement (`q₁ ≤ q₂ ↔ ∃ h, q₁ ≫ h = q₂`). -/
def RegQuot (A : C) : Type (max u v) := Antisymmetrization (RegEpiRep A) (· ≤ ·)

/-- Definitional unfolding of `CategoryTheory.RegQuot`. -/
lemma regQuot_def (A : C) : RegQuot A = Antisymmetrization (RegEpiRep A) (· ≤ ·) := rfl

namespace RegQuot

/-- Partial order on `RegQuot A` ordered by coslice factorization. -/
instance instPartialOrder (A : C) : PartialOrder (RegQuot A) :=
  inferInstanceAs (PartialOrder (Antisymmetrization (RegEpiRep A) (· ≤ ·)))

/-- Equivalence class in `RegQuot A` of a regular epimorphism `q : A ⟶ Q`. -/
def mk {A Q : C} (q : A ⟶ Q) [hq : IsRegularEpi q] : RegQuot A :=
  toAntisymmetrization (· ≤ ·) ⟨{ left := ⟨⟨⟩⟩, right := Q, hom := q }, hq⟩

/-- Definitional unfolding of `CategoryTheory.RegQuot.mk`. -/
lemma mk_def {A Q : C} (q : A ⟶ Q) [hq : IsRegularEpi q] :
    mk q = toAntisymmetrization (· ≤ ·) ⟨{ left := ⟨⟨⟩⟩, right := Q, hom := q }, hq⟩ := rfl

/-- Induction principle for predicates on `RegQuot A`. -/
@[elab_as_elim]
lemma ind {A : C} {motive : RegQuot A → Prop}
    (h : ∀ ⦃Q : C⦄ (q : A ⟶ Q) [IsRegularEpi q], motive (mk q)) (x : RegQuot A) : motive x :=
  Quotient.ind (fun r ↦
    have hr : @mk C _ A r.val.right r.val.hom r.property = toAntisymmetrization (· ≤ ·) r :=
      Quotient.sound ⟨⟨𝟙 r.val.right, comp_id _⟩, ⟨𝟙 r.val.right, comp_id _⟩⟩
    Eq.mp (congrArg motive hr) (@h r.val.right r.val.hom r.property)) x

/-- Binary induction principle for predicates on `RegQuot A`. -/
@[elab_as_elim]
lemma ind₂ {A : C} {motive : RegQuot A → RegQuot A → Prop}
    (h : ∀ ⦃Q₁ Q₂ : C⦄ (q₁ : A ⟶ Q₁) (q₂ : A ⟶ Q₂) [IsRegularEpi q₁] [IsRegularEpi q₂],
      motive (mk q₁) (mk q₂)) (x y : RegQuot A) : motive x y :=
  ind (fun _ q₁ _ ↦ ind (fun _ q₂ _ ↦ h q₁ q₂) y) x

/-- Ternary induction principle for predicates on `RegQuot A`. -/
@[elab_as_elim]
lemma ind₃ {A : C} {motive : RegQuot A → RegQuot A → RegQuot A → Prop}
    (h : ∀ ⦃Q₁ Q₂ Q₃ : C⦄ (q₁ : A ⟶ Q₁) (q₂ : A ⟶ Q₂) (q₃ : A ⟶ Q₃)
      [IsRegularEpi q₁] [IsRegularEpi q₂] [IsRegularEpi q₃], motive (mk q₁) (mk q₂) (mk q₃))
    (x y z : RegQuot A) : motive x y z :=
  ind₂ (fun _ _ q₁ q₂ _ _ ↦ ind (fun _ q₃ _ ↦ h q₁ q₂ q₃) z) x y

/-- Two regular quotients `[q₁]` and `[q₂]` of `A` satisfy `[q₁] ≤ [q₂]` if and only if there exists
a morphism `h : Q₁ ⟶ Q₂` such that `q₁ ≫ h = q₂`. -/
@[simp, grind =]
lemma mk_le_mk_iff {A Q₁ Q₂ : C} (q₁ : A ⟶ Q₁) (q₂ : A ⟶ Q₂) [IsRegularEpi q₁] [IsRegularEpi q₂] :
    mk q₁ ≤ mk q₂ ↔ ∃ h : Q₁ ⟶ Q₂, q₁ ≫ h = q₂ := Iff.rfl

/-- Two regular epimorphisms `q₁ : A ⟶ Q₁` and `q₂ : A ⟶ Q₂` define equal elements of `RegQuot A`
if and only if there exists an isomorphism `e : Q₁ ≅ Q₂` such that `q₁ ≫ e.hom = q₂`. -/
@[simp, grind =]
lemma mk_eq_mk_iff {A Q₁ Q₂ : C} (q₁ : A ⟶ Q₁) (q₂ : A ⟶ Q₂) [IsRegularEpi q₁] [IsRegularEpi q₂] :
    mk q₁ = mk q₂ ↔ ∃ e : Q₁ ≅ Q₂, q₁ ≫ e.hom = q₂ := by
  rw [le_antisymm_iff, mk_le_mk_iff, mk_le_mk_iff]
  refine ⟨fun ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ ?_,
    fun ⟨e, he⟩ ↦ ⟨⟨e.hom, he⟩, ⟨e.inv, by rw [← he, assoc, e.hom_inv_id, comp_id]⟩⟩⟩
  have : Epi q₁ := ‹IsRegularEpi q₁›.regularEpi.some.epi
  have : Epi q₂ := ‹IsRegularEpi q₂›.regularEpi.some.epi
  exact ⟨⟨h₁, h₂, (cancel_epi q₁).mp (by rw [← assoc, hh₁, hh₂, comp_id]),
    (cancel_epi q₂).mp (by rw [← assoc, hh₂, hh₁, comp_id])⟩, hh₁⟩

/-- The identity morphism `𝟙 A` represents the bottom element of `RegQuot A`. -/
instance instOrderBot (A : C) : OrderBot (RegQuot A) where
  bot := mk (𝟙 A)
  bot_le x := ind (fun _ q _ ↦ (mk_le_mk_iff (𝟙 A) q).mpr ⟨q, id_comp q⟩) x

/-- The least element `⊥` of `RegQuot A` is the equivalence class of `𝟙 A`. -/
@[simp]
lemma bot_eq_mk_id (A : C) : (⊥ : RegQuot A) = mk (𝟙 A) := rfl

end RegQuot
end RegularQuotientPoset
section EffectiveEqRelPoset
universe v u
variable {C : Type u} [Category.{v} C]

/-- A parallel pair `r₀, r₁ : R ⟶ A` in `C` is an effective equivalence relation on `A` if it is
the kernel pair of some morphism out of `A`. -/
def IsEffectiveEqRel {R A : C} (r₀ r₁ : R ⟶ A) : Prop := ∃ (Y : C) (f : A ⟶ Y), IsKernelPair f r₀ r₁

/-- Definitional characterization of `CategoryTheory.IsEffectiveEqRel`. -/
@[grind =]
lemma isEffectiveEqRel_iff {R A : C} (r₀ r₁ : R ⟶ A) :
    IsEffectiveEqRel r₀ r₁ ↔ ∃ (Y : C) (f : A ⟶ Y), IsKernelPair f r₀ r₁ := Iff.rfl

/-- Every effective equivalence relation on `A` is an internal equivalence relation on `A`. -/
lemma IsEffectiveEqRel.isInternalEqRel {R A : C} {r₀ r₁ : R ⟶ A} (h : IsEffectiveEqRel r₀ r₁) :
    IsInternalEqRel r₀ r₁ :=
  let ⟨_, _, hkp⟩ := h; hkp.isInternalEqRel

/-- Any effective equivalence relation `(r₀, r₁)` is jointly monomorphic. -/
lemma IsEffectiveEqRel.hom_ext {R A W : C} {r₀ r₁ : R ⟶ A} (h : IsEffectiveEqRel r₀ r₁)
    {u v : W ⟶ R} (h₀ : u ≫ r₀ = v ≫ r₀) (h₁ : u ≫ r₁ = v ≫ r₁) : u = v :=
  h.isInternalEqRel.hom_ext h₀ h₁

/-- Subtype of effective equivalence relations on `A : C`, represented as binary fans over `(A, A)`
whose projections form an effective equivalence relation, preordered by relation inclusion. -/
abbrev EffEqRelRep (A : C) : Type (max u v) := { d : BinaryFan A A // IsEffectiveEqRel d.fst d.snd }

namespace EffEqRelRep

/-- Preorder on effective equivalence relations on `A` given by relation inclusion. -/
instance instPreorder (A : C) : Preorder (EffEqRelRep A) where
  le x y := ∃ u : x.val.pt ⟶ y.val.pt, u ≫ y.val.fst = x.val.fst ∧ u ≫ y.val.snd = x.val.snd
  le_refl x := ⟨𝟙 x.val.pt, id_comp _, id_comp _⟩
  le_trans _ _ _ := fun ⟨u₁, h₁₀, h₁₁⟩ ⟨u₂, h₂₀, h₂₁⟩ ↦
    ⟨u₁ ≫ u₂, by rw [assoc, h₂₀, h₁₀], by rw [assoc, h₂₁, h₁₁]⟩

end EffEqRelRep

/-- The poset `EffEqRel A` of effective equivalence relations on `A : C`, ordered by relation
inclusion (`(R₁, r₁₀, r₁₁) ≤ (R₂, r₂₀, r₂₁) ↔ ∃ u : R₁ ⟶ R₂, u ≫ r₂₀ = r₁₀ ∧ u ≫ r₂₁ = r₁₁`). -/
def EffEqRel (A : C) : Type (max u v) := Antisymmetrization (EffEqRelRep A) (· ≤ ·)

/-- Definitional unfolding of `CategoryTheory.EffEqRel`. -/
lemma effEqRel_def (A : C) : EffEqRel A = Antisymmetrization (EffEqRelRep A) (· ≤ ·) := rfl

namespace EffEqRel

/-- Partial order on `EffEqRel A` ordered by relation factorization. -/
instance instPartialOrder (A : C) : PartialOrder (EffEqRel A) :=
  inferInstanceAs (PartialOrder (Antisymmetrization (EffEqRelRep A) (· ≤ ·)))

/-- Naturality witness for the cone projections of a parallel pair `r₀, r₁ : R ⟶ A` over the
discrete walking pair. -/
lemma mk_naturality {R A : C} (r₀ r₁ : R ⟶ A) :
    ∀ ⦃X Y : Discrete WalkingPair⦄ (f : X ⟶ Y),
      ((Functor.const (Discrete WalkingPair)).obj R).map f ≫
          @WalkingPair.casesOn
            (fun i ↦ ((Functor.const (Discrete WalkingPair)).obj R).obj ⟨i⟩ ⟶ (pair A A).obj ⟨i⟩)
            Y.as r₀ r₁ =
        @WalkingPair.casesOn
          (fun i ↦ ((Functor.const (Discrete WalkingPair)).obj R).obj ⟨i⟩ ⟶ (pair A A).obj ⟨i⟩)
          X.as r₀ r₁ ≫ (pair A A).map f := by
  rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩
  cases i <;> simp

/-- Equivalence class in `EffEqRel A` of an effective equivalence relation `r₀, r₁ : R ⟶ A`. -/
def mk {R A : C} (r₀ r₁ : R ⟶ A) (hr : IsEffectiveEqRel r₀ r₁) : EffEqRel A :=
  toAntisymmetrization (· ≤ ·)
    ⟨{ pt := R
       π := { app := fun j ↦ @WalkingPair.casesOn
                (fun i ↦ ((Functor.const (Discrete WalkingPair)).obj R).obj ⟨i⟩ ⟶
                  (pair A A).obj ⟨i⟩) j.as r₀ r₁
              naturality := mk_naturality r₀ r₁ } }, hr⟩

/-- Definitional unfolding of `CategoryTheory.EffEqRel.mk`. -/
lemma mk_def {R A : C} (r₀ r₁ : R ⟶ A) (hr : IsEffectiveEqRel r₀ r₁) :
    mk r₀ r₁ hr = toAntisymmetrization (· ≤ ·)
      ⟨{ pt := R
         π := { app := fun j ↦ @WalkingPair.casesOn
                  (fun i ↦ ((Functor.const (Discrete WalkingPair)).obj R).obj ⟨i⟩ ⟶
                    (pair A A).obj ⟨i⟩) j.as r₀ r₁
                naturality := mk_naturality r₀ r₁ } }, hr⟩ := rfl

/-- Induction principle for predicates on `EffEqRel A`. -/
@[elab_as_elim]
lemma ind {A : C} {motive : EffEqRel A → Prop}
    (h : ∀ ⦃R : C⦄ (r₀ r₁ : R ⟶ A) (hr : IsEffectiveEqRel r₀ r₁), motive (mk r₀ r₁ hr))
    (x : EffEqRel A) : motive x :=
  Quotient.ind (fun r ↦
    have hr : mk r.val.fst r.val.snd r.property = toAntisymmetrization (· ≤ ·) r :=
      Quotient.sound ⟨⟨𝟙 r.val.pt, id_comp _, id_comp _⟩, ⟨𝟙 r.val.pt, id_comp _, id_comp _⟩⟩
    Eq.mp (congrArg motive hr) (h r.val.fst r.val.snd r.property)) x

/-- Two effective equivalence relations `[r₁₀, r₁₁]` and `[r₂₀, r₂₁]` on `A` satisfy
`[r₁₀, r₁₁] ≤ [r₂₀, r₂₁]` iff some `u : R₁ ⟶ R₂` commutes with both projections to `A`. -/
@[simp, grind =]
lemma mk_le_mk_iff {R₁ R₂ A : C} {r₁₀ r₁₁ : R₁ ⟶ A} (hr₁ : IsEffectiveEqRel r₁₀ r₁₁)
    {r₂₀ r₂₁ : R₂ ⟶ A} (hr₂ : IsEffectiveEqRel r₂₀ r₂₁) :
    mk r₁₀ r₁₁ hr₁ ≤ mk r₂₀ r₂₁ hr₂ ↔ ∃ u : R₁ ⟶ R₂, u ≫ r₂₀ = r₁₀ ∧ u ≫ r₂₁ = r₁₁ := Iff.rfl

/-- Two effective equivalence relations `(r₁₀, r₁₁)` and `(r₂₀, r₂₁)` on `A` define equal elements
of `EffEqRel A` iff some isomorphism `e : R₁ ≅ R₂` commutes with both projections to `A`. -/
@[simp, grind =]
lemma mk_eq_mk_iff {R₁ R₂ A : C} {r₁₀ r₁₁ : R₁ ⟶ A} (hr₁ : IsEffectiveEqRel r₁₀ r₁₁)
    {r₂₀ r₂₁ : R₂ ⟶ A} (hr₂ : IsEffectiveEqRel r₂₀ r₂₁) :
    mk r₁₀ r₁₁ hr₁ = mk r₂₀ r₂₁ hr₂ ↔ ∃ e : R₁ ≅ R₂, e.hom ≫ r₂₀ = r₁₀ ∧ e.hom ≫ r₂₁ = r₁₁ := by
  rw [le_antisymm_iff, mk_le_mk_iff, mk_le_mk_iff]
  refine ⟨fun ⟨⟨u, hu₀, hu₁⟩, ⟨v, hv₀, hv₁⟩⟩ ↦ ?_,
    fun ⟨e, he₀, he₁⟩ ↦ ⟨⟨e.hom, he₀, he₁⟩,
      ⟨e.inv, by rw [← he₀, e.inv_hom_id_assoc], by rw [← he₁, e.inv_hom_id_assoc]⟩⟩⟩
  exact ⟨⟨u, v, hr₁.hom_ext (by rw [assoc, hv₀, hu₀, id_comp]) (by rw [assoc, hv₁, hu₁, id_comp]),
    hr₂.hom_ext (by rw [assoc, hu₀, hv₀, id_comp]) (by rw [assoc, hu₁, hv₁, id_comp])⟩, hu₀, hu₁⟩

/-- The kernel pair `(pullback.fst f f, pullback.snd f f)` of `f : A ⟶ Y` in `EffEqRel A`. -/
noncomputable def ofKernelPair {A Y : C} (f : A ⟶ Y) [HasPullback f f] : EffEqRel A :=
  mk (pullback.fst f f) (pullback.snd f f)
    ((isEffectiveEqRel_iff _ _).mpr ⟨Y, f, IsKernelPair.of_hasPullback f⟩)

/-- Definitional unfolding of `CategoryTheory.EffEqRel.ofKernelPair`. -/
lemma ofKernelPair_def {A Y : C} (f : A ⟶ Y) [HasPullback f f] :
    ofKernelPair f = mk (pullback.fst f f) (pullback.snd f f)
      ((isEffectiveEqRel_iff _ _).mpr ⟨Y, f, IsKernelPair.of_hasPullback f⟩) := rfl

end EffEqRel
end EffectiveEqRelPoset
section RegularQuotientOrderIsoEffEqRel
universe v u
variable {C : Type u} [Category.{v} C] [Regular C]

/-- In a regular category `C`, every effective equivalence relation `(r₀, r₁)` has a coequalizer
whose kernel pair is `(r₀, r₁)`. -/
lemma IsEffectiveEqRel.hasCoequalizer_and_isKernelPair {R A : C} {r₀ r₁ : R ⟶ A}
    (hr : IsEffectiveEqRel r₀ r₁) :
    ∃ hcoeq : HasCoequalizer r₀ r₁, IsKernelPair (@coequalizer.π _ _ _ _ r₀ r₁ hcoeq) r₀ r₁ := by
  obtain ⟨Y, f, hkp⟩ := hr
  have hcoeq : HasCoequalizer r₀ r₁ := Regular.hasCoequalizer_of_isKernelPair hkp
  refine ⟨hcoeq, ?_⟩
  have hfac : coequalizer.π r₀ r₁ ≫ coequalizer.desc f hkp.w = f := coequalizer.π_desc f hkp.w
  rw [← hfac] at hkp
  exact hkp.cancel_right (coequalizer.condition r₀ r₁)

/-- Canonical order isomorphism `RegQuot A ≃o EffEqRel A` in any regular category `C`, sending a
regular quotient `[q : A ⟶ Q]` to its kernel pair and `[R ⇉ A]` to its coequalizer. -/
noncomputable def regQuotOrderIsoEffEqRel (A : C) : RegQuot A ≃o EffEqRel A where
  toFun := Quotient.lift (fun x : RegEpiRep A ↦ EffEqRel.ofKernelPair x.val.hom)
    (fun x y ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
      ((EffEqRel.mk_le_mk_iff _ _).mpr
        ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _)
          (by rw [← hh₁, ← assoc, pullback.condition, assoc]),
          pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩)
      ((EffEqRel.mk_le_mk_iff _ _).mpr
        ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _)
          (by rw [← hh₂, ← assoc, pullback.condition, assoc]),
          pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩))
  invFun := Quotient.lift
    (fun r : EffEqRelRep A ↦
      @RegQuot.mk _ _ _ _
        (@coequalizer.π _ _ _ _ r.val.fst r.val.snd r.property.hasCoequalizer_and_isKernelPair.1)
        ⟨⟨@coequalizerRegular _ _ _ _ r.val.fst r.val.snd
            r.property.hasCoequalizer_and_isKernelPair.1⟩⟩)
    (fun r₁ r₂ ⟨⟨u, hu₀, hu₁⟩, ⟨v, hv₀, hv₁⟩⟩ ↦ by
      have := r₁.property.hasCoequalizer_and_isKernelPair.1
      have := r₂.property.hasCoequalizer_and_isKernelPair.1
      have : IsRegularEpi (coequalizer.π r₁.val.fst r₁.val.snd) := ⟨⟨coequalizerRegular _ _⟩⟩
      have : IsRegularEpi (coequalizer.π r₂.val.fst r₂.val.snd) := ⟨⟨coequalizerRegular _ _⟩⟩
      exact le_antisymm
        ((RegQuot.mk_le_mk_iff _ _).mpr ⟨coequalizer.desc (coequalizer.π r₂.val.fst r₂.val.snd)
          (by rw [← hu₀, ← hu₁, assoc, assoc, coequalizer.condition]), coequalizer.π_desc _ _⟩)
        ((RegQuot.mk_le_mk_iff _ _).mpr ⟨coequalizer.desc (coequalizer.π r₁.val.fst r₁.val.snd)
          (by rw [← hv₀, ← hv₁, assoc, assoc, coequalizer.condition]), coequalizer.π_desc _ _⟩))
  left_inv x := by
    induction x using RegQuot.ind with | h q =>
    have hkp : IsKernelPair q (pullback.fst q q) (pullback.snd q q) := IsKernelPair.of_hasPullback q
    have : HasCoequalizer (pullback.fst q q) (pullback.snd q q) :=
      Regular.hasCoequalizer_of_isKernelPair hkp
    let π := coequalizer.π (pullback.fst q q) (pullback.snd q q)
    have : IsRegularEpi π := ⟨⟨coequalizerRegular _ _⟩⟩
    let hc_q : IsColimit (Cofork.ofπ q hkp.w) :=
      (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct q)).isColimitCoforkOfIsPullback hkp
    exact le_antisymm
      ((RegQuot.mk_le_mk_iff π q).mpr ⟨coequalizer.desc q hkp.w, coequalizer.π_desc q hkp.w⟩)
      ((RegQuot.mk_le_mk_iff q π).mpr
        ⟨hc_q.desc (Cofork.ofπ π (coequalizer.condition _ _)), Cofork.IsColimit.π_desc hc_q⟩)
  right_inv y := by
    induction y using EffEqRel.ind with | h r₀ r₁ hr =>
    obtain ⟨hcoeq, hkp⟩ := hr.hasCoequalizer_and_isKernelPair
    let sq := IsKernelPair.of_hasPullback (coequalizer.π r₀ r₁)
    exact le_antisymm
      ((EffEqRel.mk_le_mk_iff _ _).mpr ⟨hkp.lift _ _ sq.w, hkp.lift_fst _ _ _, hkp.lift_snd _ _ _⟩)
      ((EffEqRel.mk_le_mk_iff _ _).mpr ⟨sq.lift r₀ r₁ hkp.w, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩)
  map_rel_iff' {x y} := by
    induction x, y using RegQuot.ind₂ with | h q₁ q₂ =>
    change EffEqRel.ofKernelPair q₁ ≤ EffEqRel.ofKernelPair q₂ ↔ RegQuot.mk q₁ ≤ RegQuot.mk q₂
    rw [EffEqRel.ofKernelPair_def, EffEqRel.ofKernelPair_def, EffEqRel.mk_le_mk_iff,
      RegQuot.mk_le_mk_iff]
    refine ⟨fun ⟨u, hu₀, hu₁⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ?_⟩
    · have hkp₁ : IsKernelPair q₁ (pullback.fst q₁ q₁) (pullback.snd q₁ q₁) :=
        IsKernelPair.of_hasPullback q₁
      let hc₁ : IsColimit (Cofork.ofπ q₁ hkp₁.w) :=
        (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct q₁)).isColimitCoforkOfIsPullback
          hkp₁
      exact ⟨hc₁.desc (Cofork.ofπ q₂ (by rw [← hu₀, ← hu₁, assoc, assoc, pullback.condition])),
        Cofork.IsColimit.π_desc hc₁⟩
    · exact ⟨pullback.lift (pullback.fst q₁ q₁) (pullback.snd q₁ q₁)
        (by rw [← hh, ← assoc, pullback.condition, assoc]),
        pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- Definitional unfolding of `CategoryTheory.regQuotOrderIsoEffEqRel` on `x : RegQuot A`. -/
lemma regQuotOrderIsoEffEqRel_def (A : C) (x : RegQuot A) :
    regQuotOrderIsoEffEqRel A x =
      @Quotient.lift _ _ (AntisymmRel.setoid (RegEpiRep A) (· ≤ ·))
        (fun r : RegEpiRep A ↦ EffEqRel.ofKernelPair r.val.hom)
        (fun r₁ r₂ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
          ((EffEqRel.mk_le_mk_iff _ _).mpr
            ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _)
              (by rw [← hh₁, ← assoc, pullback.condition, assoc]),
              pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩)
          ((EffEqRel.mk_le_mk_iff _ _).mpr
            ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _)
              (by rw [← hh₂, ← assoc, pullback.condition, assoc]),
              pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩)) x := rfl

/-- In a regular category `C`, `regQuotOrderIsoEffEqRel A` sends the class of a regular
epimorphism `q : A ⟶ Q` to its kernel pair `EffEqRel.ofKernelPair q`. -/
@[simp, grind =]
lemma regQuotOrderIsoEffEqRel_mk {A Q : C} (q : A ⟶ Q) [IsRegularEpi q] :
    regQuotOrderIsoEffEqRel A (RegQuot.mk q) = EffEqRel.ofKernelPair q := rfl

/-- In a regular category `C`, `(regQuotOrderIsoEffEqRel A).symm` sends the class of an effective
equivalence relation `(r₀, r₁)` to the class of its coequalizer `coequalizer.π r₀ r₁`. -/
@[simp, grind =]
lemma regQuotOrderIsoEffEqRel_symm_mk {R A : C} (r₀ r₁ : R ⟶ A)
    [HasCoequalizer r₀ r₁] [IsRegularEpi (coequalizer.π r₀ r₁)] (hr : IsEffectiveEqRel r₀ r₁) :
    (regQuotOrderIsoEffEqRel A).symm (EffEqRel.mk r₀ r₁ hr) =
      RegQuot.mk (coequalizer.π r₀ r₁) := by
  have hcoeq : HasCoequalizer r₀ r₁ := hr.hasCoequalizer_and_isKernelPair.1
  let π₁ := @coequalizer.π _ _ _ _ r₀ r₁ hcoeq
  let π₂ := coequalizer.π r₀ r₁
  have : IsRegularEpi π₁ := ⟨⟨@coequalizerRegular _ _ _ _ r₀ r₁ hcoeq⟩⟩
  exact le_antisymm
    ((RegQuot.mk_le_mk_iff π₁ π₂).mpr
      ⟨@coequalizer.desc _ _ _ _ r₀ r₁ hcoeq _ π₂ (coequalizer.condition r₀ r₁),
        @coequalizer.π_desc _ _ _ _ r₀ r₁ hcoeq _ π₂ _⟩)
    ((RegQuot.mk_le_mk_iff π₂ π₁).mpr
      ⟨coequalizer.desc π₁ (@coequalizer.condition _ _ _ _ r₀ r₁ hcoeq), coequalizer.π_desc π₁ _⟩)

end RegularQuotientOrderIsoEffEqRel
section EffectiveEqRelTransport
universe v₁ v₂ u₁ u₂

/-- Every right adjoint functor preserves effective equivalence relations. -/
lemma IsEffectiveEqRel.map_of_rightAdjoint {A : Type u₁} [Category.{v₁} A]
    {X : Type u₂} [Category.{v₂} X] (U : A ⥤ X) [U.IsRightAdjoint]
    {R a : A} {r₀ r₁ : R ⟶ a} (hr : IsEffectiveEqRel r₀ r₁) :
    IsEffectiveEqRel (U.map r₀) (U.map r₁) := by
  rw [isEffectiveEqRel_iff] at hr ⊢
  obtain ⟨Y, f, hkp⟩ := hr
  exact ⟨U.obj Y, U.map f, hkp.map U⟩

/-- Forgetting Eilenberg--Moore algebra structure preserves effective equivalence relations. -/
lemma IsEffectiveEqRel.forget_hom {X : Type u₁} [Category.{v₁} X] {T : Monad X}
    {R A : T.Algebra} {r₀ r₁ : R ⟶ A} (hr : IsEffectiveEqRel r₀ r₁) :
    IsEffectiveEqRel r₀.f r₁.f := hr.map_of_rightAdjoint T.forget

/-- Every equivalence of categories preserves effective equivalence relations. -/
lemma IsEffectiveEqRel.map_of_isEquivalence {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (F : A ⥤ B) [F.IsEquivalence]
    {R a : A} {r₀ r₁ : R ⟶ a} (hr : IsEffectiveEqRel r₀ r₁) :
    IsEffectiveEqRel (F.map r₀) (F.map r₁) := hr.map_of_rightAdjoint F

/-- Postcomposing an effective equivalence relation with a target isomorphism yields an effective
equivalence relation. -/
lemma IsEffectiveEqRel.of_iso_target {B : Type u₂} [Category.{v₂} B]
    {R b₁ b₂ : B} {r₀ r₁ : R ⟶ b₁} (e : b₁ ≅ b₂) (hr : IsEffectiveEqRel r₀ r₁) :
    IsEffectiveEqRel (r₀ ≫ e.hom) (r₁ ≫ e.hom) := by
  rw [isEffectiveEqRel_iff] at hr ⊢
  obtain ⟨Y, f, hkp⟩ := hr
  exact ⟨Y, e.inv ≫ f, hkp.of_iso (Iso.refl R) e e (Iso.refl Y)
    (id_comp _).symm (id_comp _).symm (by simp) (by simp)⟩

private lemma effEqRelMapEquiv_wd {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (F : A ⥤ B) [F.IsEquivalence] (a : A) (r₁ r₂ : EffEqRelRep a) (h : AntisymmRel (· ≤ ·) r₁ r₂) :
    EffEqRel.mk (F.map r₁.val.fst) (F.map r₁.val.snd) (r₁.property.map_of_isEquivalence F) =
      EffEqRel.mk (F.map r₂.val.fst) (F.map r₂.val.snd) (r₂.property.map_of_isEquivalence F) := by
  obtain ⟨⟨u, hu₀, hu₁⟩, ⟨v, hv₀, hv₁⟩⟩ := h
  exact le_antisymm
    ((EffEqRel.mk_le_mk_iff _ _).mpr
      ⟨F.map u, by rw [← F.map_comp, hu₀], by rw [← F.map_comp, hu₁]⟩)
    ((EffEqRel.mk_le_mk_iff _ _).mpr
      ⟨F.map v, by rw [← F.map_comp, hv₀], by rw [← F.map_comp, hv₁]⟩)

private lemma effEqRelInvEquiv_wd {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (e : A ≌ B) (a : A) (s₁ s₂ : EffEqRelRep (e.functor.obj a)) (h : AntisymmRel (· ≤ ·) s₁ s₂) :
    EffEqRel.mk (e.inverse.map s₁.val.fst ≫ e.unitIso.inv.app a)
        (e.inverse.map s₁.val.snd ≫ e.unitIso.inv.app a)
        ((s₁.property.map_of_isEquivalence e.inverse).of_iso_target (e.unitIso.symm.app a)) =
      EffEqRel.mk (e.inverse.map s₂.val.fst ≫ e.unitIso.inv.app a)
        (e.inverse.map s₂.val.snd ≫ e.unitIso.inv.app a)
        ((s₂.property.map_of_isEquivalence e.inverse).of_iso_target (e.unitIso.symm.app a)) := by
  obtain ⟨⟨u, hu₀, hu₁⟩, ⟨v, hv₀, hv₁⟩⟩ := h
  exact le_antisymm
    ((EffEqRel.mk_le_mk_iff _ _).mpr
      ⟨e.inverse.map u, by rw [← assoc, ← e.inverse.map_comp, hu₀],
        by rw [← assoc, ← e.inverse.map_comp, hu₁]⟩)
    ((EffEqRel.mk_le_mk_iff _ _).mpr
      ⟨e.inverse.map v, by rw [← assoc, ← e.inverse.map_comp, hv₀],
        by rw [← assoc, ← e.inverse.map_comp, hv₁]⟩)

/-- Canonical order isomorphism `EffEqRel a ≃o EffEqRel (e.functor.obj a)` induced by an
equivalence of categories `e : A ≌ B`. -/
noncomputable def effEqRelOrderIsoOfEquivalence {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (e : A ≌ B) (a : A) :
    EffEqRel a ≃o EffEqRel (e.functor.obj a) where
  toFun := Quotient.lift
    (fun r : EffEqRelRep a ↦
      EffEqRel.mk (e.functor.map r.val.fst) (e.functor.map r.val.snd)
        (r.property.map_of_isEquivalence e.functor))
    (fun r₁ r₂ h ↦ by exact effEqRelMapEquiv_wd e.functor a r₁ r₂ h)
  invFun := Quotient.lift
    (fun s : EffEqRelRep (e.functor.obj a) ↦
      EffEqRel.mk (e.inverse.map s.val.fst ≫ e.unitIso.inv.app a)
        (e.inverse.map s.val.snd ≫ e.unitIso.inv.app a)
        ((s.property.map_of_isEquivalence e.inverse).of_iso_target (e.unitIso.symm.app a)))
    (fun s₁ s₂ h ↦ by exact effEqRelInvEquiv_wd e a s₁ s₂ h)
  left_inv x := by
    induction x using EffEqRel.ind with | h r₀ r₁ hr =>
    rename_i R
    exact (EffEqRel.mk_eq_mk_iff _ _).mpr
      ⟨(e.unitIso.app R).symm, (e.unitIso.inv.naturality r₀).symm,
        (e.unitIso.inv.naturality r₁).symm⟩
  right_inv y := by
    induction y using EffEqRel.ind with | h s₀ s₁ hs =>
    rename_i S
    have htri : (e.functor.map (e.unitIso.inv.app a) :
        e.functor.obj (e.inverse.obj (e.functor.obj a)) ⟶ e.functor.obj a) =
        e.counitIso.hom.app (e.functor.obj a) :=
      (cancel_epi (e.functor.map (e.unitIso.hom.app a))).mp
        (by rw [← e.functor.map_comp, e.unitIso.hom_inv_id_app, e.functor.map_id];
            exact (e.functor_unit_comp a).symm)
    exact (EffEqRel.mk_eq_mk_iff _ _).mpr
      ⟨e.counitIso.app S,
        by change e.counitIso.hom.app S ≫ s₀ =
             e.functor.map (e.inverse.map s₀ ≫ e.unitIso.inv.app a)
           rw [e.functor.map_comp, htri]; exact (e.counitIso.hom.naturality s₀).symm,
        by change e.counitIso.hom.app S ≫ s₁ =
             e.functor.map (e.inverse.map s₁ ≫ e.unitIso.inv.app a)
           rw [e.functor.map_comp, htri]; exact (e.counitIso.hom.naturality s₁).symm⟩
  map_rel_iff' {x y} := by
    induction x using EffEqRel.ind with | h r₁₀ r₁₁ hr₁ =>
    induction y using EffEqRel.ind with | h r₂₀ r₂₁ hr₂ =>
    change EffEqRel.mk (e.functor.map r₁₀) (e.functor.map r₁₁)
          (hr₁.map_of_isEquivalence e.functor) ≤
        EffEqRel.mk (e.functor.map r₂₀) (e.functor.map r₂₁)
          (hr₂.map_of_isEquivalence e.functor) ↔
      EffEqRel.mk r₁₀ r₁₁ hr₁ ≤ EffEqRel.mk r₂₀ r₂₁ hr₂
    rw [EffEqRel.mk_le_mk_iff, EffEqRel.mk_le_mk_iff]
    exact ⟨fun ⟨u, hu₀, hu₁⟩ ↦ ⟨e.functor.preimage u,
        e.functor.map_injective (by rw [e.functor.map_comp, e.functor.map_preimage, hu₀]),
        e.functor.map_injective (by rw [e.functor.map_comp, e.functor.map_preimage, hu₁])⟩,
      fun ⟨u, hu₀, hu₁⟩ ↦
        ⟨e.functor.map u, by rw [← e.functor.map_comp, hu₀], by rw [← e.functor.map_comp, hu₁]⟩⟩

/-- Definitional unfolding of `CategoryTheory.effEqRelOrderIsoOfEquivalence` on `x : EffEqRel a`. -/
lemma effEqRelOrderIsoOfEquivalence_def {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (e : A ≌ B) (a : A) (x : EffEqRel a) :
    effEqRelOrderIsoOfEquivalence e a x =
      @Quotient.lift _ _ (AntisymmRel.setoid (EffEqRelRep a) (· ≤ ·))
        (fun r : EffEqRelRep a ↦
          EffEqRel.mk (e.functor.map r.val.fst) (e.functor.map r.val.snd)
            (r.property.map_of_isEquivalence e.functor))
        (fun r₁ r₂ h ↦ by exact effEqRelMapEquiv_wd e.functor a r₁ r₂ h) x := rfl

/-- Given an equivalence `e : A ≌ B`, `effEqRelOrderIsoOfEquivalence e a` sends `[r₀, r₁]` on `a`
to `[e.functor.map r₀, e.functor.map r₁]`. -/
@[simp, grind =]
lemma effEqRelOrderIsoOfEquivalence_mk {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (e : A ≌ B) {R a : A} (r₀ r₁ : R ⟶ a)
    (hr : IsEffectiveEqRel r₀ r₁) :
    effEqRelOrderIsoOfEquivalence e a (EffEqRel.mk r₀ r₁ hr) =
      EffEqRel.mk (e.functor.map r₀) (e.functor.map r₁) (hr.map_of_isEquivalence e.functor) := rfl

/-- Given an equivalence `e : A ≌ B`, `(effEqRelOrderIsoOfEquivalence e a).symm` sends `[s₀, s₁]`
on `e.functor.obj a` to `[e.inverse.map s₀ ≫ e.unitIso.inv.app a, ...]`. -/
@[simp, grind =]
lemma effEqRelOrderIsoOfEquivalence_symm_mk {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (e : A ≌ B) {a : A} {S : B}
    (s₀ s₁ : S ⟶ e.functor.obj a) (hs : IsEffectiveEqRel s₀ s₁) :
    (effEqRelOrderIsoOfEquivalence e a).symm (EffEqRel.mk s₀ s₁ hs) =
      EffEqRel.mk (e.inverse.map s₀ ≫ e.unitIso.inv.app a) (e.inverse.map s₁ ≫ e.unitIso.inv.app a)
        ((hs.map_of_isEquivalence e.inverse).of_iso_target (e.unitIso.symm.app a)) := rfl

end EffectiveEqRelTransport
section MaltsevReflexiveRelations
universe v u
attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

variable {C : Type u} [Category.{v} C]

private lemma bourn_isIso_of_mono_of_fac [HasPullbacks C] (hB : IsBournProtomodular C)
    {E B M : C} (f : E ⟶ B) (Q : PtCat B) (m : M ⟶ Q.obj) [Mono m]
    (s' : B ⟶ M) (hs : s' ≫ m = Q.s) (k' : pullback Q.p f ⟶ M)
    (hk : k' ≫ m = pullback.fst Q.p f) : IsIso m := by
  let P : PtCat B := ⟨M, m ≫ Q.p, s', by rw [← assoc, hs, Q.sec]⟩
  let u : P ⟶ Q := ⟨m, rfl, hs⟩
  have : (PtCat.pullback f).ReflectsIsomorphisms := isBournProtomodular_iff.mp hB f
  let uPb : pullback P.p f ⟶ pullback Q.p f := ((PtCat.pullback f).map u).hom
  let invPb : pullback Q.p f ⟶ pullback P.p f :=
    pullback.lift k' (pullback.snd Q.p f) (by dsimp [P]; rw [← assoc, hk, pullback.condition])
  have h1 : uPb ≫ invPb = 𝟙 _ := by
    refine pullback.hom_ext ?_ (by dsimp [uPb, invPb]; simp)
    rw [← cancel_mono m]
    calc ((uPb ≫ invPb) ≫ pullback.fst P.p f) ≫ m
      _ = uPb ≫ (invPb ≫ pullback.fst P.p f) ≫ m := by simp only [assoc]
      _ = uPb ≫ pullback.fst Q.p f := by dsimp [invPb]; rw [pullback.lift_fst, hk]
      _ = (𝟙 (pullback P.p f) ≫ pullback.fst P.p f) ≫ m := by dsimp [uPb, u]; simp
  have h2 : invPb ≫ uPb = 𝟙 _ := by
    refine pullback.hom_ext ?_ (by dsimp [uPb, invPb]; simp)
    dsimp [uPb, invPb, u]; simp [hk]
  have : IsIso ((PtCat.pullback f).map u).hom := ⟨⟨invPb, h1, h2⟩⟩
  have : IsIso ((PtCat.pullback f).map u) := PtCat.isIso_of_isIso_hom _
  exact (PtCat.isIso_iff_isIso_hom u).mp (isIso_of_reflects_iso u (PtCat.pullback f))

private lemma bourn_prod_factor [HasFiniteLimits C] (hB : IsBournProtomodular C)
    {E B X R : C} (f : E ⟶ B) (Q : PtCat B) (φ : Q.obj ⟶ Limits.prod X X)
    {r₀ r₁ : R ⟶ X} (hmono : Mono (Limits.prod.lift r₀ r₁))
    (sR : B ⟶ R) (hsR : Q.s ≫ φ = sR ≫ Limits.prod.lift r₀ r₁)
    (kR : pullback Q.p f ⟶ R) (hkR : pullback.fst Q.p f ≫ φ = kR ≫ Limits.prod.lift r₀ r₁) :
    ∃ d : Q.obj ⟶ R, d ≫ r₀ = φ ≫ Limits.prod.fst ∧ d ≫ r₁ = φ ≫ Limits.prod.snd := by
  let m := pullback.fst φ (Limits.prod.lift r₀ r₁)
  have : Mono m := pullback.fst_of_mono
  have hm : IsIso m := bourn_isIso_of_mono_of_fac hB f Q m
    (pullback.lift Q.s sR hsR) (pullback.lift_fst _ _ _)
    (pullback.lift (pullback.fst Q.p f) kR hkR) (pullback.lift_fst _ _ _)
  let d : Q.obj ⟶ R := inv m ≫ pullback.snd φ (Limits.prod.lift r₀ r₁)
  have hd : d ≫ Limits.prod.lift r₀ r₁ = φ := by
    dsimp [d, m]; rw [assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨d, by simpa only [assoc, Limits.prod.lift_fst] using hd =≫ Limits.prod.fst,
    by simpa only [assoc, Limits.prod.lift_snd] using hd =≫ Limits.prod.snd⟩

private lemma isInternalEqRel_of_reflexive_of_isBournProtomodular [HasFiniteLimits C]
    (hB : IsBournProtomodular C) {R X : C} {r₀ r₁ : R ⟶ X}
    (hmono : Mono (Limits.prod.lift r₀ r₁)) {δ : X ⟶ R} (hδ₀ : δ ≫ r₀ = 𝟙 X) (hδ₁ : δ ≫ r₁ = 𝟙 X) :
    IsInternalEqRel r₀ r₁ := by
  rw [isInternalEqRel_iff]
  let Qsym : PtCat R := ⟨pullback r₀ r₀, pullback.fst r₀ r₀,
    pullback.lift (𝟙 R) (𝟙 R) rfl, pullback.lift_fst _ _ _⟩
  obtain ⟨dsym, hdsym₀, hdsym₁⟩ := bourn_prod_factor hB δ Qsym
    (Limits.prod.lift (pullback.fst r₀ r₀ ≫ r₁) (pullback.snd r₀ r₀ ≫ r₁)) hmono (r₁ ≫ δ)
    (Limits.prod.hom_ext
      (by dsimp [Qsym]; rw [assoc, Limits.prod.lift_fst, pullback.lift_fst_assoc, id_comp,
        assoc, Limits.prod.lift_fst, assoc, hδ₀, comp_id])
      (by dsimp [Qsym]; rw [assoc, Limits.prod.lift_snd, pullback.lift_snd_assoc, id_comp,
        assoc, Limits.prod.lift_snd, assoc, hδ₁, comp_id]))
    (pullback.fst Qsym.p δ ≫ pullback.snd r₀ r₀)
    (Limits.prod.hom_ext
      (by
        have hc1 : pullback.fst Qsym.p δ ≫ pullback.fst r₀ r₀ = pullback.snd Qsym.p δ ≫ δ :=
          pullback.condition
        dsimp [Qsym] at hc1 ⊢
        rw [assoc, Limits.prod.lift_fst, assoc, Limits.prod.lift_fst, ← assoc, hc1, assoc, hδ₁,
          comp_id, assoc, ← pullback.condition, ← assoc, hc1, assoc, hδ₀, comp_id])
      (by dsimp [Qsym]; rw [assoc, Limits.prod.lift_snd, assoc, Limits.prod.lift_snd, assoc]))
  let Qtr : PtCat R := ⟨pullback r₁ r₀, pullback.fst r₁ r₀,
    pullback.lift (𝟙 R) (r₁ ≫ δ) (by rw [id_comp, assoc, hδ₀, comp_id]), pullback.lift_fst _ _ _⟩
  obtain ⟨dtr, hdtr₀, hdtr₁⟩ := bourn_prod_factor hB δ Qtr
    (Limits.prod.lift (pullback.fst r₁ r₀ ≫ r₀) (pullback.snd r₁ r₀ ≫ r₁)) hmono (𝟙 R)
    (Limits.prod.hom_ext
      (by dsimp [Qtr]; rw [assoc, Limits.prod.lift_fst, pullback.lift_fst_assoc, id_comp, id_comp,
        Limits.prod.lift_fst])
      (by dsimp [Qtr]; rw [assoc, Limits.prod.lift_snd, pullback.lift_snd_assoc, assoc, hδ₁,
        comp_id, id_comp, Limits.prod.lift_snd]))
    (pullback.fst Qtr.p δ ≫ pullback.snd r₁ r₀)
    (Limits.prod.hom_ext
      (by
        have hc1 : pullback.fst Qtr.p δ ≫ pullback.fst r₁ r₀ = pullback.snd Qtr.p δ ≫ δ :=
          pullback.condition
        dsimp [Qtr] at hc1 ⊢
        rw [assoc, Limits.prod.lift_fst, assoc, Limits.prod.lift_fst, ← assoc, hc1, assoc, hδ₀,
          comp_id, assoc, ← pullback.condition, ← assoc, hc1, assoc, hδ₁, comp_id])
      (by dsimp [Qtr]; rw [assoc, Limits.prod.lift_snd, assoc, Limits.prod.lift_snd, assoc]))
  refine ⟨fun W u v hu₀ hu₁ ↦ (cancel_mono (Limits.prod.lift r₀ r₁)).mp (Limits.prod.hom_ext
    (by rw [assoc, Limits.prod.lift_fst, assoc, Limits.prod.lift_fst, hu₀])
    (by rw [assoc, Limits.prod.lift_snd, assoc, Limits.prod.lift_snd, hu₁])), ⟨δ, hδ₀, hδ₁⟩, ?_, ?_⟩
  · let uσ : R ⟶ Qsym.obj := pullback.lift (𝟙 R) (r₀ ≫ δ) (by rw [id_comp, assoc, hδ₀, comp_id])
    exact ⟨uσ ≫ dsym,
      by dsimp [uσ]; rw [assoc, hdsym₀, Limits.prod.lift_fst, pullback.lift_fst_assoc, id_comp],
      by dsimp [uσ]; rw [assoc, hdsym₁, Limits.prod.lift_snd, pullback.lift_snd_assoc, assoc, hδ₁,
        comp_id]⟩
  · exact fun W a b hab ↦ ⟨pullback.lift a b hab ≫ dtr,
      by rw [assoc, hdtr₀, Limits.prod.lift_fst, pullback.lift_fst_assoc],
      by rw [assoc, hdtr₁, Limits.prod.lift_snd, pullback.lift_snd_assoc]⟩

end MaltsevReflexiveRelations
section BorceuxBournPushouts
universe v u
attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

variable {C : Type u} [Category.{v} C]

variable (C) in
/-- A category `C` admits pushouts of regular epimorphisms along regular epimorphisms if every
span `q₁ : X ⟶ Q₁`, `q₂ : X ⟶ Q₂` of regular epimorphisms has a pushout in `C`. -/
def HasPushoutsOfRegularEpis : Prop :=
  ∀ ⦃X Q₁ Q₂ : C⦄ (q₁ : X ⟶ Q₁) (q₂ : X ⟶ Q₂) [IsRegularEpi q₁] [IsRegularEpi q₂],
    HasPushout q₁ q₂

/-- Definitional characterization of `CategoryTheory.HasPushoutsOfRegularEpis`. -/
@[grind =]
lemma hasPushoutsOfRegularEpis_iff :
    HasPushoutsOfRegularEpis C ↔
      ∀ ⦃X Q₁ Q₂ : C⦄ (q₁ : X ⟶ Q₁) (q₂ : X ⟶ Q₂) [IsRegularEpi q₁] [IsRegularEpi q₂],
        HasPushout q₁ q₂ := Iff.rfl

/-- **Borceux--Bourn Pushout Theorem**: every Bourn-protomodular Barr-exact category admits
pushouts of regular epimorphisms along regular epimorphisms. -/
theorem IsBarrExact.hasPushoutsOfRegularEpis_of_isBournProtomodular (hExact : IsBarrExact C)
    (hB : ∀ [HasPullbacks C], IsBournProtomodular C) : HasPushoutsOfRegularEpis C := by
  have : Regular C := hExact.regular
  rw [hasPushoutsOfRegularEpis_iff]
  intro X Q₁ Q₂ q₁ q₂ hq₁ hq₂
  let r₁₀ := pullback.fst q₁ q₁; let r₁₁ := pullback.snd q₁ q₁
  let r₂₀ := pullback.fst q₂ q₂; let r₂₁ := pullback.snd q₂ q₂
  let δ₁ : X ⟶ pullback q₁ q₁ := pullback.lift (𝟙 X) (𝟙 X) rfl
  let δ₂ : X ⟶ pullback q₂ q₂ := pullback.lift (𝟙 X) (𝟙 X) rfl
  let S := pullback r₁₁ r₂₀
  let φ : S ⟶ Limits.prod X X :=
    Limits.prod.lift (pullback.fst r₁₁ r₂₀ ≫ r₁₀) (pullback.snd r₁₁ r₂₀ ≫ r₂₁)
  let fac := Regular.strongEpiMonoFactorisation φ
  let t₀ : fac.I ⟶ X := fac.m ≫ Limits.prod.fst
  let t₁ : fac.I ⟶ X := fac.m ≫ Limits.prod.snd
  have hmono_t : Mono (Limits.prod.lift t₀ t₁) := by
    have heq : Limits.prod.lift t₀ t₁ = fac.m := Limits.prod.hom_ext (by simp [t₀]) (by simp [t₁])
    rw [heq]; exact fac.m_mono
  let δS : X ⟶ S := pullback.lift δ₁ δ₂ (by simp [δ₁, δ₂, r₁₁, r₂₀])
  have hδt₀ : (δS ≫ fac.e) ≫ t₀ = 𝟙 X := by
    dsimp [t₀, δS, φ]; rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_fst]
    simp [δ₁, r₁₀]
  have hδt₁ : (δS ≫ fac.e) ≫ t₁ = 𝟙 X := by
    dsimp [t₁, δS, φ]; rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_snd]
    simp [δ₂, r₂₁]
  obtain ⟨Y₀, f₀, hkp₀⟩ := hExact.exists_isKernelPair
    (isInternalEqRel_of_reflexive_of_isBournProtomodular hB hmono_t hδt₀ hδt₁)
  have : HasCoequalizer t₀ t₁ := Regular.hasCoequalizer_of_isKernelPair hkp₀
  let π := coequalizer.π t₀ t₁
  have : IsRegularEpi π := ⟨⟨coequalizerRegular t₀ t₁⟩⟩
  have : Epi fac.e := (IsRegularEpi.getStruct fac.e).epi
  have : Epi q₁ := hq₁.regularEpi.some.epi; have : Epi q₂ := hq₂.regularEpi.some.epi
  have : Epi π := ‹IsRegularEpi π›.regularEpi.some.epi
  let j₁ : pullback q₁ q₁ ⟶ S := pullback.lift (𝟙 _) (r₁₁ ≫ δ₂) (by simp [δ₂, r₂₀])
  let j₂ : pullback q₂ q₂ ⟶ S := pullback.lift (r₂₀ ≫ δ₁) (𝟙 _) (by simp [δ₁, r₁₁])
  have hj₁₀ : (j₁ ≫ fac.e) ≫ t₀ = r₁₀ := by
    dsimp [t₀, j₁, φ]
    rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_fst, pullback.lift_fst_assoc, id_comp]
  have hj₁₁ : (j₁ ≫ fac.e) ≫ t₁ = r₁₁ := by
    dsimp [t₁, j₁, φ]; rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_snd]; simp [δ₂, r₂₁]
  have hj₂₀ : (j₂ ≫ fac.e) ≫ t₀ = r₂₀ := by
    dsimp [t₀, j₂, φ]; rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_fst]; simp [δ₁, r₁₀]
  have hj₂₁ : (j₂ ≫ fac.e) ≫ t₁ = r₂₁ := by
    dsimp [t₁, j₂, φ]
    rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_snd, pullback.lift_snd_assoc, id_comp]
  have hw₁ : r₁₀ ≫ π = r₁₁ ≫ π := by
    rw [← hj₁₀, ← hj₁₁, assoc (j₁ ≫ fac.e), assoc (j₁ ≫ fac.e), coequalizer.condition]
  have hw₂ : r₂₀ ≫ π = r₂₁ ≫ π := by
    rw [← hj₂₀, ← hj₂₁, assoc (j₂ ≫ fac.e), assoc (j₂ ≫ fac.e), coequalizer.condition]
  let hc₁ : IsColimit (Cofork.ofπ q₁ (pullback.condition (f := q₁) (g := q₁))) :=
    (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct q₁)).isColimitCoforkOfIsPullback
      (IsKernelPair.of_hasPullback q₁)
  let hc₂ : IsColimit (Cofork.ofπ q₂ (pullback.condition (f := q₂) (g := q₂))) :=
    (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct q₂)).isColimitCoforkOfIsPullback
      (IsKernelPair.of_hasPullback q₂)
  let i₁ : Q₁ ⟶ coequalizer t₀ t₁ := hc₁.desc (Cofork.ofπ π hw₁)
  let i₂ : Q₂ ⟶ coequalizer t₀ t₁ := hc₂.desc (Cofork.ofπ π hw₂)
  have hi₁ : q₁ ≫ i₁ = π := Cofork.IsColimit.π_desc hc₁
  have hi₂ : q₂ ≫ i₂ = π := Cofork.IsColimit.π_desc hc₂
  have hs (s : PushoutCocone q₁ q₂) : t₀ ≫ (q₁ ≫ s.inl) = t₁ ≫ (q₁ ≫ s.inl) := by
    rw [← cancel_epi fac.e]
    have he₀ : fac.e ≫ t₀ = pullback.fst r₁₁ r₂₀ ≫ r₁₀ := by
      dsimp [t₀, φ]; rw [← assoc, fac.fac, Limits.prod.lift_fst]
    have he₁ : fac.e ≫ t₁ = pullback.snd r₁₁ r₂₀ ≫ r₂₁ := by
      dsimp [t₁, φ]; rw [← assoc, fac.fac, Limits.prod.lift_snd]
    rw [← assoc fac.e t₀, he₀, ← assoc fac.e t₁, he₁]
    calc (pullback.fst r₁₁ r₂₀ ≫ r₁₀) ≫ q₁ ≫ s.inl
      _ = pullback.fst r₁₁ r₂₀ ≫ (r₁₀ ≫ q₁) ≫ s.inl := by simp only [assoc]
      _ = pullback.fst r₁₁ r₂₀ ≫ (r₁₁ ≫ q₁) ≫ s.inl := by
          rw [pullback.condition (f := q₁) (g := q₁)]
      _ = (pullback.fst r₁₁ r₂₀ ≫ r₁₁) ≫ q₂ ≫ s.inr := by rw [assoc, s.condition, assoc]
      _ = (pullback.snd r₁₁ r₂₀ ≫ r₂₀) ≫ q₂ ≫ s.inr := by
          rw [pullback.condition (f := r₁₁) (g := r₂₀)]
      _ = pullback.snd r₁₁ r₂₀ ≫ (r₂₀ ≫ q₂) ≫ s.inr := by simp only [assoc]
      _ = pullback.snd r₁₁ r₂₀ ≫ (r₂₁ ≫ q₂) ≫ s.inr := by
          rw [pullback.condition (f := q₂) (g := q₂)]
      _ = (pullback.snd r₁₁ r₂₀ ≫ r₂₁) ≫ q₁ ≫ s.inl := by simp only [assoc, s.condition]
  exact ⟨⟨⟨PushoutCocone.mk i₁ i₂ (hi₁.trans hi₂.symm),
    PushoutCocone.IsColimit.mk _ (fun s ↦ coequalizer.desc (q₁ ≫ s.inl) (hs s))
      (fun s ↦ (cancel_epi q₁).mp (by
        rw [← assoc, hi₁]; exact coequalizer.π_desc (q₁ ≫ s.inl) (hs s)))
      (fun s ↦ (cancel_epi q₂).mp (by
        rw [← assoc, hi₂]; exact (coequalizer.π_desc (q₁ ≫ s.inl) (hs s)).trans s.condition))
      (fun s m hm₁ _ ↦ (cancel_epi π).mp (by
        rw [← hi₁, assoc, hm₁, hi₁]; exact (coequalizer.π_desc (q₁ ≫ s.inl) (hs s)).symm))⟩⟩⟩

end BorceuxBournPushouts
section RegularQuotientSemilatticeSup
universe v u
variable {C : Type u} [Category.{v} C]

private lemma isRegularEpi_comp_of_regular [Regular C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsRegularEpi f] [IsRegularEpi g] : IsRegularEpi (f ≫ g) := by
  have : StrongEpi (f ≫ g) := strongEpi_comp f g
  exact isRegularEpi_of_strongEpi (f ≫ g)

private lemma isRegularEpi_pushout_inl {X Q₁ Q₂ : C} (q₁ : X ⟶ Q₁) (q₂ : X ⟶ Q₂)
    [IsRegularEpi q₂] [HasPushout q₁ q₂] : IsRegularEpi (pushout.inl q₁ q₂) :=
  ⟨⟨regularOfIsPushoutSndOfRegular (IsRegularEpi.getStruct q₂) pushout.condition
    (pushoutIsPushout q₁ q₂)⟩⟩

private lemma isRegularEpi_comp_pushout_inl [Regular C]
    {X Q₁ Q₂ : C} (q₁ : X ⟶ Q₁) (q₂ : X ⟶ Q₂) [IsRegularEpi q₁] [IsRegularEpi q₂]
    [HasPushout q₁ q₂] : IsRegularEpi (q₁ ≫ pushout.inl q₁ q₂) :=
  let _ : IsRegularEpi (pushout.inl q₁ q₂) := isRegularEpi_pushout_inl q₁ q₂
  isRegularEpi_comp_of_regular q₁ (pushout.inl q₁ q₂)

private lemma regQuotSup_wd [Regular C] (hPush : HasPushoutsOfRegularEpis C) {X : C}
    (x₁ x₂ y₁ y₂ : RegEpiRep X) (h₁ : AntisymmRel (· ≤ ·) x₁ y₁)
    (h₂ : AntisymmRel (· ≤ ·) x₂ y₂) :
    @RegQuot.mk C _ X
        (@pushout C _ _ _ _ x₁.val.hom x₂.val.hom
            (@hPush _ _ _ x₁.val.hom x₂.val.hom x₁.property x₂.property))
        (x₁.val.hom ≫
          @pushout.inl C _ _ _ _ x₁.val.hom x₂.val.hom
              (@hPush _ _ _ x₁.val.hom x₂.val.hom x₁.property x₂.property))
        (@isRegularEpi_comp_pushout_inl C _ _ _ _ _ x₁.val.hom x₂.val.hom x₁.property x₂.property
          (@hPush _ _ _ x₁.val.hom x₂.val.hom x₁.property x₂.property)) =
      @RegQuot.mk C _ X
        (@pushout C _ _ _ _ y₁.val.hom y₂.val.hom
            (@hPush _ _ _ y₁.val.hom y₂.val.hom y₁.property y₂.property))
        (y₁.val.hom ≫
          @pushout.inl C _ _ _ _ y₁.val.hom y₂.val.hom
              (@hPush _ _ _ y₁.val.hom y₂.val.hom y₁.property y₂.property))
        (@isRegularEpi_comp_pushout_inl C _ _ _ _ _ y₁.val.hom y₂.val.hom y₁.property y₂.property
          (@hPush _ _ _ y₁.val.hom y₂.val.hom y₁.property y₂.property)) := by
  obtain ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ := h₁; obtain ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ := h₂
  have := x₁.property; have := x₂.property; have := y₁.property; have := y₂.property
  have := hPush x₁.val.hom x₂.val.hom; have := hPush y₁.val.hom y₂.val.hom
  have := isRegularEpi_comp_pushout_inl x₁.val.hom x₂.val.hom
  have := isRegularEpi_comp_pushout_inl y₁.val.hom y₂.val.hom
  exact le_antisymm
    ((RegQuot.mk_le_mk_iff _ _).mpr ⟨pushout.desc (u₁ ≫ pushout.inl y₁.val.hom y₂.val.hom)
      (u₂ ≫ pushout.inr y₁.val.hom y₂.val.hom)
      (by rw [← assoc, hu₁, ← assoc, hu₂, pushout.condition]),
      by rw [assoc, pushout.inl_desc, ← assoc, hu₁]⟩)
    ((RegQuot.mk_le_mk_iff _ _).mpr ⟨pushout.desc (v₁ ≫ pushout.inl x₁.val.hom x₂.val.hom)
      (v₂ ≫ pushout.inr x₁.val.hom x₂.val.hom)
      (by rw [← assoc, hv₁, ← assoc, hv₂, pushout.condition]),
      by rw [assoc, pushout.inl_desc, ← assoc, hv₁]⟩)

/-- In a regular category `C` admitting pushouts of regular epimorphisms along regular
epimorphisms, `RegQuot X` forms a join-semilattice with `[q₁] ⊔ [q₂]` given by
`[q₁ ≫ pushout.inl q₁ q₂]`. -/
@[instance_reducible]
noncomputable def RegQuot.semilatticeSup [Regular C] (hPush : HasPushoutsOfRegularEpis C)
    (X : C) : SemilatticeSup (RegQuot X) where
  __ := RegQuot.instPartialOrder X
  sup := Quotient.lift₂
    (fun x y : RegEpiRep X ↦
      @RegQuot.mk C _ X
        (@pushout C _ _ _ _ x.val.hom y.val.hom
            (@hPush _ _ _ x.val.hom y.val.hom x.property y.property))
        (x.val.hom ≫ @pushout.inl C _ _ _ _ x.val.hom y.val.hom
            (@hPush _ _ _ x.val.hom y.val.hom x.property y.property))
        (by exact @isRegularEpi_comp_pushout_inl C _ _ _ _ _ x.val.hom y.val.hom x.property
              y.property (@hPush _ _ _ x.val.hom y.val.hom x.property y.property)))
    (fun x₁ x₂ y₁ y₂ h₁ h₂ ↦ by exact regQuotSup_wd hPush x₁ x₂ y₁ y₂ h₁ h₂)
  le_sup_left x y := RegQuot.ind₂ (fun _ _ q₁ q₂ _ _ ↦ by
    have := hPush q₁ q₂; have := isRegularEpi_comp_pushout_inl q₁ q₂
    exact (RegQuot.mk_le_mk_iff _ _).mpr ⟨pushout.inl q₁ q₂, rfl⟩) x y
  le_sup_right x y := RegQuot.ind₂ (fun _ _ q₁ q₂ _ _ ↦ by
    have := hPush q₁ q₂; have := isRegularEpi_comp_pushout_inl q₁ q₂
    exact (RegQuot.mk_le_mk_iff _ _).mpr ⟨pushout.inr q₁ q₂, pushout.condition.symm⟩) x y
  sup_le x y z := RegQuot.ind₃ (fun _ _ _ q₁ q₂ q₃ _ _ _ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ by
    have := hPush q₁ q₂; have := isRegularEpi_comp_pushout_inl q₁ q₂
    exact (RegQuot.mk_le_mk_iff _ _).mpr
      ⟨pushout.desc h₁ h₂ (hh₁.trans hh₂.symm), by rw [assoc, pushout.inl_desc, hh₁]⟩) x y z

/-- Definitional unfolding of `(RegQuot.semilatticeSup hPush X).sup a b`. -/
lemma RegQuot.semilatticeSup_def [Regular C] (hPush : HasPushoutsOfRegularEpis C) (X : C)
    (a b : RegQuot X) :
    (RegQuot.semilatticeSup hPush X).sup a b =
      @Quotient.lift₂ _ _ _ (AntisymmRel.setoid (RegEpiRep X) (· ≤ ·))
        (AntisymmRel.setoid (RegEpiRep X) (· ≤ ·))
        (fun x y : RegEpiRep X ↦
          @RegQuot.mk C _ X
            (@pushout C _ _ _ _ x.val.hom y.val.hom
                (@hPush _ _ _ x.val.hom y.val.hom x.property y.property))
            (x.val.hom ≫
              @pushout.inl C _ _ _ _ x.val.hom y.val.hom
                  (@hPush _ _ _ x.val.hom y.val.hom x.property y.property))
            (by exact @isRegularEpi_comp_pushout_inl C _ _ _ _ _ x.val.hom y.val.hom
                  x.property y.property
                  (@hPush _ _ _ x.val.hom y.val.hom x.property y.property)))
        (fun x₁ x₂ y₁ y₂ h₁ h₂ ↦ by exact regQuotSup_wd hPush x₁ x₂ y₁ y₂ h₁ h₂) a b := rfl

/-- In a regular category admitting pushouts of regular epimorphisms, the join of `[q₁]` and `[q₂]`
in `RegQuot X` is represented by the pushout diagonal `q₁ ≫ pushout.inl q₁ q₂`. -/
@[simp, grind =]
lemma RegQuot.mk_sup_mk [Regular C] (hPush : HasPushoutsOfRegularEpis C)
    {X Q₁ Q₂ : C} (q₁ : X ⟶ Q₁) (q₂ : X ⟶ Q₂) [IsRegularEpi q₁] [IsRegularEpi q₂]
    [HasPushout q₁ q₂] [IsRegularEpi (q₁ ≫ pushout.inl q₁ q₂)] :
    (RegQuot.semilatticeSup hPush X).sup (RegQuot.mk q₁) (RegQuot.mk q₂) =
      RegQuot.mk (q₁ ≫ pushout.inl q₁ q₂) := rfl

end RegularQuotientSemilatticeSup
section RegularQuotientWitnesses

/-- Positive non-vacuity witness: `RegQuot (ModuleCat.of ℤ ℤ)` is nontrivial (`𝟙 ℤ` and `ℤ ⟶ 0`
represent distinct regular quotients). -/
lemma RegQuot.nontrivial_int : Nontrivial (RegQuot (ModuleCat.of ℤ ℤ)) := by
  let Z0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ; let U0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ PUnit
  let q0 : Z0 ⟶ U0 := 0
  have : Epi q0 := ⟨fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    cases x; exact (map_zero _).trans (map_zero _).symm⟩
  have : IsRegularEpi q0 := IsRegularEpiCategory.regularEpiOfEpi q0
  refine ⟨RegQuot.mk (𝟙 Z0), RegQuot.mk q0, fun h ↦ ?_⟩
  obtain ⟨e, he⟩ := (RegQuot.mk_eq_mk_iff (𝟙 Z0) q0).mp h
  exact not_id_eq_zero_int ((cancel_mono e.hom).mp (by rw [id_comp, zero_comp]; exact he))

/-- Positive non-vacuity witness: `EffEqRel (ModuleCat.of ℤ ℤ)` is nontrivial. -/
lemma EffEqRel.nontrivial_int : Nontrivial (EffEqRel (ModuleCat.of ℤ ℤ)) :=
  have := RegQuot.nontrivial_int
  (regQuotOrderIsoEffEqRel (ModuleCat.of ℤ ℤ)).symm.toEquiv.nontrivial

/-- Positive non-vacuity witness: non-diagonal (`r₀ ≠ r₁`) effective equivalence relation on
$S_3 \times S_3$ in `GrpCat.{0}`. -/
lemma exists_nontrivial_isEffectiveEqRel :
    ∃ (R A : GrpCat.{0}) (_ : Nontrivial R) (_ : Nontrivial A) (r₀ r₁ : R ⟶ A) (_ : r₀ ≠ r₁),
      IsEffectiveEqRel r₀ r₁ := by
  obtain ⟨R, X, B₀, hR, hX, _, r₀, r₁, f₀, hne, _, hkp⟩ := GrpCat.exists_nontrivial_isKernelPair
  exact ⟨R, X, hR, hX, r₀, r₁, hne, (isEffectiveEqRel_iff _ _).mpr ⟨B₀, f₀, hkp⟩⟩

/-- Negative non-tautology witness: zero morphisms on `ℤ` do not form an effective equivalence
relation. -/
lemma not_isEffectiveEqRel_zero_int :
    ¬ IsEffectiveEqRel (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) 0 :=
  fun h ↦ not_isInternalEqRel_zero_int h.isInternalEqRel

/-- Positive non-vacuity witness: `GrpCat.{0}` is a nontrivial category admitting pushouts of
regular epimorphisms along regular epimorphisms. -/
lemma exists_nontrivial_hasPushoutsOfRegularEpis :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Nontrivial C), HasPushoutsOfRegularEpis C :=
  ⟨GrpCat.{0}, inferInstance, inferInstance,
    GrpCat.isBarrExact.hasPushoutsOfRegularEpis_of_isBournProtomodular
      fun {_} ↦ GrpCat.isBournProtomodular⟩

private inductive FiveSpanObj : Type | w₁ | w₂ | a | b₁ | b₂

@[instance_reducible]
private def fiveSpanObjDecidableEq : DecidableEq FiveSpanObj
  | .w₁, .w₁ | .w₂, .w₂ | .a, .a | .b₁, .b₁ | .b₂, .b₂ => isTrue rfl
  | .w₁, .w₂ | .w₁, .a | .w₁, .b₁ | .w₁, .b₂ | .w₂, .w₁ | .w₂, .a | .w₂, .b₁ | .w₂, .b₂
  | .a, .w₁ | .a, .w₂ | .a, .b₁ | .a, .b₂ | .b₁, .w₁ | .b₁, .w₂ | .b₁, .a | .b₁, .b₂
  | .b₂, .w₁ | .b₂, .w₂ | .b₂, .a | .b₂, .b₁ => isFalse nofun

attribute [local instance] fiveSpanObjDecidableEq
private inductive FiveSpanHom : FiveSpanObj → FiveSpanObj → Type
  | id (x : FiveSpanObj) : FiveSpanHom x x
  | g₁₀ : FiveSpanHom .w₁ .a | g₁₁ : FiveSpanHom .w₁ .a
  | g₂₀ : FiveSpanHom .w₂ .a | g₂₁ : FiveSpanHom .w₂ .a
  | q₁ : FiveSpanHom .a .b₁ | q₂ : FiveSpanHom .a .b₂
  | w₁q₁ : FiveSpanHom .w₁ .b₁ | w₁q₂₀ : FiveSpanHom .w₁ .b₂ | w₁q₂₁ : FiveSpanHom .w₁ .b₂
  | w₂q₂ : FiveSpanHom .w₂ .b₂ | w₂q₁₀ : FiveSpanHom .w₂ .b₁ | w₂q₁₁ : FiveSpanHom .w₂ .b₁

private def FiveSpanHom.comp : ∀ {x y z : FiveSpanObj},
    FiveSpanHom x y → FiveSpanHom y z → FiveSpanHom x z
  | _, _, _, .id _, f => f | _, _, _, f, .id _ => f
  | _, _, _, .g₁₀, .q₁ => .w₁q₁ | _, _, _, .g₁₁, .q₁ => .w₁q₁
  | _, _, _, .g₁₀, .q₂ => .w₁q₂₀ | _, _, _, .g₁₁, .q₂ => .w₁q₂₁
  | _, _, _, .g₂₀, .q₂ => .w₂q₂ | _, _, _, .g₂₁, .q₂ => .w₂q₂
  | _, _, _, .g₂₀, .q₁ => .w₂q₁₀ | _, _, _, .g₂₁, .q₁ => .w₂q₁₁

private instance : SmallCategory FiveSpanObj where
  Hom := FiveSpanHom; id := FiveSpanHom.id; comp := FiveSpanHom.comp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private noncomputable def fiveSpanRegEpi₁ :
    @RegularEpi FiveSpanObj _ FiveSpanObj.a FiveSpanObj.b₁ FiveSpanHom.q₁ where
  W := .w₁; left := .g₁₀; right := .g₁₁; w := rfl
  isColimit := Cofork.IsColimit.mk _
    (fun s ↦ match s.pt, s.π, s.condition with
      | .a, .id _, h => nomatch h | .b₁, .q₁, _ => .id .b₁ | .b₂, .q₂, h => nomatch h)
    (fun s ↦ match s.pt, s.π, s.condition with
      | .a, .id _, h => nomatch h | .b₁, .q₁, _ => rfl | .b₂, .q₂, h => nomatch h)
    (fun s m _ ↦ match s.pt, s.π, s.condition, m with
      | .a, .id _, h, _ => nomatch h | .b₁, .q₁, _, .id _ => rfl | .b₂, .q₂, h, _ => nomatch h)

private noncomputable def fiveSpanRegEpi₂ :
    @RegularEpi FiveSpanObj _ FiveSpanObj.a FiveSpanObj.b₂ FiveSpanHom.q₂ where
  W := .w₂; left := .g₂₀; right := .g₂₁; w := rfl
  isColimit := Cofork.IsColimit.mk _
    (fun s ↦ match s.pt, s.π, s.condition with
      | .a, .id _, h => nomatch h | .b₁, .q₁, h => nomatch h | .b₂, .q₂, _ => .id .b₂)
    (fun s ↦ match s.pt, s.π, s.condition with
      | .a, .id _, h => nomatch h | .b₁, .q₁, h => nomatch h | .b₂, .q₂, _ => rfl)
    (fun s m _ ↦ match s.pt, s.π, s.condition, m with
      | .a, .id _, h, _ => nomatch h | .b₁, .q₁, h, _ => nomatch h | .b₂, .q₂, _, .id _ => rfl)

private lemma fiveSpanNoCospan : ∀ {x : FiveSpanObj},
    (FiveSpanObj.b₁ ⟶ x) → (FiveSpanObj.b₂ ⟶ x) → False
  | .b₁, .id _, i₂ => nomatch i₂

/-- Negative non-tautology witness: not every nontrivial category admits pushouts of regular
epimorphisms along regular epimorphisms. -/
lemma exists_not_hasPushoutsOfRegularEpis :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C), ¬ HasPushoutsOfRegularEpis C := by
  refine ⟨FiveSpanObj, inferInstance, ⟨.b₁, .b₂, by decide⟩, fun hPush ↦ ?_⟩
  let f₁ : (FiveSpanObj.a : FiveSpanObj) ⟶ .b₁ := FiveSpanHom.q₁
  let f₂ : (FiveSpanObj.a : FiveSpanObj) ⟶ .b₂ := FiveSpanHom.q₂
  have : HasPushout f₁ f₂ := @hPush _ _ _ f₁ f₂ ⟨⟨fiveSpanRegEpi₁⟩⟩ ⟨⟨fiveSpanRegEpi₂⟩⟩
  exact fiveSpanNoCospan (pushout.inl f₁ f₂) (pushout.inr f₁ f₂)

end RegularQuotientWitnesses
end CategoryTheory
