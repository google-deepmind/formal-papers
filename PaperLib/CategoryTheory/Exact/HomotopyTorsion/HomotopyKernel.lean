module

public import PaperLib.CategoryTheory.Exact.HomotopyTorsion.Nullhomotopy
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Homotopy Kernels, Homotopy Cokernels, and Existence Criteria

Given a category `B` with a nullhomotopy structure `Θ : NullhomotopyStructure.{w} B`, this module
develops `Θ`-trivial objects, `Θ`-orthogonal pairs, opposite duality `Θ.op`, (strong) homotopy
kernels and cokernels, `Θ`-strong pullbacks and pushouts, existence in pre-pointed and arrow
categories, invertibility under fully faithful adjoints, and `[Nontrivial]` witnesses in
`Arrow Type`, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.NullhomotopyStructure.trivialObj`, `IsOrthogonal`, `IsOrthogonal.unique`,
  `op`, `opIso`, `IsHomotopyKernel`, `IsStrongHomotopyKernel`, `IsHomotopyCokernel`,
  `IsStrongHomotopyCokernel`, `IsStrongPullback`, `IsStrongPushout`.

## Main results

- `PaperLib.CategoryTheory.NullhomotopyStructure.associatedIdeal_iff_factorsThrough_trivialObj`,
  `IsHomotopyKernel.isStrong_of_isDiscrete_of_isClosedIdeal`,
  `IsStrongHomotopyKernel.of_isStrongPullback`, `IsStrongHomotopyCokernel.of_isStrongPushout`,
  `Adjunction.Triple.exists_isStrongHomotopyKernel_ofPreradical`,
  `Arrow.isStrongHomotopyKernel_composablePair`, `Adjunction.isIso_map_of_isHomotopyCokernel`,
  `Adjunction.isIso_map_of_isHomotopyKernel`, `exists_trivialObj_and_not_arrow_type`,
  `exists_isOrthogonal_and_not_arrow_type`.


## References

- Francis Borceux, *Handbook of Categorical Algebra: Volume 1*, Cambridge Univ. Press, 1994.
- C. Cassidy, M. Hébert, and G. M. Kelly, J. Austral. Math. Soc. Ser. A **38** (1985), 287–329.
- Marco Grandis, Cah. Topol. Géom. Différ. Catég. **33** (1992), 135–175.
- Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer, 1998.
- Daniel G. Quillen, *Homotopical Algebra*, Lecture Notes in Math. **43**, Springer, 1967.
* Sandra Mantovani, Mariano Messora, Enrico M. Vitale, *Homotopy torsion theories*,
  arXiv:2308.16843 (2023) (source licensed under CC BY 4.0).

## Tags

category theory, homotopy kernel, homotopy cokernel, strong pullback, pre-pointed category
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

/-! ## Trivial objects, orthogonality, and opposite duality -/

namespace NullhomotopyStructure
section TrivialAndOrthogonal
universe w v u
variable {B : Type u} [Category.{v} B]

@[simp] lemma iso_inv_hom_app {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ') {X Y : B}
    (g : X ⟶ Y) (φ : Θ.hom g) : e.inv.app g (e.hom.app g φ) = φ := by
  rw [← comp_app, e.hom_inv_id, id_app]
@[simp] lemma iso_hom_inv_app {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ') {X Y : B}
    (g : X ⟶ Y) (ψ : Θ'.hom g) : e.hom.app g (e.inv.app g ψ) = ψ := by
  rw [← comp_app, e.inv_hom_id, id_app]
@[simp] lemma ofPreradical_congr_val {R : B ⥤ B} (β : R ⟶ 𝟭 B) {X Y : B}
    {g₁ g₂ : X ⟶ Y} (e : g₁ = g₂) (ψ : (ofPreradical β).hom g₁) :
    ((ofPreradical β).congr e ψ).val = ψ.val := by subst e; rfl
@[simp] lemma ofPrecoradical_congr_val {S : B ⥤ B} (γ : 𝟭 B ⟶ S) {X Y : B}
    {g₁ g₂ : X ⟶ Y} (e : g₁ = g₂) (φ : (ofPrecoradical γ).hom g₁) :
    ((ofPrecoradical γ).congr e φ).val = φ.val := by subst e; rfl
@[simp] lemma ofPreradical_whiskerLeft_val {R : B ⥤ B} (β : R ⟶ 𝟭 B) {W X Y : B}
    {g : X ⟶ Y} (f : W ⟶ X) (ψ : (ofPreradical β).hom g) :
    ((ofPreradical β).whiskerLeft f ψ).val = f ≫ ψ.val := by simp [whiskerLeft_def]
@[simp] lemma ofPreradical_whiskerRight_val {R : B ⥤ B} (β : R ⟶ 𝟭 B) {X Y Z : B}
    {g : X ⟶ Y} (ψ : (ofPreradical β).hom g) (h : Y ⟶ Z) :
    ((ofPreradical β).whiskerRight ψ h).val = ψ.val ≫ R.map h := by simp [whiskerRight_def]
@[simp] lemma ofPrecoradical_whiskerLeft_val {S : B ⥤ B} (γ : 𝟭 B ⟶ S) {W X Y : B}
    {g : X ⟶ Y} (f : W ⟶ X) (φ : (ofPrecoradical γ).hom g) :
    ((ofPrecoradical γ).whiskerLeft f φ).val = S.map f ≫ φ.val := by simp [whiskerLeft_def]
@[simp] lemma ofPrecoradical_whiskerRight_val {S : B ⥤ B} (γ : 𝟭 B ⟶ S) {X Y Z : B}
    {g : X ⟶ Y} (φ : (ofPrecoradical γ).hom g) (h : Y ⟶ Z) :
    ((ofPrecoradical γ).whiskerRight φ h).val = φ.val ≫ h := by simp [whiskerRight_def]

/-- An object `X` is `Θ`-trivial if `𝟙 X` admits at least one nullhomotopy in `Θ`. -/
@[expose] def trivialObj (Θ : NullhomotopyStructure.{w} B) : ObjectProperty B :=
  fun X ↦ Nonempty (Θ.hom (𝟙 X))
lemma trivialObj_def (Θ : NullhomotopyStructure.{w} B) :
    Θ.trivialObj = fun X ↦ Nonempty (Θ.hom (𝟙 X)) := rfl
@[grind =] lemma trivialObj_iff (Θ : NullhomotopyStructure.{w} B) (X : B) :
    Θ.trivialObj X ↔ Nonempty (Θ.hom (𝟙 X)) := Iff.rfl
/-- `Θ.trivialObj` coincides with `MorphismProperty.trivialObj Θ.associatedIdeal`. -/
lemma trivialObj_eq_associatedIdeal_trivialObj (Θ : NullhomotopyStructure.{w} B) :
    Θ.trivialObj = MorphismProperty.trivialObj Θ.associatedIdeal := rfl
instance isStableUnderRetracts_trivialObj (Θ : NullhomotopyStructure.{w} B) :
    Θ.trivialObj.IsStableUnderRetracts :=
  inferInstanceAs (MorphismProperty.trivialObj Θ.associatedIdeal).IsStableUnderRetracts
instance isClosedUnderIsomorphisms_trivialObj (Θ : NullhomotopyStructure.{w} B) :
    Θ.trivialObj.IsClosedUnderIsomorphisms := inferInstance
/-- Any morphism factoring through a `Θ`-trivial object lies in `Θ.associatedIdeal`. -/
lemma associatedIdeal_of_factorsThrough_trivialObj (Θ : NullhomotopyStructure.{w} B)
    {X Y : B} {h : X ⟶ Y} (hf : Θ.trivialObj.FactorsThrough h) : Θ.associatedIdeal h :=
  MorphismProperty.idealOf_trivialObj_le Θ.associatedIdeal h hf
/-- If `Θ.associatedIdeal` is closed, it consists of arrows factoring through `Θ.trivialObj`. -/
theorem associatedIdeal_iff_factorsThrough_trivialObj (Θ : NullhomotopyStructure.{w} B)
    [MorphismProperty.IsClosedIdeal Θ.associatedIdeal] {X Y : B} (h : X ⟶ Y) :
    Θ.associatedIdeal h ↔ Θ.trivialObj.FactorsThrough h := by
  rw [trivialObj_eq_associatedIdeal_trivialObj]
  exact MorphismProperty.IsClosedIdeal.mem_iff_factorsThrough_trivialObj _ h
/-- Isomorphic nullhomotopy structures have the same trivial objects. -/
lemma trivialObj_eq_of_iso {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ') :
    Θ.trivialObj = Θ'.trivialObj := by
  simp only [trivialObj_eq_associatedIdeal_trivialObj, associatedIdeal_eq_of_iso e]
lemma trivialObj_iff_of_iso {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ') (X : B) :
    Θ.trivialObj X ↔ Θ'.trivialObj X := by rw [trivialObj_eq_of_iso e]

/-- `T` is `Θ`-orthogonal to `F` if every morphism `h : T ⟶ F` has a unique nullhomotopy. -/
@[expose] def IsOrthogonal (Θ : NullhomotopyStructure.{w} B) (T F : B) : Prop :=
  ∀ (h : T ⟶ F), Nonempty (Θ.hom h) ∧ Subsingleton (Θ.hom h)
lemma isOrthogonal_def (Θ : NullhomotopyStructure.{w} B) (T F : B) :
    Θ.IsOrthogonal T F = ∀ (h : T ⟶ F), Nonempty (Θ.hom h) ∧ Subsingleton (Θ.hom h) := rfl
@[grind =] lemma isOrthogonal_iff (Θ : NullhomotopyStructure.{w} B) (T F : B) :
    Θ.IsOrthogonal T F ↔
      ∀ (h : T ⟶ F), Nonempty (Θ.hom h) ∧ Subsingleton (Θ.hom h) := Iff.rfl
lemma IsOrthogonal.nonempty {Θ : NullhomotopyStructure.{w} B} {T F : B}
    (hTF : Θ.IsOrthogonal T F) (h : T ⟶ F) : Nonempty (Θ.hom h) := (hTF h).1
lemma IsOrthogonal.subsingleton {Θ : NullhomotopyStructure.{w} B} {T F : B}
    (hTF : Θ.IsOrthogonal T F) (h : T ⟶ F) : Subsingleton (Θ.hom h) := (hTF h).2
/-- Choose the unique nullhomotopy on `h : T ⟶ F` when `Θ.IsOrthogonal T F`. -/
@[expose, instance_reducible]
noncomputable def IsOrthogonal.unique {Θ : NullhomotopyStructure.{w} B} {T F : B}
    (hTF : Θ.IsOrthogonal T F) (h : T ⟶ F) : Unique (Θ.hom h) :=
  @Unique.mk' _ ⟨Classical.choice (hTF.nonempty h)⟩ (hTF.subsingleton h)
/-- Establish `Θ.IsOrthogonal T F` from pointwise `Unique` witnesses. -/
lemma isOrthogonal_of_unique {Θ : NullhomotopyStructure.{w} B} {T F : B}
    (h : ∀ f : T ⟶ F, Unique (Θ.hom f)) : Θ.IsOrthogonal T F :=
  fun f ↦ ⟨⟨(h f).default⟩, inferInstance⟩

private lemma heq_congr' (Θ : NullhomotopyStructure.{w} B) {X Y : B} {g₁ g₂ : X ⟶ Y}
    (h : g₁ = g₂) (φ : Θ.hom g₁) : HEq (Θ.congr h φ) φ := by subst h; rfl
private lemma whisker_congr_lr (Θ : NullhomotopyStructure.{w} B) {W X Y Z : B}
    {f₁ f₂ : W ⟶ X} (hf : f₁ = f₂) {g : X ⟶ Y} (φ : Θ.hom g)
    {h₁ h₂ : Y ⟶ Z} (hh : h₁ = h₂) :
    Θ.whisker f₁ φ h₁ = Θ.congr (by rw [hf, hh]) (Θ.whisker f₂ φ h₂) := by
  subst hf hh; rfl

private def whiskerIsoEquiv (Θ : NullhomotopyStructure.{w} B) {T T' F F' : B} (eT : T' ≅ T)
    (eF : F ≅ F') (h' : T' ⟶ F') : Θ.hom (eT.inv ≫ h' ≫ eF.inv) ≃ Θ.hom h' where
  toFun φ := Θ.congr (by simp) (Θ.whisker eT.hom φ eF.hom)
  invFun ψ := Θ.whisker eT.inv ψ eF.inv
  left_inv φ := eq_of_heq <| by
    dsimp only; rw [Θ.whisker_congr]
    exact (heq_congr' Θ _ _).trans <| (Θ.whisker_comp eT.inv eT.hom φ eF.hom eF.inv).symm.trans
      <| (heq_of_eq (whisker_congr_lr Θ eT.inv_hom_id φ eF.hom_inv_id)).trans <|
        (heq_congr' Θ _ _).trans (Θ.whisker_id φ)
  right_inv ψ := eq_of_heq <| (heq_congr' Θ _ _).trans <|
    (Θ.whisker_comp eT.hom eT.inv ψ eF.inv eF.hom).symm.trans <|
      (heq_of_eq (whisker_congr_lr Θ eT.hom_inv_id ψ eF.inv_hom_id)).trans <|
        (heq_congr' Θ _ _).trans (Θ.whisker_id ψ)

/-- `Θ.IsOrthogonal` is invariant under object isomorphisms in both arguments. -/
theorem isOrthogonal_iff_of_iso_obj (Θ : NullhomotopyStructure.{w} B) {T T' F F' : B}
    (eT : T ≅ T') (eF : F ≅ F') : Θ.IsOrthogonal T F ↔ Θ.IsOrthogonal T' F' :=
  ⟨fun hTF h' ↦ let e := whiskerIsoEquiv Θ eT.symm eF h'
      ⟨(hTF _).1.map e, ⟨fun _ _ ↦ e.symm.injective ((hTF _).2.elim _ _)⟩⟩,
   fun hTF' h ↦ let e := whiskerIsoEquiv Θ eT eF.symm h
      ⟨(hTF' _).1.map e, ⟨fun _ _ ↦ e.symm.injective ((hTF' _).2.elim _ _)⟩⟩⟩
/-- `IsOrthogonal` is invariant under isomorphisms of nullhomotopy structures. -/
theorem isOrthogonal_iff_of_iso {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ') (T F : B) :
    Θ.IsOrthogonal T F ↔ Θ'.IsOrthogonal T F :=
  ⟨fun h h' ↦ ⟨(h h').1.map (e.hom.app h'), ⟨fun a b ↦ by
      simpa using congrArg (e.hom.app h') ((h h').2.elim (e.inv.app h' a) (e.inv.app h' b))⟩⟩,
   fun h h' ↦ ⟨(h h').1.map (e.inv.app h'), ⟨fun a b ↦ by
      simpa using congrArg (e.inv.app h') ((h h').2.elim (e.hom.app h' a) (e.hom.app h' b))⟩⟩⟩
/-- Any object `Θ`-orthogonal to itself is `Θ`-trivial. -/
lemma IsOrthogonal.trivialObj_self {Θ : NullhomotopyStructure.{w} B} {X : B}
    (h : Θ.IsOrthogonal X X) : Θ.trivialObj X := h.nonempty (𝟙 X)
end TrivialAndOrthogonal

section Op
universe w v u
variable {B : Type u} [Category.{v} B]

/-- The opposite nullhomotopy structure `Θ.op` on `Bᵒᵖ`. -/
@[expose, implicit_reducible]
def op (Θ : NullhomotopyStructure.{w} B) : NullhomotopyStructure.{w} Bᵒᵖ where
  hom g := Θ.hom g.unop
  whisker f φ h := Θ.congr (by simp) (Θ.whisker h.unop φ f.unop)
  whisker_id φ := ((Θ.congr_eq_iff_heq _).1 rfl).symm.trans (Θ.whisker_id φ)
  whisker_comp f' f φ h h' := by
    refine ((Θ.congr_eq_iff_heq _).1 rfl).symm.trans
      ((Θ.whisker_comp h'.unop h.unop φ f.unop f'.unop).trans ?_)
    conv_rhs => rw [Θ.whisker_congr]
    exact ((Θ.congr_eq_iff_heq _).1 rfl).trans ((Θ.congr_eq_iff_heq _).1 rfl)
@[simp] lemma op_congr (Θ : NullhomotopyStructure.{w} B) {X Y : Bᵒᵖ} {g₁ g₂ : X ⟶ Y}
    (h : g₁ = g₂) (φ : Θ.op.hom g₁) :
    Θ.op.congr h φ = Θ.congr (congrArg Quiver.Hom.unop h) φ := by subst h; rfl
@[simp] lemma op_whiskerLeft (Θ : NullhomotopyStructure.{w} B) {W X Y : Bᵒᵖ} {g : X ⟶ Y}
    (f : W ⟶ X) (φ : Θ.op.hom g) :
    Θ.op.whiskerLeft f φ = Θ.whiskerRight (φ : Θ.hom g.unop) f.unop := by
  refine eq_of_heq ((heq_congr' Θ.op _ _).trans ((heq_congr' Θ _ _).trans ?_))
  rw [unop_id]; exact (heq_congr' Θ _ _).symm
@[simp] lemma op_whiskerRight (Θ : NullhomotopyStructure.{w} B) {X Y Z : Bᵒᵖ} {g : X ⟶ Y}
    (φ : Θ.op.hom g) (h : Y ⟶ Z) :
    Θ.op.whiskerRight φ h = Θ.whiskerLeft h.unop (φ : Θ.hom g.unop) := by
  refine eq_of_heq ((heq_congr' Θ.op _ _).trans ((heq_congr' Θ _ _).trans ?_))
  rw [unop_id]; exact (heq_congr' Θ _ _).symm
/-- Opposite isomorphism `Θ.op ≅ Θ'.op` induced by `e : Θ ≅ Θ'`. -/
@[expose] def opIso {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ') : Θ.op ≅ Θ'.op where
  hom := { app g φ := e.hom.app g.unop φ, map_whisker f φ h := by simp [op] }
  inv := { app g ψ := e.inv.app g.unop ψ, map_whisker f ψ h := by simp [op] }
  hom_inv_id := by ext _ _ g φ; exact iso_inv_hom_app e g.unop φ
  inv_hom_id := by ext _ _ g ψ; exact iso_hom_inv_app e g.unop ψ
@[simp] lemma opIso_hom_app {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ') {X Y : Bᵒᵖ}
    (g : X ⟶ Y) (φ : Θ.op.hom g) : (opIso e).hom.app g φ = e.hom.app g.unop φ := rfl
lemma isDiscrete_op_iff (Θ : NullhomotopyStructure.{w} B) : Θ.op.IsDiscrete ↔ Θ.IsDiscrete :=
  ⟨fun h _ _ g ↦ h g.op, fun h _ _ g ↦ h g.unop⟩
lemma isOrthogonal_op_iff (Θ : NullhomotopyStructure.{w} B) (T F : Bᵒᵖ) :
    Θ.op.IsOrthogonal T F ↔ Θ.IsOrthogonal F.unop T.unop :=
  ⟨fun h k ↦ h k.op, fun h k ↦ h k.unop⟩
instance isClosedIdeal_op {Z : MorphismProperty B} [MorphismProperty.IsClosedIdeal Z] :
    MorphismProperty.IsClosedIdeal Z.op where
  toIsIdeal :=
    { precomp := fun {_ _ _} {_} f hg ↦ MorphismProperty.IsIdeal.postcomp (Z := Z) hg f.unop
      postcomp := fun {_ _ _} {_} hg h ↦ MorphismProperty.IsIdeal.precomp (Z := Z) h.unop hg }
  le_idealOf_trivialObj _ _ g hg :=
    have ⟨Q, hQ, i, p, heq⟩ := (CategoryTheory.ObjectProperty.factorsThrough_iff _ _).1
      ((MorphismProperty.IsClosedIdeal.mem_iff_factorsThrough_trivialObj Z g.unop).1 hg)
    (CategoryTheory.ObjectProperty.factorsThrough_iff _ g).2
      ⟨Opposite.op Q, hQ, p.op, i.op, Quiver.Hom.unop_inj heq⟩
instance isClosedIdeal_associatedIdeal_op (Θ : NullhomotopyStructure.{w} B)
    [MorphismProperty.IsClosedIdeal Θ.associatedIdeal] :
    MorphismProperty.IsClosedIdeal Θ.op.associatedIdeal :=
  inferInstanceAs (MorphismProperty.IsClosedIdeal Θ.associatedIdeal.op)
end Op

/-! ## Homotopy kernels and homotopy cokernels -/

section KernelCokernelDefs
universe w v u
variable {B : Type u} [Category.{v} B]

/-- `(N, n, ν)` is a `Θ`-homotopy kernel of `g : X ⟶ Y` if every `f : W ⟶ X` with
`φ : Θ.hom (f ≫ g)` factors uniquely through `n` compatibly with `ν` via left whiskering. -/
@[expose] def IsHomotopyKernel (Θ : NullhomotopyStructure.{w} B) {N X Y : B} (n : N ⟶ X)
    (g : X ⟶ Y) (ν : Θ.hom (n ≫ g)) : Prop :=
  ∀ ⦃W : B⦄ (f : W ⟶ X) (φ : Θ.hom (f ≫ g)),
    ∃! f' : W ⟶ N, f' ≫ n = f ∧ HEq (Θ.whiskerLeft f' ν) φ
lemma isHomotopyKernel_def (Θ : NullhomotopyStructure.{w} B) {N X Y : B} (n : N ⟶ X)
    (g : X ⟶ Y) (ν : Θ.hom (n ≫ g)) :
    Θ.IsHomotopyKernel n g ν = ∀ ⦃W : B⦄ (f : W ⟶ X) (φ : Θ.hom (f ≫ g)),
      ∃! f' : W ⟶ N, f' ≫ n = f ∧ HEq (Θ.whiskerLeft f' ν) φ := rfl
@[grind =] lemma isHomotopyKernel_iff (Θ : NullhomotopyStructure.{w} B) {N X Y : B}
    (n : N ⟶ X) (g : X ⟶ Y) (ν : Θ.hom (n ≫ g)) :
    Θ.IsHomotopyKernel n g ν ↔ ∀ ⦃W : B⦄ (f : W ⟶ X) (φ : Θ.hom (f ≫ g)),
      ∃! f' : W ⟶ N, f' ≫ n = f ∧ HEq (Θ.whiskerLeft f' ν) φ := Iff.rfl

/-- A `Θ`-homotopy kernel `(N, n, ν)` of `g` is strong if compatible nullhomotopies on `f ≫ n`
lift uniquely along `n` to nullhomotopies on `f`. -/
@[expose] def IsStrongHomotopyKernel (Θ : NullhomotopyStructure.{w} B) {N X Y : B}
    (n : N ⟶ X) (g : X ⟶ Y) (ν : Θ.hom (n ≫ g)) : Prop :=
  Θ.IsHomotopyKernel n g ν ∧ ∀ ⦃W : B⦄ (f : W ⟶ N) (φ : Θ.hom (f ≫ n)),
    HEq (Θ.whiskerRight φ g) (Θ.whiskerLeft f ν) →
      ∃! φ' : Θ.hom f, Θ.whiskerRight φ' n = φ
lemma isStrongHomotopyKernel_def (Θ : NullhomotopyStructure.{w} B) {N X Y : B} (n : N ⟶ X)
    (g : X ⟶ Y) (ν : Θ.hom (n ≫ g)) :
    Θ.IsStrongHomotopyKernel n g ν = (Θ.IsHomotopyKernel n g ν ∧ ∀ ⦃W : B⦄ (f : W ⟶ N)
      (φ : Θ.hom (f ≫ n)), HEq (Θ.whiskerRight φ g) (Θ.whiskerLeft f ν) →
        ∃! φ' : Θ.hom f, Θ.whiskerRight φ' n = φ) := rfl
@[grind =] lemma isStrongHomotopyKernel_iff (Θ : NullhomotopyStructure.{w} B) {N X Y : B}
    (n : N ⟶ X) (g : X ⟶ Y) (ν : Θ.hom (n ≫ g)) :
    Θ.IsStrongHomotopyKernel n g ν ↔ (Θ.IsHomotopyKernel n g ν ∧ ∀ ⦃W : B⦄ (f : W ⟶ N)
      (φ : Θ.hom (f ≫ n)), HEq (Θ.whiskerRight φ g) (Θ.whiskerLeft f ν) →
        ∃! φ' : Θ.hom f, Θ.whiskerRight φ' n = φ) := Iff.rfl

/-- `(Q, q, θ)` is a `Θ`-homotopy cokernel of `g : X ⟶ Y` if every `h : Y ⟶ Z` with
`ψ : Θ.hom (g ≫ h)` factors uniquely through `q` in a way compatible with `θ`. -/
@[expose] def IsHomotopyCokernel (Θ : NullhomotopyStructure.{w} B) {X Y Q : B} (g : X ⟶ Y)
    (q : Y ⟶ Q) (θ : Θ.hom (g ≫ q)) : Prop :=
  ∀ ⦃Z : B⦄ (h : Y ⟶ Z) (ψ : Θ.hom (g ≫ h)),
    ∃! h' : Q ⟶ Z, q ≫ h' = h ∧ HEq (Θ.whiskerRight θ h') ψ
lemma isHomotopyCokernel_def (Θ : NullhomotopyStructure.{w} B) {X Y Q : B} (g : X ⟶ Y)
    (q : Y ⟶ Q) (θ : Θ.hom (g ≫ q)) :
    Θ.IsHomotopyCokernel g q θ = ∀ ⦃Z : B⦄ (h : Y ⟶ Z) (ψ : Θ.hom (g ≫ h)),
      ∃! h' : Q ⟶ Z, q ≫ h' = h ∧ HEq (Θ.whiskerRight θ h') ψ := rfl
@[grind =] lemma isHomotopyCokernel_iff (Θ : NullhomotopyStructure.{w} B) {X Y Q : B}
    (g : X ⟶ Y) (q : Y ⟶ Q) (θ : Θ.hom (g ≫ q)) :
    Θ.IsHomotopyCokernel g q θ ↔ ∀ ⦃Z : B⦄ (h : Y ⟶ Z) (ψ : Θ.hom (g ≫ h)),
      ∃! h' : Q ⟶ Z, q ≫ h' = h ∧ HEq (Θ.whiskerRight θ h') ψ := Iff.rfl

/-- A `Θ`-homotopy cokernel `(Q, q, θ)` of `g` is strong if compatible nullhomotopies on `q ≫ h`
lift uniquely along `q` to nullhomotopies on `h`. -/
@[expose] def IsStrongHomotopyCokernel (Θ : NullhomotopyStructure.{w} B) {X Y Q : B}
    (g : X ⟶ Y) (q : Y ⟶ Q) (θ : Θ.hom (g ≫ q)) : Prop :=
  Θ.IsHomotopyCokernel g q θ ∧ ∀ ⦃Z : B⦄ (h : Q ⟶ Z) (ψ : Θ.hom (q ≫ h)),
    HEq (Θ.whiskerLeft g ψ) (Θ.whiskerRight θ h) →
      ∃! ψ' : Θ.hom h, Θ.whiskerLeft q ψ' = ψ
lemma isStrongHomotopyCokernel_def (Θ : NullhomotopyStructure.{w} B) {X Y Q : B} (g : X ⟶ Y)
    (q : Y ⟶ Q) (θ : Θ.hom (g ≫ q)) :
    Θ.IsStrongHomotopyCokernel g q θ = (Θ.IsHomotopyCokernel g q θ ∧ ∀ ⦃Z : B⦄ (h : Q ⟶ Z)
      (ψ : Θ.hom (q ≫ h)), HEq (Θ.whiskerLeft g ψ) (Θ.whiskerRight θ h) →
        ∃! ψ' : Θ.hom h, Θ.whiskerLeft q ψ' = ψ) := rfl
@[grind =] lemma isStrongHomotopyCokernel_iff (Θ : NullhomotopyStructure.{w} B) {X Y Q : B}
    (g : X ⟶ Y) (q : Y ⟶ Q) (θ : Θ.hom (g ≫ q)) :
    Θ.IsStrongHomotopyCokernel g q θ ↔ (Θ.IsHomotopyCokernel g q θ ∧ ∀ ⦃Z : B⦄ (h : Q ⟶ Z)
      (ψ : Θ.hom (q ≫ h)), HEq (Θ.whiskerLeft g ψ) (Θ.whiskerRight θ h) →
        ∃! ψ' : Θ.hom h, Θ.whiskerLeft q ψ' = ψ) := Iff.rfl

private lemma heq_wL (Θ : NullhomotopyStructure.{w} B) {W X Y : B} {f₁ f₂ : W ⟶ X}
    {g₁ g₂ : X ⟶ Y} {φ₁ : Θ.hom g₁} {φ₂ : Θ.hom g₂} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (hφ : HEq φ₁ φ₂) : HEq (Θ.whiskerLeft f₁ φ₁) (Θ.whiskerLeft f₂ φ₂) := by
  subst hf hg; cases eq_of_heq hφ; rfl
private lemma heq_wR (Θ : NullhomotopyStructure.{w} B) {X Y Z : B} {g₁ g₂ : X ⟶ Y}
    {h₁ h₂ : Y ⟶ Z} {φ₁ : Θ.hom g₁} {φ₂ : Θ.hom g₂} (hg : g₁ = g₂) (hφ : HEq φ₁ φ₂)
    (hh : h₁ = h₂) : HEq (Θ.whiskerRight φ₁ h₁) (Θ.whiskerRight φ₂ h₂) := by
  subst hg hh; cases eq_of_heq hφ; rfl
private lemma heq_wL_id (Θ : NullhomotopyStructure.{w} B) {X Y : B} {g : X ⟶ Y}
    (φ : Θ.hom g) : HEq (Θ.whiskerLeft (𝟙 X) φ) φ :=
  (heq_congr' Θ (Category.id_comp g) _).symm.trans (by simp)
private lemma heq_wR_id (Θ : NullhomotopyStructure.{w} B) {X Y : B} {g : X ⟶ Y}
    (φ : Θ.hom g) : HEq (Θ.whiskerRight φ (𝟙 Y)) φ :=
  (heq_congr' Θ (Category.comp_id g) _).symm.trans (by simp)
private lemma heq_wL_comp (Θ : NullhomotopyStructure.{w} B) {V W X Y : B} {g : X ⟶ Y}
    (f' : V ⟶ W) (f : W ⟶ X) (φ : Θ.hom g) :
    HEq (Θ.whiskerLeft (f' ≫ f) φ) (Θ.whiskerLeft f' (Θ.whiskerLeft f φ)) :=
  (heq_congr' Θ (Category.assoc f' f g) _).symm.trans (by simp)
private lemma heq_wR_comp (Θ : NullhomotopyStructure.{w} B) {X Y Z V : B} {g : X ⟶ Y}
    (φ : Θ.hom g) (h : Y ⟶ Z) (h' : Z ⟶ V) :
    HEq (Θ.whiskerRight φ (h ≫ h')) (Θ.whiskerRight (Θ.whiskerRight φ h) h') :=
  (heq_congr' Θ (Category.assoc g h h').symm _).symm.trans (by simp)
private lemma heq_wR_wL (Θ : NullhomotopyStructure.{w} B) {W X Y Z : B} {g : X ⟶ Y}
    (f : W ⟶ X) (φ : Θ.hom g) (h : Y ⟶ Z) :
    HEq (Θ.whiskerRight (Θ.whiskerLeft f φ) h) (Θ.whiskerLeft f (Θ.whiskerRight φ h)) :=
  (heq_congr' Θ (Category.assoc f g h) _).symm.trans (by simp)
private lemma heq_wR_iso_cancel (Θ : NullhomotopyStructure.{w} B) {X Y Z : B} {g : X ⟶ Y}
    (φ : Θ.hom g) {h : Y ⟶ Z} {k : Z ⟶ Y} (hk : h ≫ k = 𝟙 Y) :
    HEq (Θ.whiskerRight (Θ.whiskerRight φ h) k) φ :=
  (heq_wR_comp Θ φ h k).symm.trans <| (heq_wR Θ rfl HEq.rfl hk).trans (heq_wR_id Θ φ)
private lemma heq_iso_comp (Θ : NullhomotopyStructure.{w} B) {N' N X Y : B} (e : N' ≅ N)
    {n : N ⟶ X} {g : X ⟶ Y} (ν : Θ.hom (n ≫ g)) :
    HEq (Θ.congr (Category.assoc e.symm.hom (e.hom ≫ n) g).symm
      (Θ.whiskerLeft e.symm.hom (Θ.congr (Category.assoc e.hom n g).symm
        (Θ.whiskerLeft e.hom ν)))) ν :=
  (heq_congr' Θ _ _).trans <| (heq_wL Θ rfl (Category.assoc e.hom n g) (heq_congr' Θ _ _)).trans
    <| (heq_wL_comp Θ e.symm.hom e.hom ν).symm.trans <|
      (heq_wL Θ (by simp : e.symm.hom ≫ e.hom = 𝟙 N) rfl HEq.rfl).trans (heq_wL_id Θ ν)
private lemma heq_comp_iso (Θ : NullhomotopyStructure.{w} B) {N X Y Y' : B} (e : Y ≅ Y')
    {n : N ⟶ X} {g : X ⟶ Y} (ν : Θ.hom (n ≫ g)) :
    HEq (Θ.congr (Category.assoc n (g ≫ e.hom) e.symm.hom)
      (Θ.whiskerRight (Θ.congr (Category.assoc n g e.hom) (Θ.whiskerRight ν e.hom))
        e.symm.hom)) ν :=
  (heq_congr' Θ _ _).trans <| (heq_wR Θ (Category.assoc n g e.hom).symm (heq_congr' Θ _ _)
    rfl).trans (heq_wR_iso_cancel Θ ν e.hom_inv_id)

/-- Opposite-category duality between `IsHomotopyKernel` on `Θ.op` and `IsHomotopyCokernel`. -/
theorem isHomotopyKernel_op_iff (Θ : NullhomotopyStructure.{w} B) {X Y Q : B} (g : X ⟶ Y)
    (q : Y ⟶ Q) (θ : Θ.hom (g ≫ q)) :
    Θ.op.IsHomotopyKernel q.op g.op θ ↔ Θ.IsHomotopyCokernel g q θ := by
  refine ⟨fun h Z k ψ ↦ ?_, fun h Z k ψ ↦ ?_⟩
  · obtain ⟨u, ⟨hu, hψ⟩, huq⟩ := h k.op ψ; simp only [op_whiskerLeft] at hψ
    exact ⟨u.unop, ⟨Quiver.Hom.op_inj hu, hψ⟩, fun v ⟨hv, hvψ⟩ ↦ Quiver.Hom.op_inj
      (huq v.op ⟨Quiver.Hom.unop_inj hv, by simp only [op_whiskerLeft]; exact hvψ⟩)⟩
  · obtain ⟨u, ⟨hu, hψ⟩, huq⟩ := h k.unop ψ
    exact ⟨u.op, ⟨Quiver.Hom.unop_inj hu, by simp only [op_whiskerLeft]; exact hψ⟩,
      fun v ⟨hv, hvψ⟩ ↦ Quiver.Hom.unop_inj
        (huq v.unop ⟨Quiver.Hom.op_inj hv, by simpa only [op_whiskerLeft] using hvψ⟩)⟩

/-- Opposite-category duality between `IsStrongHomotopyKernel` and `IsStrongHomotopyCokernel`. -/
theorem isStrongHomotopyKernel_op_iff (Θ : NullhomotopyStructure.{w} B) {X Y Q : B} (g : X ⟶ Y)
    (q : Y ⟶ Q) (θ : Θ.hom (g ≫ q)) :
    Θ.op.IsStrongHomotopyKernel q.op g.op θ ↔ Θ.IsStrongHomotopyCokernel g q θ := by
  rw [isStrongHomotopyKernel_iff, isStrongHomotopyCokernel_iff, isHomotopyKernel_op_iff]
  refine and_congr_right fun _ ↦ ⟨fun h Z k ψ e ↦ ?_, fun h Z k ψ e ↦ ?_⟩
  · obtain ⟨u, hu, huq⟩ := h k.op ψ (by simpa [op_whiskerRight, op_whiskerLeft] using e)
    exact ⟨u, by simpa [op_whiskerRight] using hu, fun v hv ↦ huq v (by simpa using hv)⟩
  · obtain ⟨u, hu, huq⟩ := h k.unop ψ (by simpa [op_whiskerRight, op_whiskerLeft] using e)
    exact ⟨u, by simpa [op_whiskerRight] using hu, fun v hv ↦ huq v (by simpa using hv)⟩
end KernelCokernelDefs

namespace IsHomotopyKernel
universe w v u
variable {B : Type u} [Category.{v} B] {Θ Θ' : NullhomotopyStructure.{w} B}
variable {N N₁ N₂ X Y : B} {n : N ⟶ X} {n₁ : N₁ ⟶ X} {n₂ : N₂ ⟶ X} {g : X ⟶ Y}
variable {ν : Θ.hom (n ≫ g)} {ν₁ : Θ.hom (n₁ ≫ g)} {ν₂ : Θ.hom (n₂ ≫ g)}

lemma existsUnique_lift (hn : Θ.IsHomotopyKernel n g ν) {W : B} (f : W ⟶ X)
    (φ : Θ.hom (f ≫ g)) :
    ∃! f' : W ⟶ N, f' ≫ n = f ∧ HEq (Θ.whiskerLeft f' ν) φ := hn f φ
/-- The unique mediating morphism into a `Θ`-homotopy kernel. -/
@[expose] noncomputable def lift (hn : Θ.IsHomotopyKernel n g ν) {W : B} (f : W ⟶ X)
    (φ : Θ.hom (f ≫ g)) : W ⟶ N := (hn.existsUnique_lift f φ).choose
@[reassoc (attr := simp)] lemma lift_comp (hn : Θ.IsHomotopyKernel n g ν) {W : B} (f : W ⟶ X)
    (φ : Θ.hom (f ≫ g)) : hn.lift f φ ≫ n = f := (hn.existsUnique_lift f φ).choose_spec.1.1
lemma heq_whiskerLeft_lift (hn : Θ.IsHomotopyKernel n g ν) {W : B} (f : W ⟶ X)
    (φ : Θ.hom (f ≫ g)) : HEq (Θ.whiskerLeft (hn.lift f φ) ν) φ :=
  (hn.existsUnique_lift f φ).choose_spec.1.2
lemma congr_whiskerLeft_lift (hn : Θ.IsHomotopyKernel n g ν) {W : B} (f : W ⟶ X)
    (φ : Θ.hom (f ≫ g)) (e : hn.lift f φ ≫ n ≫ g = f ≫ g := by simp) :
    Θ.congr e (Θ.whiskerLeft (hn.lift f φ) ν) = φ :=
  (Θ.congr_eq_iff_heq e).2 (hn.heq_whiskerLeft_lift f φ)
lemma eq_lift (hn : Θ.IsHomotopyKernel n g ν) {W : B} {f : W ⟶ X} {φ : Θ.hom (f ≫ g)}
    {f' : W ⟶ N} (hf' : f' ≫ n = f) (hφ : HEq (Θ.whiskerLeft f' ν) φ) : f' = hn.lift f φ :=
  (hn.existsUnique_lift f φ).choose_spec.2 f' ⟨hf', hφ⟩

/-- Joint cancellation for morphisms into a `Θ`-homotopy kernel. -/
lemma hom_ext (hn : Θ.IsHomotopyKernel n g ν) {W : B} {h₁ h₂ : W ⟶ N}
    (hn' : h₁ ≫ n = h₂ ≫ n)
    (hν : HEq (Θ.whiskerLeft h₁ ν) (Θ.whiskerLeft h₂ ν)) : h₁ = h₂ :=
  let φ := Θ.congr (Category.assoc h₁ n g).symm (Θ.whiskerLeft h₁ ν)
  (hn.eq_lift (f := h₁ ≫ n) (φ := φ) rfl (heq_congr' Θ _ _).symm).trans
    (hn.eq_lift hn'.symm (hν.symm.trans (heq_congr' Θ _ _).symm)).symm
lemma hom_ext_congr (hn : Θ.IsHomotopyKernel n g ν) {W : B} {h₁ h₂ : W ⟶ N}
    (hn' : h₁ ≫ n = h₂ ≫ n)
    (hν : Θ.congr (by rw [← Category.assoc, hn', Category.assoc]) (Θ.whiskerLeft h₁ ν) =
      Θ.whiskerLeft h₂ ν) : h₁ = h₂ := hn.hom_ext hn' ((Θ.congr_eq_iff_heq _).1 hν)
/-- Every `Θ`-homotopy kernel leg for a discrete `Θ` is a monomorphism. -/
theorem mono_of_isDiscrete (hn : Θ.IsHomotopyKernel n g ν) (hΘ : Θ.IsDiscrete) : Mono n :=
  ⟨fun _ _ e ↦ hn.hom_ext_congr e ((hΘ _).elim _ _)⟩

/-- Essential uniqueness isomorphism `N₁ ≅ N₂` between two `Θ`-homotopy kernels of `g`. -/
@[expose] noncomputable def uniqueIso (hn₁ : Θ.IsHomotopyKernel n₁ g ν₁)
    (hn₂ : Θ.IsHomotopyKernel n₂ g ν₂) : N₁ ≅ N₂ where
  hom := hn₂.lift n₁ ν₁
  inv := hn₁.lift n₂ ν₂
  hom_inv_id := hn₁.hom_ext (by simp) <| by
    have h := Θ.congr_whiskerLeft_congr_whiskerLeft (k := n₂ ≫ g) (l := n₁ ≫ g)
      (hn₂.lift n₁ ν₁) (hn₁.lift n₂ ν₂) (by simp) (by simp) ν₁
    rw [hn₁.congr_whiskerLeft_lift, hn₂.congr_whiskerLeft_lift] at h
    exact ((Θ.congr_eq_iff_heq _).1 h.symm).trans (heq_wL_id Θ ν₁).symm
  inv_hom_id := hn₂.hom_ext (by simp) <| by
    have h := Θ.congr_whiskerLeft_congr_whiskerLeft (k := n₁ ≫ g) (l := n₂ ≫ g)
      (hn₁.lift n₂ ν₂) (hn₂.lift n₁ ν₁) (by simp) (by simp) ν₂
    rw [hn₂.congr_whiskerLeft_lift, hn₁.congr_whiskerLeft_lift] at h
    exact ((Θ.congr_eq_iff_heq _).1 h.symm).trans (heq_wL_id Θ ν₂).symm
@[reassoc (attr := simp)] lemma uniqueIso_hom_comp (hn₁ : Θ.IsHomotopyKernel n₁ g ν₁)
    (hn₂ : Θ.IsHomotopyKernel n₂ g ν₂) : (hn₁.uniqueIso hn₂).hom ≫ n₂ = n₁ :=
  hn₂.lift_comp n₁ ν₁
@[reassoc (attr := simp)] lemma uniqueIso_inv_comp (hn₁ : Θ.IsHomotopyKernel n₁ g ν₁)
    (hn₂ : Θ.IsHomotopyKernel n₂ g ν₂) : (hn₁.uniqueIso hn₂).inv ≫ n₁ = n₂ :=
  hn₁.lift_comp n₂ ν₂
lemma heq_whiskerLeft_uniqueIso_hom (hn₁ : Θ.IsHomotopyKernel n₁ g ν₁)
    (hn₂ : Θ.IsHomotopyKernel n₂ g ν₂) :
    HEq (Θ.whiskerLeft (hn₁.uniqueIso hn₂).hom ν₂) ν₁ := hn₂.heq_whiskerLeft_lift n₁ ν₁
lemma heq_whiskerLeft_uniqueIso_inv (hn₁ : Θ.IsHomotopyKernel n₁ g ν₁)
    (hn₂ : Θ.IsHomotopyKernel n₂ g ν₂) :
    HEq (Θ.whiskerLeft (hn₁.uniqueIso hn₂).inv ν₁) ν₂ := hn₁.heq_whiskerLeft_lift n₂ ν₂
lemma eq_uniqueIso_hom (hn₁ : Θ.IsHomotopyKernel n₁ g ν₁)
    (hn₂ : Θ.IsHomotopyKernel n₂ g ν₂) {u : N₁ ⟶ N₂} (hu : u ≫ n₂ = n₁)
    (hν : HEq (Θ.whiskerLeft u ν₂) ν₁) : u = (hn₁.uniqueIso hn₂).hom := hn₂.eq_lift hu hν

private lemma congr_eq {n₁ n₂ : N ⟶ X} {g₁ g₂ : X ⟶ Y} {ν₁ : Θ.hom (n₁ ≫ g₁)}
    (hk : Θ.IsHomotopyKernel n₁ g₁ ν₁) (hn : n₁ = n₂) (hg : g₁ = g₂)
    {ν₂ : Θ.hom (n₂ ≫ g₂)} (hν : HEq ν₁ ν₂) :
    Θ.IsHomotopyKernel n₂ g₂ ν₂ := by subst hn hg; cases eq_of_heq hν; exact hk

/-- Transport `IsHomotopyKernel` along an isomorphism of nullhomotopy structures. -/
theorem of_iso (e : Θ ≅ Θ') (hn : Θ.IsHomotopyKernel n g ν) :
    Θ'.IsHomotopyKernel n g (e.hom.app (n ≫ g) ν) := fun W f φ ↦ by
  refine ⟨hn.lift f (e.inv.app (f ≫ g) φ), ⟨hn.lift_comp f _, (Θ'.congr_eq_iff_heq (by simp)).1 ?_⟩,
    fun f' ⟨hf', hφ'⟩ ↦ hn.eq_lift hf' <|
      (Θ.congr_eq_iff_heq (by rw [← Category.assoc, hf'])).1 ?_⟩
  · simpa [Hom.map_congr, Hom.map_whiskerLeft] using
      congrArg (e.hom.app (f ≫ g)) (hn.congr_whiskerLeft_lift f (e.inv.app _ φ))
  · have h1 := congrArg (e.inv.app (f ≫ g))
      ((Θ'.congr_eq_iff_heq (by rw [← Category.assoc, hf'])).2 hφ')
    rwa [Hom.map_congr, Hom.map_whiskerLeft, iso_inv_hom_app] at h1

/-- Precomposing the kernel leg with an isomorphism preserves `IsHomotopyKernel`. -/
theorem of_iso_left {N' : B} (e : N' ≅ N) (hn : Θ.IsHomotopyKernel n g ν) :
    Θ.IsHomotopyKernel (e.hom ≫ n) g
      (Θ.congr (Category.assoc e.hom n g).symm (Θ.whiskerLeft e.hom ν)) := fun W f φ ↦
  ⟨hn.lift f φ ≫ e.inv, ⟨by simp,
    (heq_wL Θ rfl (Category.assoc e.hom n g) (heq_congr' Θ _ _)).trans <|
      (heq_wL_comp Θ _ e.hom ν).symm.trans <|
        (heq_wL Θ (by simp) rfl HEq.rfl).trans (hn.heq_whiskerLeft_lift f φ)⟩,
   fun f' ⟨hf', hφ'⟩ ↦ by
    rw [e.eq_comp_inv]
    exact hn.eq_lift (by simpa using hf') <| (heq_wL_comp Θ f' e.hom ν).trans <|
      (heq_wL Θ rfl (Category.assoc e.hom n g).symm (heq_congr' Θ _ _).symm).trans hφ'⟩
theorem iso_comp_iff {N' : B} (e : N' ≅ N) :
    Θ.IsHomotopyKernel (e.hom ≫ n) g
        (Θ.congr (Category.assoc e.hom n g).symm (Θ.whiskerLeft e.hom ν)) ↔
      Θ.IsHomotopyKernel n g ν :=
  ⟨fun h ↦ (h.of_iso_left e.symm).congr_eq (by simp) rfl (heq_iso_comp Θ e ν), of_iso_left e⟩

/-- Postcomposing the target morphism with an isomorphism preserves `IsHomotopyKernel`. -/
theorem of_iso_right {Y' : B} (e : Y ≅ Y') (hn : Θ.IsHomotopyKernel n g ν) :
    Θ.IsHomotopyKernel n (g ≫ e.hom)
      (Θ.congr (Category.assoc n g e.hom) (Θ.whiskerRight ν e.hom)) := fun W f φ ↦ by
  let ψ : Θ.hom (f ≫ g) := Θ.congr (by simp) (Θ.whiskerRight φ e.inv)
  have hL : ∀ f' : W ⟶ N, HEq (Θ.whiskerLeft f' (Θ.congr (Category.assoc n g e.hom)
      (Θ.whiskerRight ν e.hom))) (Θ.whiskerRight (Θ.whiskerLeft f' ν) e.hom) := fun f' ↦
    (heq_wL Θ rfl (Category.assoc n g e.hom).symm (heq_congr' Θ _ _)).trans
      (heq_wR_wL Θ f' ν e.hom).symm
  refine ⟨hn.lift f ψ, ⟨hn.lift_comp f ψ, (hL _).trans <| (heq_wR Θ
      (by rw [← Category.assoc, hn.lift_comp]; simp) ((hn.heq_whiskerLeft_lift f ψ).trans
        (heq_congr' Θ (by simp) _)) rfl).trans (heq_wR_iso_cancel Θ φ e.inv_hom_id)⟩,
    fun f' ⟨hf', hφ'⟩ ↦ hn.eq_lift hf' <| (heq_wR_iso_cancel Θ _ e.hom_inv_id).symm.trans <|
      (heq_wR Θ (by rw [← Category.assoc, hf', Category.assoc])
        ((hL f').symm.trans hφ') rfl).trans (heq_congr' Θ (by simp) _).symm⟩
theorem comp_iso_iff {Y' : B} (e : Y ≅ Y') :
    Θ.IsHomotopyKernel n (g ≫ e.hom)
        (Θ.congr (Category.assoc n g e.hom) (Θ.whiskerRight ν e.hom)) ↔
      Θ.IsHomotopyKernel n g ν :=
  ⟨fun h ↦ (h.of_iso_right e.symm).congr_eq rfl (by simp) (heq_comp_iso Θ e ν), of_iso_right e⟩

/-- `Θ.hom g` is nonempty if and only if any `Θ`-homotopy kernel leg `n` of `g` is a split epi.
-/
theorem nonempty_hom_iff_isSplitEpi (hn : Θ.IsHomotopyKernel n g ν) :
    Nonempty (Θ.hom g) ↔ IsSplitEpi n :=
  ⟨fun ⟨lam⟩ ↦ IsSplitEpi.mk' ⟨hn.lift (𝟙 X) (Θ.congr (Category.id_comp g).symm lam),
      hn.lift_comp _ _⟩,
    fun _ ↦ ⟨Θ.congr (by simp) (Θ.whiskerLeft (section_ n) ν)⟩⟩
/-- If `Θ.IsOrthogonal N Y` and `Θ.hom g` is nonempty, then `n` is an isomorphism. -/
theorem isIso_of_nonempty_hom_of_isOrthogonal (hn : Θ.IsHomotopyKernel n g ν)
    (hO : Θ.IsOrthogonal N Y) (hg : Nonempty (Θ.hom g)) : IsIso n :=
  have := hn.nonempty_hom_iff_isSplitEpi.1 hg
  ⟨⟨section_ n, hn.hom_ext_congr (by simp) ((hO.subsingleton _).elim _ _), by simp⟩⟩
/-- For discrete `Θ`, `Θ.hom g` is nonempty iff any `Θ`-homotopy kernel leg `n` is an iso. -/
theorem nonempty_hom_iff_isIso_of_isDiscrete (hn : Θ.IsHomotopyKernel n g ν)
    (hΘ : Θ.IsDiscrete) : Nonempty (Θ.hom g) ↔ IsIso n :=
  ⟨fun hg ↦ have := hn.nonempty_hom_iff_isSplitEpi.1 hg
    ⟨⟨section_ n, hn.hom_ext_congr (by simp) ((hΘ _).elim _ _), by simp⟩⟩,
   fun _ ↦ hn.nonempty_hom_iff_isSplitEpi.2 inferInstance⟩
/-- If `n` is a strong `Θ`-homotopy kernel of an isomorphism `g`, then `N` is `Θ`-trivial. -/
theorem trivialObj_of_isStrong_of_isIso (hs : Θ.IsStrongHomotopyKernel n g ν) [IsIso g] :
    Θ.trivialObj N :=
  let φ : Θ.hom (𝟙 N ≫ n) := Θ.congr (by simp) (Θ.whiskerRight ν (inv g))
  ⟨(hs.2 (𝟙 N) φ <| (heq_wR Θ (by simp) (heq_congr' Θ _ _) rfl).trans <|
    (heq_wR_iso_cancel Θ ν (IsIso.inv_hom_id g)).trans (heq_wL_id Θ ν).symm).choose⟩
/-- If `X` is `Θ`-trivial and `Θ.IsOrthogonal N Y`, then `n` is an iso and `N` is `Θ`-trivial. -/
theorem isIso_and_trivialObj_of_trivialObj_dom (hn : Θ.IsHomotopyKernel n g ν)
    (hX : Θ.trivialObj X) (hO : Θ.IsOrthogonal N Y) : IsIso n ∧ Θ.trivialObj N :=
  let ⟨lam⟩ := hX
  have : IsIso n := hn.isIso_of_nonempty_hom_of_isOrthogonal hO
    ⟨Θ.congr (Category.id_comp g) (Θ.whiskerRight lam g)⟩
  ⟨inferInstance, Θ.trivialObj.prop_of_iso (asIso n).symm hX⟩
/-- If `Y` is `Θ`-trivial and `Θ.IsOrthogonal N Y`, then `n` is an isomorphism. -/
theorem isIso_of_trivialObj_cod (hn : Θ.IsHomotopyKernel n g ν) (hY : Θ.trivialObj Y)
    (hO : Θ.IsOrthogonal N Y) : IsIso n :=
  let ⟨lam⟩ := hY
  hn.isIso_of_nonempty_hom_of_isOrthogonal hO
    ⟨Θ.congr (Category.comp_id g) (Θ.whiskerLeft g lam)⟩
/-- If `Θ` is discrete with closed associated ideal and `g` is an iso, `N` is `Θ`-trivial. -/
theorem trivialObj_of_isDiscrete_of_isClosedIdeal_of_isIso (hn : Θ.IsHomotopyKernel n g ν)
    (hΘ : Θ.IsDiscrete) [MorphismProperty.IsClosedIdeal Θ.associatedIdeal] [IsIso g] :
    Θ.trivialObj N := by
  have hn_mem : Θ.associatedIdeal n := by
    rw [← Category.comp_id n, ← IsIso.hom_inv_id g, ← Category.assoc]
    exact MorphismProperty.IsIdeal.postcomp ⟨ν⟩ (inv g)
  obtain ⟨Z, hZ, a, b, hab⟩ := (CategoryTheory.ObjectProperty.factorsThrough_iff _ _).1
    ((Θ.associatedIdeal_iff_factorsThrough_trivialObj n).1 hn_mem)
  let ⟨ζ⟩ := hZ; have := hn.mono_of_isDiscrete hΘ
  exact Θ.trivialObj.prop_of_retract ⟨a, hn.lift b (Θ.congr (Category.id_comp _)
    (Θ.whiskerRight ζ (b ≫ g))), (cancel_mono n).1 (by simp [← hab])⟩ hZ
/-- For discrete `Θ` with closed associated ideal, if `𝟙 X` admits a `Θ`-kernel then every
`Θ`-kernel of `g : X ⟶ Y` is strong. -/
theorem isStrong_of_isDiscrete_of_isClosedIdeal {NX : B} {nX : NX ⟶ X}
    {νX : Θ.hom (nX ≫ 𝟙 X)} (hnX : Θ.IsHomotopyKernel nX (𝟙 X) νX)
    (hn : Θ.IsHomotopyKernel n g ν) (hΘ : Θ.IsDiscrete)
    [MorphismProperty.IsClosedIdeal Θ.associatedIdeal] :
    Θ.IsStrongHomotopyKernel n g ν := by
  refine ⟨hn, fun W f φ _ ↦ ?_⟩
  obtain ⟨ζ⟩ := hnX.trivialObj_of_isDiscrete_of_isClosedIdeal_of_isIso hΘ
  have := hn.mono_of_isDiscrete hΘ
  have hf : f = hnX.lift (f ≫ n) (Θ.congr (Category.comp_id _).symm φ) ≫
      hn.lift nX (Θ.whiskerRight (Θ.congr (Category.comp_id nX) νX) g) :=
    (cancel_mono n).1 (by simp)
  exact ⟨Θ.congr (by rw [Category.id_comp, hf]) (Θ.whisker _ ζ _),
    (hΘ _).elim _ _, fun _ _ ↦ (hΘ _).elim _ _⟩
end IsHomotopyKernel

namespace IsStrongHomotopyKernel
universe w v u
variable {B : Type u} [Category.{v} B] {Θ Θ' : NullhomotopyStructure.{w} B}
variable {N N₁ N₂ X Y : B} {n : N ⟶ X} {n₁ : N₁ ⟶ X} {n₂ : N₂ ⟶ X} {g : X ⟶ Y}
variable {ν : Θ.hom (n ≫ g)} {ν₁ : Θ.hom (n₁ ≫ g)} {ν₂ : Θ.hom (n₂ ≫ g)}

lemma existsUnique_liftHom (hs : Θ.IsStrongHomotopyKernel n g ν) {W : B} (f : W ⟶ N)
    (φ : Θ.hom (f ≫ n)) (h : HEq (Θ.whiskerRight φ g) (Θ.whiskerLeft f ν)) :
    ∃! φ' : Θ.hom f, Θ.whiskerRight φ' n = φ := hs.2 f φ h
/-- Lift a compatible nullhomotopy on `f ≫ n` along a strong `Θ`-homotopy kernel `n`. -/
@[expose] noncomputable def liftHom (hs : Θ.IsStrongHomotopyKernel n g ν) {W : B} (f : W ⟶ N)
    (φ : Θ.hom (f ≫ n)) (h : HEq (Θ.whiskerRight φ g) (Θ.whiskerLeft f ν)) : Θ.hom f :=
  (hs.existsUnique_liftHom f φ h).choose
@[simp] lemma whiskerRight_liftHom (hs : Θ.IsStrongHomotopyKernel n g ν) {W : B} (f : W ⟶ N)
    (φ : Θ.hom (f ≫ n)) (h : HEq (Θ.whiskerRight φ g) (Θ.whiskerLeft f ν)) :
    Θ.whiskerRight (hs.liftHom f φ h) n = φ := (hs.existsUnique_liftHom f φ h).choose_spec.1
lemma eq_liftHom (hs : Θ.IsStrongHomotopyKernel n g ν) {W : B} {f : W ⟶ N}
    {φ : Θ.hom (f ≫ n)} {h : HEq (Θ.whiskerRight φ g) (Θ.whiskerLeft f ν)} {φ' : Θ.hom f}
    (h' : Θ.whiskerRight φ' n = φ) : φ' = hs.liftHom f φ h :=
  (hs.existsUnique_liftHom f φ h).choose_spec.2 φ' h'

private lemma congr_eq {n₁ n₂ : N ⟶ X} {g₁ g₂ : X ⟶ Y} {ν₁ : Θ.hom (n₁ ≫ g₁)}
    (hs : Θ.IsStrongHomotopyKernel n₁ g₁ ν₁) (hn : n₁ = n₂) (hg : g₁ = g₂)
    {ν₂ : Θ.hom (n₂ ≫ g₂)} (hν : HEq ν₁ ν₂) :
    Θ.IsStrongHomotopyKernel n₂ g₂ ν₂ := by subst hn hg; cases eq_of_heq hν; exact hs

/-- Strongness is invariant across essential uniqueness of `Θ`-homotopy kernels. -/
theorem of_isHomotopyKernel (hn₁ : Θ.IsHomotopyKernel n₁ g ν₁)
    (hs₂ : Θ.IsStrongHomotopyKernel n₂ g ν₂) : Θ.IsStrongHomotopyKernel n₁ g ν₁ := by
  refine ⟨hn₁, fun W f φ hφ ↦ ?_⟩
  let e := hn₁.uniqueIso hs₂.1
  have hcomp : f ≫ n₁ = (f ≫ e.hom) ≫ n₂ := by simp [e]
  let ψ := hs₂.liftHom (f ≫ e.hom) (Θ.congr hcomp φ) <|
    (heq_wR Θ hcomp.symm (heq_congr' Θ hcomp φ) rfl).trans <| hφ.trans <|
      (heq_wL Θ rfl (by simp) (hn₁.heq_whiskerLeft_uniqueIso_hom hs₂.1).symm).trans
        (heq_wL_comp Θ f e.hom ν₂).symm
  refine ⟨Θ.congr (by simp [e]) (Θ.whiskerRight ψ e.inv),
    eq_of_heq <| (heq_wR Θ (by simp [e]) (heq_congr' Θ _ _) rfl).trans <|
      (heq_wR_comp Θ ψ e.inv n₁).symm.trans <|
      (heq_wR Θ rfl HEq.rfl (hn₁.uniqueIso_inv_comp hs₂.1)).trans <|
      (heq_of_eq (hs₂.whiskerRight_liftHom _ _ _)).trans (heq_congr' Θ hcomp φ),
    fun φt ht ↦ eq_of_heq ?_⟩
  have hEq : Θ.whiskerRight φt e.hom = ψ := hs₂.eq_liftHom <| eq_of_heq <|
    (heq_wR_comp Θ φt e.hom n₂).symm.trans <|
      (heq_wR Θ rfl HEq.rfl (hn₁.uniqueIso_hom_comp hs₂.1)).trans <|
        (heq_of_eq ht).trans (heq_congr' Θ hcomp φ).symm
  exact (heq_wR_iso_cancel Θ φt e.hom_inv_id).symm.trans <|
    (heq_wR Θ rfl (heq_of_eq hEq) rfl).trans (heq_congr' Θ _ _).symm

/-- Transport `IsStrongHomotopyKernel` along an isomorphism `Θ ≅ Θ'`. -/
theorem of_iso (e : Θ ≅ Θ') (hs : Θ.IsStrongHomotopyKernel n g ν) :
    Θ'.IsStrongHomotopyKernel n g (e.hom.app (n ≫ g) ν) := by
  refine ⟨hs.1.of_iso e, fun W f φ hφ ↦ ?_⟩
  have hφ' : HEq (Θ.whiskerRight (e.inv.app (f ≫ n) φ) g) (Θ.whiskerLeft f ν) :=
    (Θ.congr_eq_iff_heq (Category.assoc f n g)).1 <| by
      simpa [Hom.map_congr, Hom.map_whiskerRight, Hom.map_whiskerLeft] using
        congrArg (e.inv.app (f ≫ n ≫ g)) ((Θ'.congr_eq_iff_heq (Category.assoc f n g)).2 hφ)
  exact ⟨e.hom.app f (hs.liftHom f (e.inv.app (f ≫ n) φ) hφ'),
    by dsimp only; rw [← e.hom.map_whiskerRight, hs.whiskerRight_liftHom, iso_hom_inv_app],
    fun φ' h1 ↦ (iso_hom_inv_app e f φ').symm.trans <|
      congrArg (e.hom.app f) (hs.eq_liftHom (by rw [← e.inv.map_whiskerRight, h1]))⟩

/-- Precomposing the kernel leg with an isomorphism preserves `IsStrongHomotopyKernel`. -/
theorem of_iso_left {N' : B} (e : N' ≅ N) (hs : Θ.IsStrongHomotopyKernel n g ν) :
    Θ.IsStrongHomotopyKernel (e.hom ≫ n) g
      (Θ.congr (Category.assoc e.hom n g).symm (Θ.whiskerLeft e.hom ν)) :=
  of_isHomotopyKernel (hs.1.of_iso_left e) hs
theorem iso_comp_iff {N' : B} (e : N' ≅ N) :
    Θ.IsStrongHomotopyKernel (e.hom ≫ n) g
        (Θ.congr (Category.assoc e.hom n g).symm (Θ.whiskerLeft e.hom ν)) ↔
      Θ.IsStrongHomotopyKernel n g ν :=
  ⟨fun h ↦ (h.of_iso_left e.symm).congr_eq (by simp) rfl (heq_iso_comp Θ e ν), of_iso_left e⟩

/-- Postcomposing the target morphism with an isomorphism preserves `IsStrongHomotopyKernel`. -/
theorem of_iso_right {Y' : B} (e : Y ≅ Y') (hs : Θ.IsStrongHomotopyKernel n g ν) :
    Θ.IsStrongHomotopyKernel n (g ≫ e.hom)
      (Θ.congr (Category.assoc n g e.hom) (Θ.whiskerRight ν e.hom)) := by
  refine ⟨hs.1.of_iso_right e, fun W f φ hφ ↦ hs.2 f φ ?_⟩
  have h2 : HEq (Θ.whiskerLeft f (Θ.congr (Category.assoc n g e.hom) (Θ.whiskerRight ν e.hom)))
      (Θ.whiskerRight (Θ.whiskerLeft f ν) e.hom) :=
    (heq_wL Θ rfl (Category.assoc n g e.hom).symm (heq_congr' Θ _ _)).trans
      (heq_wR_wL Θ f ν e.hom).symm
  have h3 := heq_wR Θ (by simp [Category.assoc])
    ((heq_wR_comp Θ φ g e.hom).symm.trans (hφ.trans h2)) (rfl : e.inv = e.inv)
  exact (heq_wR_iso_cancel Θ _ e.hom_inv_id).symm.trans <|
    h3.trans (heq_wR_iso_cancel Θ _ e.hom_inv_id)
theorem comp_iso_iff {Y' : B} (e : Y ≅ Y') :
    Θ.IsStrongHomotopyKernel n (g ≫ e.hom)
        (Θ.congr (Category.assoc n g e.hom) (Θ.whiskerRight ν e.hom)) ↔
      Θ.IsStrongHomotopyKernel n g ν :=
  ⟨fun h ↦ (h.of_iso_right e.symm).congr_eq rfl (by simp) (heq_comp_iso Θ e ν), of_iso_right e⟩
end IsStrongHomotopyKernel

namespace IsHomotopyCokernel
universe w v u
variable {B : Type u} [Category.{v} B] {Θ Θ' : NullhomotopyStructure.{w} B}
variable {X Y Q Q₁ Q₂ : B} {g : X ⟶ Y} {q : Y ⟶ Q} {q₁ : Y ⟶ Q₁} {q₂ : Y ⟶ Q₂}
variable {θ : Θ.hom (g ≫ q)} {θ₁ : Θ.hom (g ≫ q₁)} {θ₂ : Θ.hom (g ≫ q₂)}

lemma existsUnique_desc (hc : Θ.IsHomotopyCokernel g q θ) {Z : B} (h : Y ⟶ Z)
    (ψ : Θ.hom (g ≫ h)) :
    ∃! h' : Q ⟶ Z, q ≫ h' = h ∧ HEq (Θ.whiskerRight θ h') ψ := hc h ψ
/-- The unique mediating morphism out of a `Θ`-homotopy cokernel. -/
@[expose] noncomputable def desc (hc : Θ.IsHomotopyCokernel g q θ) {Z : B} (h : Y ⟶ Z)
    (ψ : Θ.hom (g ≫ h)) : Q ⟶ Z := (hc.existsUnique_desc h ψ).choose
@[reassoc (attr := simp)] lemma comp_desc (hc : Θ.IsHomotopyCokernel g q θ) {Z : B} (h : Y ⟶ Z)
    (ψ : Θ.hom (g ≫ h)) : q ≫ hc.desc h ψ = h := (hc.existsUnique_desc h ψ).choose_spec.1.1
lemma heq_whiskerRight_desc (hc : Θ.IsHomotopyCokernel g q θ) {Z : B} (h : Y ⟶ Z)
    (ψ : Θ.hom (g ≫ h)) : HEq (Θ.whiskerRight θ (hc.desc h ψ)) ψ :=
  (hc.existsUnique_desc h ψ).choose_spec.1.2
lemma congr_whiskerRight_desc (hc : Θ.IsHomotopyCokernel g q θ) {Z : B} (h : Y ⟶ Z)
    (ψ : Θ.hom (g ≫ h)) (e : (g ≫ q) ≫ hc.desc h ψ = g ≫ h := by simp) :
    Θ.congr e (Θ.whiskerRight θ (hc.desc h ψ)) = ψ :=
  (Θ.congr_eq_iff_heq e).2 (hc.heq_whiskerRight_desc h ψ)
lemma eq_desc (hc : Θ.IsHomotopyCokernel g q θ) {Z : B} {h : Y ⟶ Z} {ψ : Θ.hom (g ≫ h)}
    {h' : Q ⟶ Z} (eh : q ≫ h' = h) (eψ : HEq (Θ.whiskerRight θ h') ψ) : h' = hc.desc h ψ :=
  (hc.existsUnique_desc h ψ).choose_spec.2 h' ⟨eh, eψ⟩

/-- Joint cancellation for morphisms out of a `Θ`-homotopy cokernel. -/
lemma hom_ext (hc : Θ.IsHomotopyCokernel g q θ) {Z : B} {h₁ h₂ : Q ⟶ Z}
    (hq' : q ≫ h₁ = q ≫ h₂)
    (hθ : HEq (Θ.whiskerRight θ h₁) (Θ.whiskerRight θ h₂)) : h₁ = h₂ :=
  let ψ := Θ.congr (Category.assoc g q h₁) (Θ.whiskerRight θ h₁)
  (hc.eq_desc (h := q ≫ h₁) (ψ := ψ) rfl (heq_congr' Θ _ _).symm).trans
    (hc.eq_desc hq'.symm (hθ.symm.trans (heq_congr' Θ _ _).symm)).symm
lemma hom_ext_congr (hc : Θ.IsHomotopyCokernel g q θ) {Z : B} {h₁ h₂ : Q ⟶ Z}
    (hq' : q ≫ h₁ = q ≫ h₂)
    (hθ : Θ.congr (by rw [Category.assoc, hq', ← Category.assoc]) (Θ.whiskerRight θ h₁) =
      Θ.whiskerRight θ h₂) : h₁ = h₂ := hc.hom_ext hq' ((Θ.congr_eq_iff_heq _).1 hθ)
/-- Every `Θ`-homotopy cokernel leg for a discrete `Θ` is an epimorphism. -/
theorem epi_of_isDiscrete (hc : Θ.IsHomotopyCokernel g q θ) (hΘ : Θ.IsDiscrete) : Epi q :=
  ⟨fun _ _ e ↦ hc.hom_ext_congr e ((hΘ _).elim _ _)⟩

/-- Essential uniqueness isomorphism `Q₁ ≅ Q₂` between two `Θ`-homotopy cokernels of `g`. -/
@[expose] noncomputable def uniqueIso (hc₁ : Θ.IsHomotopyCokernel g q₁ θ₁)
    (hc₂ : Θ.IsHomotopyCokernel g q₂ θ₂) : Q₁ ≅ Q₂ where
  hom := hc₁.desc q₂ θ₂
  inv := hc₂.desc q₁ θ₁
  hom_inv_id := hc₁.hom_ext (by simp) <| by
    have h := Θ.congr_whiskerRight_congr_whiskerRight (k := g ≫ q₂) (l := g ≫ q₁)
      (hc₁.desc q₂ θ₂) (hc₂.desc q₁ θ₁) (by simp) (by simp) θ₁
    rw [hc₁.congr_whiskerRight_desc, hc₂.congr_whiskerRight_desc] at h
    exact ((Θ.congr_eq_iff_heq _).1 h.symm).trans (heq_wR_id Θ θ₁).symm
  inv_hom_id := hc₂.hom_ext (by simp) <| by
    have h := Θ.congr_whiskerRight_congr_whiskerRight (k := g ≫ q₁) (l := g ≫ q₂)
      (hc₂.desc q₁ θ₁) (hc₁.desc q₂ θ₂) (by simp) (by simp) θ₂
    rw [hc₂.congr_whiskerRight_desc, hc₁.congr_whiskerRight_desc] at h
    exact ((Θ.congr_eq_iff_heq _).1 h.symm).trans (heq_wR_id Θ θ₂).symm
@[reassoc (attr := simp)] lemma comp_uniqueIso_hom (hc₁ : Θ.IsHomotopyCokernel g q₁ θ₁)
    (hc₂ : Θ.IsHomotopyCokernel g q₂ θ₂) : q₁ ≫ (hc₁.uniqueIso hc₂).hom = q₂ :=
  hc₁.comp_desc q₂ θ₂
@[reassoc (attr := simp)] lemma comp_uniqueIso_inv (hc₁ : Θ.IsHomotopyCokernel g q₁ θ₁)
    (hc₂ : Θ.IsHomotopyCokernel g q₂ θ₂) : q₂ ≫ (hc₁.uniqueIso hc₂).inv = q₁ :=
  hc₂.comp_desc q₁ θ₁
lemma heq_whiskerRight_uniqueIso_hom (hc₁ : Θ.IsHomotopyCokernel g q₁ θ₁)
    (hc₂ : Θ.IsHomotopyCokernel g q₂ θ₂) :
    HEq (Θ.whiskerRight θ₁ (hc₁.uniqueIso hc₂).hom) θ₂ := hc₁.heq_whiskerRight_desc q₂ θ₂
lemma heq_whiskerRight_uniqueIso_inv (hc₁ : Θ.IsHomotopyCokernel g q₁ θ₁)
    (hc₂ : Θ.IsHomotopyCokernel g q₂ θ₂) :
    HEq (Θ.whiskerRight θ₂ (hc₁.uniqueIso hc₂).inv) θ₁ := hc₂.heq_whiskerRight_desc q₁ θ₁
lemma eq_uniqueIso_hom (hc₁ : Θ.IsHomotopyCokernel g q₁ θ₁)
    (hc₂ : Θ.IsHomotopyCokernel g q₂ θ₂) {u : Q₁ ⟶ Q₂} (hu : q₁ ≫ u = q₂)
    (hθ : HEq (Θ.whiskerRight θ₁ u) θ₂) : u = (hc₁.uniqueIso hc₂).hom := hc₁.eq_desc hu hθ

private lemma heq_op_wR {X' : B} (e : X' ≅ X) :
    HEq (Θ.op.congr (Category.assoc q.op g.op e.op.hom) (Θ.op.whiskerRight θ e.op.hom))
      (Θ.congr (Category.assoc e.hom g q).symm (Θ.whiskerLeft e.hom θ)) :=
  (heq_congr' Θ.op _ _).trans <| by rw [op_whiskerRight]; exact (heq_congr' Θ _ _).symm
private lemma heq_op_wL {Q' : B} (e : Q ≅ Q') :
    HEq (Θ.op.congr (Category.assoc e.op.hom q.op g.op).symm (Θ.op.whiskerLeft e.op.hom θ))
      (Θ.congr (Category.assoc g q e.hom) (Θ.whiskerRight θ e.hom)) :=
  (heq_congr' Θ.op _ _).trans <| by rw [op_whiskerLeft]; exact (heq_congr' Θ _ _).symm

/-- Transport `IsHomotopyCokernel` along an isomorphism of nullhomotopy structures. -/
theorem of_iso (e : Θ ≅ Θ') (hc : Θ.IsHomotopyCokernel g q θ) :
    Θ'.IsHomotopyCokernel g q (e.hom.app (g ≫ q) θ) :=
  (isHomotopyKernel_op_iff Θ' g q _).1 <|
    ((isHomotopyKernel_op_iff Θ g q θ).2 hc).of_iso (opIso e)
/-- Precomposing the source morphism with an isomorphism preserves `IsHomotopyCokernel`. -/
theorem of_iso_left {X' : B} (e : X' ≅ X) (hc : Θ.IsHomotopyCokernel g q θ) :
    Θ.IsHomotopyCokernel (e.hom ≫ g) q
      (Θ.congr (Category.assoc e.hom g q).symm (Θ.whiskerLeft e.hom θ)) :=
  (isHomotopyKernel_op_iff Θ (e.hom ≫ g) q _).1 <|
    (((isHomotopyKernel_op_iff Θ g q θ).2 hc).of_iso_right e.op).congr_eq rfl rfl (heq_op_wR e)
theorem iso_comp_iff {X' : B} (e : X' ≅ X) :
    Θ.IsHomotopyCokernel (e.hom ≫ g) q
        (Θ.congr (Category.assoc e.hom g q).symm (Θ.whiskerLeft e.hom θ)) ↔
      Θ.IsHomotopyCokernel g q θ :=
  ⟨fun h ↦ (isHomotopyKernel_op_iff Θ g q θ).1 <|
      (IsHomotopyKernel.comp_iso_iff (Θ := Θ.op) (n := q.op) (g := g.op) e.op).1 <|
        ((isHomotopyKernel_op_iff Θ (e.hom ≫ g) q _).2 h).congr_eq rfl rfl (heq_op_wR e).symm,
    of_iso_left e⟩
/-- Postcomposing the cokernel leg with an isomorphism preserves `IsHomotopyCokernel`. -/
theorem of_iso_right {Q' : B} (e : Q ≅ Q') (hc : Θ.IsHomotopyCokernel g q θ) :
    Θ.IsHomotopyCokernel g (q ≫ e.hom)
      (Θ.congr (Category.assoc g q e.hom) (Θ.whiskerRight θ e.hom)) :=
  (isHomotopyKernel_op_iff Θ g (q ≫ e.hom) _).1 <|
    (((isHomotopyKernel_op_iff Θ g q θ).2 hc).of_iso_left e.op).congr_eq rfl rfl (heq_op_wL e)
theorem comp_iso_iff {Q' : B} (e : Q ≅ Q') :
    Θ.IsHomotopyCokernel g (q ≫ e.hom)
        (Θ.congr (Category.assoc g q e.hom) (Θ.whiskerRight θ e.hom)) ↔
      Θ.IsHomotopyCokernel g q θ :=
  ⟨fun h ↦ (isHomotopyKernel_op_iff Θ g q θ).1 <|
      (IsHomotopyKernel.iso_comp_iff (Θ := Θ.op) (n := q.op) (g := g.op) e.op).1 <|
        ((isHomotopyKernel_op_iff Θ g (q ≫ e.hom) _).2 h).congr_eq rfl rfl (heq_op_wL e).symm,
    of_iso_right e⟩

/-- `Θ.hom g` is nonempty if and only if any `Θ`-homotopy cokernel leg `q` of `g` is split mono.
-/
theorem nonempty_hom_iff_isSplitMono (hc : Θ.IsHomotopyCokernel g q θ) :
    Nonempty (Θ.hom g) ↔ IsSplitMono q :=
  (((isHomotopyKernel_op_iff Θ g q θ).2 hc).nonempty_hom_iff_isSplitEpi).trans
    ⟨fun _ ↦ ⟨⟨(section_ q.op).unop, Quiver.Hom.op_inj (IsSplitEpi.id q.op)⟩⟩,
     fun _ ↦ ⟨⟨(retraction q).op, Quiver.Hom.unop_inj (IsSplitMono.id q)⟩⟩⟩
/-- If `Θ.IsOrthogonal X Q` and `Θ.hom g` is nonempty, then `q` is an isomorphism. -/
theorem isIso_of_nonempty_hom_of_isOrthogonal (hc : Θ.IsHomotopyCokernel g q θ)
    (hO : Θ.IsOrthogonal X Q) (hg : Nonempty (Θ.hom g)) : IsIso q :=
  have := ((isHomotopyKernel_op_iff Θ g q θ).2 hc).isIso_of_nonempty_hom_of_isOrthogonal
    ((isOrthogonal_op_iff Θ _ _).2 hO) hg; isIso_of_op q
/-- For discrete `Θ`, `Θ.hom g` is nonempty iff any `Θ`-homotopy cokernel leg `q` is an iso. -/
theorem nonempty_hom_iff_isIso_of_isDiscrete (hc : Θ.IsHomotopyCokernel g q θ)
    (hΘ : Θ.IsDiscrete) : Nonempty (Θ.hom g) ↔ IsIso q :=
  (((isHomotopyKernel_op_iff Θ g q θ).2 hc).nonempty_hom_iff_isIso_of_isDiscrete
    ((isDiscrete_op_iff Θ).2 hΘ)).trans ⟨fun _ ↦ isIso_of_op q, fun _ ↦ inferInstance⟩
/-- If `q` is a strong `Θ`-homotopy cokernel of an isomorphism `g`, then `Q` is `Θ`-trivial. -/
theorem trivialObj_of_isStrong_of_isIso (hs : Θ.IsStrongHomotopyCokernel g q θ) [IsIso g] :
    Θ.trivialObj Q :=
  IsHomotopyKernel.trivialObj_of_isStrong_of_isIso (Θ := Θ.op) (N := Opposite.op Q)
    ((isStrongHomotopyKernel_op_iff Θ g q θ).2 hs)
/-- If `Y` is `Θ`-trivial and `Θ.IsOrthogonal X Q`, then `q` is an iso and `Q` is `Θ`-trivial. -/
theorem isIso_and_trivialObj_of_trivialObj_cod (hc : Θ.IsHomotopyCokernel g q θ)
    (hY : Θ.trivialObj Y) (hO : Θ.IsOrthogonal X Q) : IsIso q ∧ Θ.trivialObj Q :=
  have h1 := ((isHomotopyKernel_op_iff Θ g q θ).2 hc).isIso_and_trivialObj_of_trivialObj_dom hY
    ((isOrthogonal_op_iff Θ _ _).2 hO); ⟨have := h1.1; isIso_of_op q, h1.2⟩
/-- If `X` is `Θ`-trivial and `Θ.IsOrthogonal X Q`, then `q` is an isomorphism. -/
theorem isIso_of_trivialObj_dom (hc : Θ.IsHomotopyCokernel g q θ) (hX : Θ.trivialObj X)
    (hO : Θ.IsOrthogonal X Q) : IsIso q :=
  have := ((isHomotopyKernel_op_iff Θ g q θ).2 hc).isIso_of_trivialObj_cod hX
    ((isOrthogonal_op_iff Θ _ _).2 hO); isIso_of_op q
/-- If `Θ` is discrete with closed associated ideal and `g` is an iso, `Q` is `Θ`-trivial. -/
theorem trivialObj_of_isDiscrete_of_isClosedIdeal_of_isIso (hc : Θ.IsHomotopyCokernel g q θ)
    (hΘ : Θ.IsDiscrete) [MorphismProperty.IsClosedIdeal Θ.associatedIdeal] [IsIso g] :
    Θ.trivialObj Q :=
  ((isHomotopyKernel_op_iff Θ g q θ).2 hc).trivialObj_of_isDiscrete_of_isClosedIdeal_of_isIso
    ((isDiscrete_op_iff Θ).2 hΘ)
/-- For discrete `Θ` with closed associated ideal, if `𝟙 Y` admits a `Θ`-cokernel then every
`Θ`-cokernel of `g : X ⟶ Y` is strong. -/
theorem isStrong_of_isDiscrete_of_isClosedIdeal {QY : B} {qY : Y ⟶ QY}
    {θY : Θ.hom (𝟙 Y ≫ qY)} (hcY : Θ.IsHomotopyCokernel (𝟙 Y) qY θY)
    (hc : Θ.IsHomotopyCokernel g q θ) (hΘ : Θ.IsDiscrete)
    [MorphismProperty.IsClosedIdeal Θ.associatedIdeal] :
    Θ.IsStrongHomotopyCokernel g q θ :=
  (isStrongHomotopyKernel_op_iff Θ g q θ).1 <|
    IsHomotopyKernel.isStrong_of_isDiscrete_of_isClosedIdeal
      ((isHomotopyKernel_op_iff Θ (𝟙 Y) qY θY).2 hcY)
      ((isHomotopyKernel_op_iff Θ g q θ).2 hc) ((isDiscrete_op_iff Θ).2 hΘ)
end IsHomotopyCokernel

namespace IsStrongHomotopyCokernel
universe w v u
variable {B : Type u} [Category.{v} B] {Θ Θ' : NullhomotopyStructure.{w} B}
variable {X Y Q Q₁ Q₂ : B} {g : X ⟶ Y} {q : Y ⟶ Q} {q₁ : Y ⟶ Q₁} {q₂ : Y ⟶ Q₂}
variable {θ : Θ.hom (g ≫ q)} {θ₁ : Θ.hom (g ≫ q₁)} {θ₂ : Θ.hom (g ≫ q₂)}

lemma existsUnique_descHom (hs : Θ.IsStrongHomotopyCokernel g q θ) {Z : B} (h : Q ⟶ Z)
    (ψ : Θ.hom (q ≫ h)) (e : HEq (Θ.whiskerLeft g ψ) (Θ.whiskerRight θ h)) :
    ∃! ψ' : Θ.hom h, Θ.whiskerLeft q ψ' = ψ := hs.2 h ψ e
/-- Lift a compatible nullhomotopy on `q ≫ h` along a strong `Θ`-homotopy cokernel `q`. -/
@[expose] noncomputable def descHom (hs : Θ.IsStrongHomotopyCokernel g q θ) {Z : B} (h : Q ⟶ Z)
    (ψ : Θ.hom (q ≫ h)) (e : HEq (Θ.whiskerLeft g ψ) (Θ.whiskerRight θ h)) : Θ.hom h :=
  (hs.existsUnique_descHom h ψ e).choose
@[simp] lemma whiskerLeft_descHom (hs : Θ.IsStrongHomotopyCokernel g q θ) {Z : B} (h : Q ⟶ Z)
    (ψ : Θ.hom (q ≫ h)) (e : HEq (Θ.whiskerLeft g ψ) (Θ.whiskerRight θ h)) :
    Θ.whiskerLeft q (hs.descHom h ψ e) = ψ := (hs.existsUnique_descHom h ψ e).choose_spec.1
lemma eq_descHom (hs : Θ.IsStrongHomotopyCokernel g q θ) {Z : B} {h : Q ⟶ Z}
    {ψ : Θ.hom (q ≫ h)} {e : HEq (Θ.whiskerLeft g ψ) (Θ.whiskerRight θ h)} {ψ' : Θ.hom h}
    (h' : Θ.whiskerLeft q ψ' = ψ) : ψ' = hs.descHom h ψ e :=
  (hs.existsUnique_descHom h ψ e).choose_spec.2 ψ' h'

private lemma congr_eq {q₁ q₂ : Y ⟶ Q} {θ₁ : Θ.hom (g ≫ q₁)}
    (hs : Θ.IsStrongHomotopyCokernel g q₁ θ₁) (hq : q₁ = q₂) {θ₂ : Θ.hom (g ≫ q₂)}
    (hθ : HEq θ₁ θ₂) :
    Θ.IsStrongHomotopyCokernel g q₂ θ₂ := by subst hq; cases eq_of_heq hθ; exact hs

/-- Strongness is invariant across essential uniqueness of `Θ`-homotopy cokernels. -/
theorem of_isHomotopyCokernel (hc₁ : Θ.IsHomotopyCokernel g q₁ θ₁)
    (hs₂ : Θ.IsStrongHomotopyCokernel g q₂ θ₂) : Θ.IsStrongHomotopyCokernel g q₁ θ₁ :=
  (isStrongHomotopyKernel_op_iff Θ g q₁ θ₁).1 <|
    IsStrongHomotopyKernel.of_isHomotopyKernel ((isHomotopyKernel_op_iff Θ g q₁ θ₁).2 hc₁)
      ((isStrongHomotopyKernel_op_iff Θ g q₂ θ₂).2 hs₂)
/-- Transport `IsStrongHomotopyCokernel` along an isomorphism `Θ ≅ Θ'`. -/
theorem of_iso (e : Θ ≅ Θ') (hs : Θ.IsStrongHomotopyCokernel g q θ) :
    Θ'.IsStrongHomotopyCokernel g q (e.hom.app (g ≫ q) θ) :=
  (isStrongHomotopyKernel_op_iff Θ' g q _).1 <|
    ((isStrongHomotopyKernel_op_iff Θ g q θ).2 hs).of_iso (opIso e)
/-- Precomposing the source morphism with an isomorphism preserves `IsStrongHomotopyCokernel`. -/
theorem of_iso_left {X' : B} (e : X' ≅ X) (hs : Θ.IsStrongHomotopyCokernel g q θ) :
    Θ.IsStrongHomotopyCokernel (e.hom ≫ g) q
      (Θ.congr (Category.assoc e.hom g q).symm (Θ.whiskerLeft e.hom θ)) :=
  (isStrongHomotopyKernel_op_iff Θ (e.hom ≫ g) q _).1 <|
    (((isStrongHomotopyKernel_op_iff Θ g q θ).2 hs).of_iso_right e.op).congr_eq rfl rfl
      (IsHomotopyCokernel.heq_op_wR e)
theorem iso_comp_iff {X' : B} (e : X' ≅ X) :
    Θ.IsStrongHomotopyCokernel (e.hom ≫ g) q
        (Θ.congr (Category.assoc e.hom g q).symm (Θ.whiskerLeft e.hom θ)) ↔
      Θ.IsStrongHomotopyCokernel g q θ :=
  ⟨fun h ↦ (isStrongHomotopyKernel_op_iff Θ g q θ).1 <|
      (IsStrongHomotopyKernel.comp_iso_iff (Θ := Θ.op) (n := q.op) (g := g.op) e.op).1 <|
        ((isStrongHomotopyKernel_op_iff Θ (e.hom ≫ g) q _).2 h).congr_eq rfl rfl
          (IsHomotopyCokernel.heq_op_wR e).symm,
    of_iso_left e⟩
/-- Postcomposing the cokernel leg with an isomorphism preserves `IsStrongHomotopyCokernel`. -/
theorem of_iso_right {Q' : B} (e : Q ≅ Q') (hs : Θ.IsStrongHomotopyCokernel g q θ) :
    Θ.IsStrongHomotopyCokernel g (q ≫ e.hom)
      (Θ.congr (Category.assoc g q e.hom) (Θ.whiskerRight θ e.hom)) :=
  (isStrongHomotopyKernel_op_iff Θ g (q ≫ e.hom) _).1 <|
    (((isStrongHomotopyKernel_op_iff Θ g q θ).2 hs).of_iso_left e.op).congr_eq rfl rfl
      (IsHomotopyCokernel.heq_op_wL e)
theorem comp_iso_iff {Q' : B} (e : Q ≅ Q') :
    Θ.IsStrongHomotopyCokernel g (q ≫ e.hom)
        (Θ.congr (Category.assoc g q e.hom) (Θ.whiskerRight θ e.hom)) ↔
      Θ.IsStrongHomotopyCokernel g q θ :=
  ⟨fun h ↦ (isStrongHomotopyKernel_op_iff Θ g q θ).1 <|
      (IsStrongHomotopyKernel.iso_comp_iff (Θ := Θ.op) (n := q.op) (g := g.op) e.op).1 <|
        ((isStrongHomotopyKernel_op_iff Θ g (q ≫ e.hom) _).2 h).congr_eq rfl rfl
          (IsHomotopyCokernel.heq_op_wL e).symm,
    of_iso_right e⟩
end IsStrongHomotopyCokernel

/-! ## Strong pullbacks, strong pushouts, and general existence criteria -/

section Existence
universe w v₁ v₂ u₁ u₂
variable {B : Type u₁} [Category.{v₁} B]

/-- A pullback square `fst ≫ f = snd ≫ g` is `Θ`-strong if compatible nullhomotopies on
`h ≫ fst` and `h ≫ snd` lift uniquely to a nullhomotopy on `h`. -/
@[expose] def IsStrongPullback (Θ : NullhomotopyStructure.{w} B) {P X Y Z : B}
    (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) : Prop :=
  IsPullback fst snd f g ∧
    ∀ ⦃W : B⦄ (h : W ⟶ P) (φ : Θ.hom (h ≫ fst)) (ψ : Θ.hom (h ≫ snd)),
      HEq (Θ.whiskerRight φ f) (Θ.whiskerRight ψ g) →
        ∃! lam : Θ.hom h, Θ.whiskerRight lam fst = φ ∧ Θ.whiskerRight lam snd = ψ
lemma isStrongPullback_def (Θ : NullhomotopyStructure.{w} B) {P X Y Z : B} (fst : P ⟶ X)
    (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    Θ.IsStrongPullback fst snd f g = (IsPullback fst snd f g ∧ ∀ ⦃W : B⦄ (h : W ⟶ P)
      (φ : Θ.hom (h ≫ fst)) (ψ : Θ.hom (h ≫ snd)), HEq (Θ.whiskerRight φ f) (Θ.whiskerRight ψ g) →
        ∃! lam : Θ.hom h, Θ.whiskerRight lam fst = φ ∧ Θ.whiskerRight lam snd = ψ) := rfl
@[grind =] lemma isStrongPullback_iff (Θ : NullhomotopyStructure.{w} B) {P X Y Z : B}
    (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    Θ.IsStrongPullback fst snd f g ↔ (IsPullback fst snd f g ∧ ∀ ⦃W : B⦄ (h : W ⟶ P)
      (φ : Θ.hom (h ≫ fst)) (ψ : Θ.hom (h ≫ snd)), HEq (Θ.whiskerRight φ f) (Θ.whiskerRight ψ g) →
        ∃! lam : Θ.hom h, Θ.whiskerRight lam fst = φ ∧ Θ.whiskerRight lam snd = ψ) := Iff.rfl

/-- A pushout square `f ≫ inl = g ≫ inr` is `Θ`-strong if compatible nullhomotopies on
`inl ≫ h` and `inr ≫ h` lift uniquely to a nullhomotopy on `h`. -/
@[expose] def IsStrongPushout (Θ : NullhomotopyStructure.{w} B) {Z X Y P : B}
    (f : Z ⟶ X) (g : Z ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P) : Prop :=
  IsPushout f g inl inr ∧
    ∀ ⦃W : B⦄ (h : P ⟶ W) (φ : Θ.hom (inl ≫ h)) (ψ : Θ.hom (inr ≫ h)),
      HEq (Θ.whiskerLeft f φ) (Θ.whiskerLeft g ψ) →
        ∃! lam : Θ.hom h, Θ.whiskerLeft inl lam = φ ∧ Θ.whiskerLeft inr lam = ψ
lemma isStrongPushout_def (Θ : NullhomotopyStructure.{w} B) {Z X Y P : B} (f : Z ⟶ X)
    (g : Z ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P) :
    Θ.IsStrongPushout f g inl inr = (IsPushout f g inl inr ∧ ∀ ⦃W : B⦄ (h : P ⟶ W)
      (φ : Θ.hom (inl ≫ h)) (ψ : Θ.hom (inr ≫ h)), HEq (Θ.whiskerLeft f φ) (Θ.whiskerLeft g ψ) →
        ∃! lam : Θ.hom h, Θ.whiskerLeft inl lam = φ ∧ Θ.whiskerLeft inr lam = ψ) := rfl
@[grind =] lemma isStrongPushout_iff (Θ : NullhomotopyStructure.{w} B) {Z X Y P : B}
    (f : Z ⟶ X) (g : Z ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P) :
    Θ.IsStrongPushout f g inl inr ↔ (IsPushout f g inl inr ∧ ∀ ⦃W : B⦄ (h : P ⟶ W)
      (φ : Θ.hom (inl ≫ h)) (ψ : Θ.hom (inr ≫ h)), HEq (Θ.whiskerLeft f φ) (Θ.whiskerLeft g ψ) →
        ∃! lam : Θ.hom h, Θ.whiskerLeft inl lam = φ ∧ Θ.whiskerLeft inr lam = ψ) := Iff.rfl

/-- Opposite-category duality between `IsStrongPullback` on `Θ.op` and `IsStrongPushout`. -/
theorem isStrongPullback_op_iff (Θ : NullhomotopyStructure.{w} B) {Z X Y P : B}
    (f : Z ⟶ X) (g : Z ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P) :
    Θ.op.IsStrongPullback inr.op inl.op g.op f.op ↔ Θ.IsStrongPushout f g inl inr := by
  rw [isStrongPullback_iff, isStrongPushout_iff, IsPullback.op_iff]
  refine and_congr_right fun _ ↦ ⟨fun h W k φ ψ e ↦ ?_, fun h W k φ ψ e ↦ ?_⟩
  · obtain ⟨u, ⟨h1, h2⟩, hq⟩ := h k.op ψ φ (by simpa [op_whiskerRight] using e.symm)
    exact ⟨u, ⟨by simpa using h2, by simpa using h1⟩,
      fun v ⟨v1, v2⟩ ↦ hq v ⟨by simpa using v2, by simpa using v1⟩⟩
  · obtain ⟨u, ⟨h1, h2⟩, hq⟩ := h k.unop ψ φ (by simpa [op_whiskerRight] using e.symm)
    exact ⟨u, ⟨by simpa using h2, by simpa using h1⟩,
      fun v ⟨v1, v2⟩ ↦ hq v ⟨by simpa using v2, by simpa using v1⟩⟩

private theorem isStrongPullback_of_iso {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ')
    {P X Y Z : B} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hp : Θ.IsStrongPullback fst snd f g) : Θ'.IsStrongPullback fst snd f g := by
  refine ⟨hp.1, fun W h φ ψ hEq ↦ ?_⟩
  have h2 := congrArg (e.inv.app ((h ≫ snd) ≫ g))
    ((Θ'.congr_eq_iff_heq (by simp [hp.1.w])).2 hEq)
  simp only [Hom.map_congr, Hom.map_whiskerRight] at h2
  obtain ⟨lam, ⟨hl1, hl2⟩, hu⟩ := hp.2 h (e.inv.app _ φ) (e.inv.app _ ψ)
    ((Θ.congr_eq_iff_heq (by simp [hp.1.w])).1 h2)
  exact ⟨e.hom.app h lam, ⟨by rw [← e.hom.map_whiskerRight, hl1, iso_hom_inv_app],
    by rw [← e.hom.map_whiskerRight, hl2, iso_hom_inv_app]⟩, fun l' ⟨a, b⟩ ↦ by
      rw [← iso_hom_inv_app e h l', hu (e.inv.app h l')
        ⟨by rw [← e.inv.map_whiskerRight, a], by rw [← e.inv.map_whiskerRight, b]⟩]⟩

/-- `IsStrongPullback` is invariant under isomorphism in `NullhomotopyStructure B`. -/
theorem isStrongPullback_iff_of_iso {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ')
    {P X Y Z : B} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    Θ.IsStrongPullback fst snd f g ↔ Θ'.IsStrongPullback fst snd f g :=
  ⟨isStrongPullback_of_iso e, isStrongPullback_of_iso e.symm⟩
/-- `IsStrongPushout` is invariant under isomorphism in `NullhomotopyStructure B`. -/
theorem isStrongPushout_iff_of_iso {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ')
    {Z X Y P : B} (f : Z ⟶ X) (g : Z ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P) :
    Θ.IsStrongPushout f g inl inr ↔ Θ'.IsStrongPushout f g inl inr := by
  rw [← isStrongPullback_op_iff Θ, ← isStrongPullback_op_iff Θ']
  exact isStrongPullback_iff_of_iso (opIso e) _ _ _ _

/-- Pullback of a `Θ`-homotopy kernel of `𝟙 Y` along `g : X ⟶ Y` yields a `Θ`-kernel of `g`.
-/
theorem IsHomotopyKernel.of_isPullback {Θ : NullhomotopyStructure.{w} B} {N P X Y : B}
    {n : N ⟶ Y} {ν : Θ.hom (n ≫ 𝟙 Y)} (hn : Θ.IsHomotopyKernel n (𝟙 Y) ν)
    {g' : P ⟶ N} {n' : P ⟶ X} {g : X ⟶ Y} (hp : IsPullback g' n' n g) :
    Θ.IsHomotopyKernel n' g (Θ.congr (by rw [Category.comp_id, hp.w]) (Θ.whiskerLeft g' ν)) :=
  fun W f φ ↦ by
    let fbar := hn.lift (f ≫ g) (Θ.congr (Category.comp_id _).symm φ)
    let f' := hp.lift fbar f (hn.lift_comp _ _)
    have h1 : ∀ u : W ⟶ P, HEq (Θ.whiskerLeft u (Θ.congr (by rw [Category.comp_id, hp.w])
        (Θ.whiskerLeft g' ν))) (Θ.whiskerLeft (u ≫ g') ν) := fun u ↦
      (heq_wL Θ rfl (by rw [Category.comp_id, hp.w] : n' ≫ g = g' ≫ n ≫ 𝟙 Y)
        (heq_congr' Θ _ _)).trans (heq_wL_comp Θ u g' ν).symm
    exact ⟨f', ⟨hp.lift_snd _ _ _, (h1 f').trans <| by
        rw [show f' ≫ g' = fbar from hp.lift_fst _ _ _]
        exact (hn.heq_whiskerLeft_lift _ _).trans (heq_congr' Θ _ _)⟩,
      fun u ⟨hu, hφ⟩ ↦ hp.hom_ext
        ((hn.eq_lift (by rw [Category.assoc, hp.w, reassoc_of% hu])
          ((h1 u).symm.trans (hφ.trans (heq_congr' Θ _ _).symm))).trans (hp.lift_fst _ _ _).symm)
        (hu.trans (hp.lift_snd _ _ _).symm)⟩

/-- `Θ`-strong pullback of a strong `Θ`-kernel of `𝟙 Y` yields a strong `Θ`-kernel of `g`. -/
theorem IsStrongHomotopyKernel.of_isStrongPullback {Θ : NullhomotopyStructure.{w} B} {N P X Y : B}
    {n : N ⟶ Y} {ν : Θ.hom (n ≫ 𝟙 Y)} (hs : Θ.IsStrongHomotopyKernel n (𝟙 Y) ν)
    {g' : P ⟶ N} {n' : P ⟶ X} {g : X ⟶ Y} (hp : Θ.IsStrongPullback g' n' n g) :
    Θ.IsStrongHomotopyKernel n' g
      (Θ.congr (by rw [Category.comp_id, hp.1.w]) (Θ.whiskerLeft g' ν)) := by
  refine ⟨hs.1.of_isPullback hp.1, fun W f φ hφ ↦ ?_⟩
  let φg : Θ.hom ((f ≫ g') ≫ n) :=
    Θ.congr (by rw [Category.assoc, ← hp.1.w, ← Category.assoc]) (Θ.whiskerRight φ g)
  have hL : HEq (Θ.whiskerLeft f (Θ.congr (by rw [Category.comp_id, hp.1.w])
      (Θ.whiskerLeft g' ν))) (Θ.whiskerLeft (f ≫ g') ν) :=
    (heq_wL Θ rfl (by rw [Category.comp_id, hp.1.w] : n' ≫ g = g' ≫ n ≫ 𝟙 Y)
      (heq_congr' Θ _ _)).trans (heq_wL_comp Θ f g' ν).symm
  let φbar := hs.liftHom (f ≫ g') φg
    (((heq_wR_id Θ φg).trans (heq_congr' Θ _ _)).trans (hφ.trans hL))
  obtain ⟨φ', ⟨_, hφ'2⟩, huniq⟩ := hp.2 f φbar φ
    ((heq_of_eq (hs.whiskerRight_liftHom _ _ _)).trans (heq_congr' Θ _ _))
  exact ⟨φ', hφ'2, fun ψ hψ ↦ huniq ψ ⟨hs.eq_liftHom (eq_of_heq <|
    ((heq_wR_comp Θ ψ g' n).symm.trans (heq_wR Θ rfl HEq.rfl hp.1.w)).trans <|
      ((heq_wR_comp Θ ψ n' g).trans (heq_wR Θ rfl (heq_of_eq hψ) rfl)).trans
        (heq_congr' Θ _ _).symm), hψ⟩⟩

/-- Pushout of a `Θ`-cokernel of `𝟙 X` along `g : X ⟶ Y` yields a `Θ`-cokernel of `g`. -/
theorem IsHomotopyCokernel.of_isPushout {Θ : NullhomotopyStructure.{w} B} {X Y Q P : B}
    {q : X ⟶ Q} {θ : Θ.hom (𝟙 X ≫ q)} (hc : Θ.IsHomotopyCokernel (𝟙 X) q θ)
    {g : X ⟶ Y} {q' : Y ⟶ P} {g' : Q ⟶ P} (hp : IsPushout g q q' g') :
    Θ.IsHomotopyCokernel g q'
      (Θ.congr (by rw [Category.id_comp, ← hp.w]) (Θ.whiskerRight θ g')) :=
  (isHomotopyKernel_op_iff Θ g q' _).1 <| by
    simpa [op_whiskerLeft] using
      ((isHomotopyKernel_op_iff Θ (𝟙 X) q θ).2 hc).of_isPullback hp.op
/-- `Θ`-strong pushout of a strong `Θ`-cokernel of `𝟙 X` yields a strong `Θ`-cokernel of `g`.
-/
theorem IsStrongHomotopyCokernel.of_isStrongPushout {Θ : NullhomotopyStructure.{w} B}
    {X Y Q P : B} {q : X ⟶ Q} {θ : Θ.hom (𝟙 X ≫ q)}
    (hs : Θ.IsStrongHomotopyCokernel (𝟙 X) q θ) {g : X ⟶ Y} {q' : Y ⟶ P} {g' : Q ⟶ P}
    (hp : Θ.IsStrongPushout g q q' g') :
    Θ.IsStrongHomotopyCokernel g q'
      (Θ.congr (by rw [Category.id_comp, ← hp.1.w]) (Θ.whiskerRight θ g')) :=
  (isStrongHomotopyKernel_op_iff Θ g q' _).1 <| by
    simpa [op_whiskerLeft] using
      ((isStrongHomotopyKernel_op_iff Θ (𝟙 X) q θ).2 hs).of_isStrongPullback
        ((isStrongPullback_op_iff Θ g q q' g').2 hp)

/-- For any preradical `β : R ⟶ 𝟭 B`, `(R.obj X, β.app X, 𝟙 (R.obj X))` is a
`(ofPreradical β)`-homotopy kernel of `𝟙 X`. -/
theorem isHomotopyKernel_ofPreradical_id {R : B ⥤ B} (β : R ⟶ 𝟭 B) (X : B) :
    (ofPreradical β).IsHomotopyKernel (β.app X) (𝟙 X) ⟨𝟙 (R.obj X), by simp⟩ :=
  fun W f φ ↦ ⟨φ.val, ⟨by simpa using φ.property,
    ((ofPreradical β).congr_eq_iff_heq (by simp [φ.property])).1 (Subtype.ext (by simp))⟩,
    fun f' ⟨hf', hφ'⟩ ↦ by
      have h1 := ((ofPreradical β).congr_eq_iff_heq (by rw [← Category.assoc, hf'])).2 hφ'
      simpa using congrArg Subtype.val h1⟩

/-- For an idempotent comonad `R` (`[IsIso R.δ]`), `(R.obj X, R.ε.app X, 𝟙 (R.obj X))` is a
strong `(ofPreradical R.ε)`-homotopy kernel of `𝟙 X`. -/
theorem isStrongHomotopyKernel_comonad_id (R : Comonad B) [IsIso R.δ] (X : B) :
    (ofPreradical R.ε).IsStrongHomotopyKernel (R.ε.app X) (𝟙 X)
      ⟨𝟙 (R.obj X), by simp⟩ := by
  refine ⟨isHomotopyKernel_ofPreradical_id R.ε X, fun W f φ hφ ↦ ?_⟩
  have hφf : φ.val = f :=
    by simpa using congrArg Subtype.val (((ofPreradical R.ε).congr_eq_iff_heq (by simp)).2 hφ)
  have : IsIso (R.ε.app (R.obj X)) := ⟨⟨R.δ.app X, (cancel_epi (R.δ.app X)).1
    (by rw [← Category.assoc, R.left_counit]; simp), R.left_counit X⟩⟩
  exact ⟨⟨f ≫ R.δ.app X, by simp⟩, Subtype.ext (by simp [hφf]),
    fun φ' _ ↦ Subtype.ext ((cancel_mono (R.ε.app (R.obj X))).1 (by simp [φ'.property]))⟩

/-- For any precoradical `γ : 𝟭 B ⟶ S`, `(S.obj X, γ.app X, 𝟙 (S.obj X))` is a
`(ofPrecoradical γ)`-homotopy cokernel of `𝟙 X`. -/
theorem isHomotopyCokernel_ofPrecoradical_id {S : B ⥤ B} (γ : 𝟭 B ⟶ S) (X : B) :
    (ofPrecoradical γ).IsHomotopyCokernel (𝟙 X) (γ.app X) ⟨𝟙 (S.obj X), by simp⟩ :=
  fun Z h ψ ↦ ⟨ψ.val, ⟨by simpa using ψ.property,
    ((ofPrecoradical γ).congr_eq_iff_heq (by simp [ψ.property])).1 (Subtype.ext (by simp))⟩,
    fun h' ⟨hh', hψ'⟩ ↦ by
      have h1 := ((ofPrecoradical γ).congr_eq_iff_heq (by rw [Category.assoc, hh'])).2 hψ'
      simpa using congrArg Subtype.val h1⟩

/-- For an idempotent monad `S` (`[IsIso S.μ]`), `(S.obj X, S.η.app X, 𝟙 (S.obj X))` is a
strong `(ofPrecoradical S.η)`-homotopy cokernel of `𝟙 X`. -/
theorem isStrongHomotopyCokernel_monad_id (S : Monad B) [IsIso S.μ] (X : B) :
    (ofPrecoradical S.η).IsStrongHomotopyCokernel (𝟙 X) (S.η.app X)
      ⟨𝟙 (S.obj X), by simp⟩ := by
  refine ⟨isHomotopyCokernel_ofPrecoradical_id S.η X, fun Z h ψ eψ ↦ ?_⟩
  have hψh : ψ.val = h :=
    by simpa using congrArg Subtype.val (((ofPrecoradical S.η).congr_eq_iff_heq (by simp)).2 eψ)
  have : IsIso (S.η.app (S.obj X)) := ⟨⟨S.μ.app X, S.left_unit X,
    (cancel_mono (S.μ.app X)).1 (by rw [Category.assoc, S.left_unit]; simp)⟩⟩
  exact ⟨⟨S.μ.app X ≫ h, by simp⟩, Subtype.ext (by simp [hψh]),
    fun ψ' _ ↦ Subtype.ext ((cancel_epi (S.η.app (S.obj X))).1 (by simp [ψ'.property]))⟩

/-- Every pullback in `B` is `(ofPrecoradical γ)`-strong for `γ : 𝟭 B ⟶ S`. -/
theorem isStrongPullback_ofPrecoradical {S : B ⥤ B} (γ : 𝟭 B ⟶ S) {P X Y Z : B}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (hp : IsPullback fst snd f g) :
    (ofPrecoradical γ).IsStrongPullback fst snd f g :=
  ⟨hp, fun W h φ ψ hEq ↦ by
    have h1 := ((ofPrecoradical γ).congr_eq_iff_heq
      (by rw [Category.assoc, hp.w, ← Category.assoc])).2 hEq
    exact ⟨⟨hp.lift φ.val ψ.val (by simpa using congrArg Subtype.val h1),
        hp.hom_ext (by simp [φ.property]) (by simp [ψ.property])⟩,
      ⟨Subtype.ext (by simp), Subtype.ext (by simp)⟩, fun l ⟨a, b⟩ ↦ Subtype.ext (hp.hom_ext
        (by simpa using congrArg Subtype.val a) (by simpa using congrArg Subtype.val b))⟩⟩

/-- Every pushout in `B` is `(ofPreradical β)`-strong for `β : R ⟶ 𝟭 B`. -/
theorem isStrongPushout_ofPreradical {R : B ⥤ B} (β : R ⟶ 𝟭 B) {Z X Y P : B}
    {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P} (hp : IsPushout f g inl inr) :
    (ofPreradical β).IsStrongPushout f g inl inr :=
  ⟨hp, fun W h φ ψ hEq ↦ by
    have h1 := ((ofPreradical β).congr_eq_iff_heq
      (by rw [← Category.assoc, hp.w, Category.assoc])).2 hEq
    exact ⟨⟨hp.desc φ.val ψ.val (by simpa using congrArg Subtype.val h1),
        hp.hom_ext (by simp [φ.property]) (by simp [ψ.property])⟩,
      ⟨Subtype.ext (by simp), Subtype.ext (by simp)⟩, fun l ⟨a, b⟩ ↦ Subtype.ext (hp.hom_ext
        (by simpa using congrArg Subtype.val a) (by simpa using congrArg Subtype.val b))⟩⟩
end Existence
end NullhomotopyStructure

namespace Adjunction.Triple
open NullhomotopyStructure Limits
section Existence
universe v₁ v₂ u₁ u₂
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
variable {C D : B ⥤ A} {U : A ⥤ B} (t : CategoryTheory.Adjunction.Triple C U D)
  [U.Full] [U.Faithful]

/-- Explicit pullback strong `(ofPreradical t.adj₂.counit)`-homotopy kernel of `g : X ⟶ Y`. -/
theorem isStrongHomotopyKernel_ofPreradical_pullback [HasPullbacks B] {X Y : B} (g : X ⟶ Y) :
    (ofPreradical t.adj₂.counit).IsStrongHomotopyKernel (pullback.fst g (t.adj₂.counit.app Y)) g
      ((ofPreradical t.adj₂.counit).congr (by simp [pullback.condition] :
          pullback.snd g (t.adj₂.counit.app Y) ≫ t.adj₂.counit.app Y ≫ 𝟙 Y =
            pullback.fst g (t.adj₂.counit.app Y) ≫ g)
        ((ofPreradical t.adj₂.counit).whiskerLeft (pullback.snd g (t.adj₂.counit.app Y))
          (⟨𝟙 _, by simp⟩ : (ofPreradical t.adj₂.counit).hom (t.adj₂.counit.app Y ≫ 𝟙 Y)))) := by
  have : ∀ Z : B, IsIso (t.adj₂.toComonad.δ.app Z) :=
    fun _ ↦ by dsimp [CategoryTheory.Adjunction.toComonad]; infer_instance
  have : IsIso t.adj₂.toComonad.δ := NatIso.isIso_of_isIso_app _
  exact IsStrongHomotopyKernel.of_isStrongPullback
    (isStrongHomotopyKernel_comonad_id t.adj₂.toComonad Y)
    ((isStrongPullback_iff_of_iso (precoradicalIsoPreradical t) _ _ _ _).1
      (isStrongPullback_ofPrecoradical t.adj₁.unit
        (IsPullback.of_hasPullback g (t.adj₂.counit.app Y)).flip))

/-- Under `[HasPullbacks B]`, `ofPreradical t.adj₂.counit` has all strong homotopy kernels. -/
theorem exists_isStrongHomotopyKernel_ofPreradical [HasPullbacks B] {X Y : B} (g : X ⟶ Y) :
    ∃ (N : B) (n : N ⟶ X) (ν : (ofPreradical t.adj₂.counit).hom (n ≫ g)),
      (ofPreradical t.adj₂.counit).IsStrongHomotopyKernel n g ν :=
  ⟨_, _, _, isStrongHomotopyKernel_ofPreradical_pullback t g⟩
/-- Under `[HasPullbacks B]`, `ofPrecoradical t.adj₁.unit` has all strong homotopy kernels. -/
theorem exists_isStrongHomotopyKernel_ofPrecoradical [HasPullbacks B] {X Y : B} (g : X ⟶ Y) :
    ∃ (N : B) (n : N ⟶ X) (ν : (ofPrecoradical t.adj₁.unit).hom (n ≫ g)),
      (ofPrecoradical t.adj₁.unit).IsStrongHomotopyKernel n g ν :=
  let ⟨N, n, _, hs⟩ := exists_isStrongHomotopyKernel_ofPreradical t g
  ⟨N, n, _, hs.of_iso (precoradicalIsoPreradical t).symm⟩
/-- Under `[HasPullbacks B]`, `ofBipreradical t.adj₁.unit t.adj₂.counit` has strong kernels. -/
theorem exists_isStrongHomotopyKernel_ofBipreradical [HasPullbacks B] {X Y : B} (g : X ⟶ Y) :
    ∃ (N : B) (n : N ⟶ X) (ν : (ofBipreradical t.adj₁.unit t.adj₂.counit).hom (n ≫ g)),
      (ofBipreradical t.adj₁.unit t.adj₂.counit).IsStrongHomotopyKernel n g ν :=
  let ⟨N, n, _, hs⟩ := exists_isStrongHomotopyKernel_ofPreradical t g
  ⟨N, n, _, hs.of_iso (bipreradicalIsoPreradical t).symm⟩

/-- Explicit pushout strong `(ofPrecoradical t.adj₁.unit)`-homotopy cokernel of `g : X ⟶ Y`. -/
theorem isStrongHomotopyCokernel_ofPrecoradical_pushout [HasPushouts B] {X Y : B} (g : X ⟶ Y) :
    (ofPrecoradical t.adj₁.unit).IsStrongHomotopyCokernel g (pushout.inl g (t.adj₁.unit.app X))
      ((ofPrecoradical t.adj₁.unit).congr (by simp [pushout.condition] :
          (𝟙 X ≫ t.adj₁.unit.app X) ≫ pushout.inr g (t.adj₁.unit.app X) =
            g ≫ pushout.inl g (t.adj₁.unit.app X))
        ((ofPrecoradical t.adj₁.unit).whiskerRight (⟨𝟙 _, by simp⟩ :
            (ofPrecoradical t.adj₁.unit).hom (𝟙 X ≫ t.adj₁.unit.app X))
          (pushout.inr g (t.adj₁.unit.app X)))) := by
  have : ∀ Z : B, IsIso (t.adj₁.toMonad.μ.app Z) :=
    fun _ ↦ by dsimp [CategoryTheory.Adjunction.toMonad]; infer_instance
  have : IsIso t.adj₁.toMonad.μ := NatIso.isIso_of_isIso_app _
  exact IsStrongHomotopyCokernel.of_isStrongPushout
    (isStrongHomotopyCokernel_monad_id t.adj₁.toMonad X)
    ((isStrongPushout_iff_of_iso (precoradicalIsoPreradical t).symm _ _ _ _).1
      (isStrongPushout_ofPreradical t.adj₂.counit
        (IsPushout.of_hasPushout g (t.adj₁.unit.app X))))

/-- Under `[HasPushouts B]`, `ofPrecoradical t.adj₁.unit` has all strong homotopy cokernels. -/
theorem exists_isStrongHomotopyCokernel_ofPrecoradical [HasPushouts B] {X Y : B} (g : X ⟶ Y) :
    ∃ (Q : B) (q : Y ⟶ Q) (θ : (ofPrecoradical t.adj₁.unit).hom (g ≫ q)),
      (ofPrecoradical t.adj₁.unit).IsStrongHomotopyCokernel g q θ :=
  ⟨_, _, _, isStrongHomotopyCokernel_ofPrecoradical_pushout t g⟩
/-- Under `[HasPushouts B]`, `ofPreradical t.adj₂.counit` has all strong homotopy cokernels. -/
theorem exists_isStrongHomotopyCokernel_ofPreradical [HasPushouts B] {X Y : B} (g : X ⟶ Y) :
    ∃ (Q : B) (q : Y ⟶ Q) (θ : (ofPreradical t.adj₂.counit).hom (g ≫ q)),
      (ofPreradical t.adj₂.counit).IsStrongHomotopyCokernel g q θ :=
  let ⟨Q, q, _, hs⟩ := exists_isStrongHomotopyCokernel_ofPrecoradical t g
  ⟨Q, q, _, hs.of_iso (precoradicalIsoPreradical t)⟩
/-- Under `[HasPushouts B]`, `ofBipreradical t.adj₁.unit t.adj₂.counit` has strong cokernels. -/
theorem exists_isStrongHomotopyCokernel_ofBipreradical [HasPushouts B] {X Y : B} (g : X ⟶ Y) :
    ∃ (Q : B) (q : Y ⟶ Q) (θ : (ofBipreradical t.adj₁.unit t.adj₂.counit).hom (g ≫ q)),
      (ofBipreradical t.adj₁.unit t.adj₂.counit).IsStrongHomotopyCokernel g q θ :=
  let ⟨Q, q, _, hs⟩ := exists_isStrongHomotopyCokernel_ofPrecoradical t g
  ⟨Q, q, _, hs.of_iso (bipreradicalIsoPrecoradical t).symm⟩
end Existence
end Adjunction.Triple

namespace Arrow
section Existence
universe v u
variable {A : Type u} [Category.{v} A]

@[simp] lemma nullhomotopyStructure_congr_val {x y : CategoryTheory.Arrow A} {sq₁ sq₂ : x ⟶ y}
    (e : sq₁ = sq₂) (d : (nullhomotopyStructure A).hom sq₁) :
    ((nullhomotopyStructure A).congr e d).val = d.val := by subst e; rfl
@[simp] lemma nullhomotopyStructure_whiskerLeft_val {w x y : CategoryTheory.Arrow A} {sq : x ⟶ y}
    (sq₁ : w ⟶ x) (d : (nullhomotopyStructure A).hom sq) :
    ((nullhomotopyStructure A).whiskerLeft sq₁ d).val = sq₁.right ≫ d.val := by
  simp [NullhomotopyStructure.whiskerLeft_def]
@[simp] lemma nullhomotopyStructure_whiskerRight_val {x y z : CategoryTheory.Arrow A}
    {sq : x ⟶ y} (d : (nullhomotopyStructure A).hom sq) (sq₂ : y ⟶ z) :
    ((nullhomotopyStructure A).whiskerRight d sq₂).val = d.val ≫ sq₂.left := by
  simp [NullhomotopyStructure.whiskerRight_def]

/-- Explicit levelwise strong `(Arrow.nullhomotopyStructure A)`-kernel of `sq : x ⟶ y` from any
pullback `P` of `sq.right` and `y.hom` in `A`. -/
theorem isStrongHomotopyKernel_of_isPullback {x y : CategoryTheory.Arrow A} (sq : x ⟶ y) {P : A}
    {y' : P ⟶ x.right} {sq₀' : P ⟶ y.left} (hp : IsPullback y' sq₀' sq.right y.hom) :
    (nullhomotopyStructure A).IsStrongHomotopyKernel
      (CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (hp.lift x.hom sq.left sq.w.symm))
        (g := x) (𝟙 x.left) y' (by simp [hp.lift_fst]))
      sq ⟨sq₀', ⟨by simp, by simp [hp.w]⟩⟩ := by
  let n := CategoryTheory.Arrow.homMk
    (f := CategoryTheory.Arrow.mk (hp.lift x.hom sq.left sq.w.symm)) (g := x)
    (𝟙 x.left) y' (by simp [hp.lift_fst])
  refine ⟨fun w f φ ↦ ?_, fun w f φ hφ ↦ ?_⟩
  · let f₀' := hp.lift f.right φ.val (by simp [φ.property.2])
    let f' : w ⟶ CategoryTheory.Arrow.mk (hp.lift x.hom sq.left sq.w.symm) :=
      CategoryTheory.Arrow.homMk f.left f₀'
        (hp.hom_ext (by simp [f₀']) (by simp [f₀', φ.property.1]))
    have hf' : f' ≫ n = f :=
      CategoryTheory.Arrow.hom_ext _ _ (by simp [f', n]) (by simp [f', f₀', n])
    refine ⟨f', ⟨hf', ((nullhomotopyStructure A).congr_eq_iff_heq (by rw [← Category.assoc,
      hf'])).1 <| Subtype.ext <| by rw [nullhomotopyStructure_congr_val,
        nullhomotopyStructure_whiskerLeft_val]; simp [f', f₀']⟩, fun u ⟨hu, hφ'⟩ ↦ ?_⟩
    have hc := congrArg Subtype.val
      (((nullhomotopyStructure A).congr_eq_iff_heq (by rw [← Category.assoc, hu])).2 hφ')
    rw [nullhomotopyStructure_congr_val, nullhomotopyStructure_whiskerLeft_val] at hc
    exact CategoryTheory.Arrow.hom_ext _ _
      (by simpa [f'] using congrArg CategoryTheory.Arrow.Hom.left hu)
      (hp.hom_ext (by simpa [f', f₀'] using congrArg CategoryTheory.Arrow.Hom.right hu)
        (by simpa [f', f₀'] using hc))
  · have hc := congrArg Subtype.val
      (((nullhomotopyStructure A).congr_eq_iff_heq (Category.assoc _ _ _)).2 hφ)
    rw [nullhomotopyStructure_congr_val, nullhomotopyStructure_whiskerRight_val,
      nullhomotopyStructure_whiskerLeft_val] at hc
    exact ⟨⟨φ.val, ⟨by simpa using φ.property.1,
        hp.hom_ext (by simpa using φ.property.2) (by simpa using hc)⟩⟩,
      Subtype.ext (by simp), fun φ' h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩

/-- If `A` has pullbacks, `Arrow A` has all strong `(Arrow.nullhomotopyStructure A)`-kernels. -/
theorem exists_isStrongHomotopyKernel [Limits.HasPullbacks A] {x y : CategoryTheory.Arrow A}
    (sq : x ⟶ y) :
    ∃ (N : CategoryTheory.Arrow A) (n : N ⟶ x) (ν : (nullhomotopyStructure A).hom (n ≫ sq)),
      (nullhomotopyStructure A).IsStrongHomotopyKernel n sq ν :=
  ⟨_, _, _, isStrongHomotopyKernel_of_isPullback sq (IsPullback.of_hasPullback sq.right y.hom)⟩

/-- Explicit levelwise strong `(Arrow.nullhomotopyStructure A)`-cokernel of `sq : x ⟶ y` from
any pushout `Q` of `x.hom` and `sq.left` in `A`. -/
theorem isStrongHomotopyCokernel_of_isPushout {x y : CategoryTheory.Arrow A} (sq : x ⟶ y) {Q : A}
    {sq' : x.right ⟶ Q} {x' : y.left ⟶ Q} (hp : IsPushout x.hom sq.left sq' x') :
    (nullhomotopyStructure A).IsStrongHomotopyCokernel sq
      (CategoryTheory.Arrow.homMk (f := y)
        (g := CategoryTheory.Arrow.mk (hp.desc sq.right y.hom sq.w.symm))
        x' (𝟙 y.right) (by simp [hp.inr_desc]))
      ⟨sq', ⟨by simp [hp.w], by simp⟩⟩ := by
  let q := CategoryTheory.Arrow.homMk (f := y)
    (g := CategoryTheory.Arrow.mk (hp.desc sq.right y.hom sq.w.symm))
    x' (𝟙 y.right) (by simp [hp.inr_desc])
  refine ⟨fun z h ψ ↦ ?_, fun z h ψ eψ ↦ ?_⟩
  · let h₀' := hp.desc ψ.val h.left (by simp [ψ.property.1])
    let h' : CategoryTheory.Arrow.mk (hp.desc sq.right y.hom sq.w.symm) ⟶ z :=
      CategoryTheory.Arrow.homMk h₀' h.right
        (hp.hom_ext (by simp [h₀', ψ.property.2]) (by simp [h₀']))
    have hh' : q ≫ h' = h :=
      CategoryTheory.Arrow.hom_ext _ _ (by simp [h', h₀', q]) (by simp [h', q])
    refine ⟨h', ⟨hh', ((nullhomotopyStructure A).congr_eq_iff_heq (by rw [Category.assoc,
      hh'])).1 <| Subtype.ext <| by rw [nullhomotopyStructure_congr_val,
        nullhomotopyStructure_whiskerRight_val]; simp [h', h₀']⟩, fun u ⟨hu, hψ'⟩ ↦ ?_⟩
    have hc := congrArg Subtype.val
      (((nullhomotopyStructure A).congr_eq_iff_heq (by rw [Category.assoc, hu])).2 hψ')
    rw [nullhomotopyStructure_congr_val, nullhomotopyStructure_whiskerRight_val] at hc
    exact CategoryTheory.Arrow.hom_ext _ _ (hp.hom_ext (by simpa [h', h₀'] using hc)
      (by simpa [h', h₀'] using congrArg CategoryTheory.Arrow.Hom.left hu))
      (by simpa [h'] using congrArg CategoryTheory.Arrow.Hom.right hu)
  · have hc := congrArg Subtype.val
      (((nullhomotopyStructure A).congr_eq_iff_heq (Category.assoc _ _ _).symm).2 eψ)
    rw [nullhomotopyStructure_congr_val, nullhomotopyStructure_whiskerLeft_val,
      nullhomotopyStructure_whiskerRight_val] at hc
    exact ⟨⟨ψ.val, ⟨hp.hom_ext (by simpa [← Category.assoc, hp.inl_desc] using hc)
        (by simpa [← Category.assoc, hp.inr_desc] using ψ.property.1),
        by simpa using ψ.property.2⟩⟩,
      Subtype.ext (by simp), fun ψ' h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩

/-- If `A` has pushouts, `Arrow A` has all strong `(Arrow.nullhomotopyStructure A)`-cokernels.
-/
theorem exists_isStrongHomotopyCokernel [Limits.HasPushouts A] {x y : CategoryTheory.Arrow A}
    (sq : x ⟶ y) :
    ∃ (Q : CategoryTheory.Arrow A) (q : y ⟶ Q) (θ : (nullhomotopyStructure A).hom (sq ≫ q)),
      (nullhomotopyStructure A).IsStrongHomotopyCokernel sq q θ :=
  ⟨_, _, _, isStrongHomotopyCokernel_of_isPushout sq (IsPushout.of_hasPushout x.hom sq.left)⟩

/-- For any composable pair `g : X ⟶ Y`, `h : Y ⟶ Z` in `A`, `(Arrow.mk g, (𝟙 X, h), 𝟙 Y)`
is a strong `(Arrow.nullhomotopyStructure A)`-kernel of `(g, 𝟙 Z)`. -/
theorem isStrongHomotopyKernel_composablePair {X Y Z : A} (g : X ⟶ Y) (h : Y ⟶ Z) :
    (nullhomotopyStructure A).IsStrongHomotopyKernel
      (CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk g)
        (g := CategoryTheory.Arrow.mk (g ≫ h)) (𝟙 X) h (by simp))
      (CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (g ≫ h))
        (g := CategoryTheory.Arrow.mk h) g (𝟙 Z) (by simp))
      ⟨𝟙 Y, ⟨by simp, by simp⟩⟩ := by
  let sq := CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (g ≫ h))
    (g := CategoryTheory.Arrow.mk h) g (𝟙 Z) (by simp)
  let n₀ := CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk g)
    (g := CategoryTheory.Arrow.mk (g ≫ h)) (𝟙 X) h (by simp)
  have hp : IsPullback h (𝟙 Y) (𝟙 Z) h := IsPullback.of_id_snd
  let g' := hp.lift (g ≫ h) g (by simp)
  have hg : g' = g := by simpa using hp.lift_snd (g ≫ h) g (by simp)
  let n₁ := CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk g')
    (g := CategoryTheory.Arrow.mk (g ≫ h)) (𝟙 X) h (by simp [g', hg])
  let e := CategoryTheory.Arrow.isoMk (f := CategoryTheory.Arrow.mk g)
    (g := CategoryTheory.Arrow.mk g') (Iso.refl X) (Iso.refl Y) (by simp [hg])
  have heq_hom : e.hom ≫ n₁ = n₀ := by apply CategoryTheory.Arrow.hom_ext <;> simp [e, n₁, n₀]
  refine ((isStrongHomotopyKernel_of_isPullback sq hp).of_iso_left e).congr_eq heq_hom rfl
    (((nullhomotopyStructure A).congr_eq_iff_heq
      (CategoryTheory.Arrow.hom_ext _ _ (by simp [e, sq]) (by simp [e, sq]))).1
        (Subtype.ext ?_))
  rw [nullhomotopyStructure_congr_val, nullhomotopyStructure_congr_val,
    nullhomotopyStructure_whiskerLeft_val]; simp [e]

/-- For any composable pair `g : X ⟶ Y`, `h : Y ⟶ Z` in `A`, `(Arrow.mk h, (g, 𝟙 Z), 𝟙 Y)`
is a strong `(Arrow.nullhomotopyStructure A)`-cokernel of `(𝟙 X, h)`. -/
theorem isStrongHomotopyCokernel_composablePair {X Y Z : A} (g : X ⟶ Y) (h : Y ⟶ Z) :
    (nullhomotopyStructure A).IsStrongHomotopyCokernel
      (CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk g)
        (g := CategoryTheory.Arrow.mk (g ≫ h)) (𝟙 X) h (by simp))
      (CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (g ≫ h))
        (g := CategoryTheory.Arrow.mk h) g (𝟙 Z) (by simp))
      ⟨𝟙 Y, ⟨by simp, by simp⟩⟩ := by
  let sq := CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk g)
    (g := CategoryTheory.Arrow.mk (g ≫ h)) (𝟙 X) h (by simp)
  let q₀ := CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (g ≫ h))
    (g := CategoryTheory.Arrow.mk h) g (𝟙 Z) (by simp)
  have hp : IsPushout g (𝟙 X) (𝟙 Y) g := (IsPushout.of_id_fst (f := g)).flip
  let h' := hp.desc h (g ≫ h) (by simp)
  have hh : h' = h := by rw [← Category.id_comp h']; exact hp.inl_desc h (g ≫ h) (by simp)
  let q₁ := CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk (g ≫ h))
    (g := CategoryTheory.Arrow.mk h') g (𝟙 Z) (by simp [h', hh])
  let e := CategoryTheory.Arrow.isoMk (f := CategoryTheory.Arrow.mk h')
    (g := CategoryTheory.Arrow.mk h) (Iso.refl Y) (Iso.refl Z) (by simp [hh])
  have heq_hom : q₁ ≫ e.hom = q₀ := by apply CategoryTheory.Arrow.hom_ext <;> simp [e, q₁, q₀]
  refine ((isStrongHomotopyCokernel_of_isPushout sq hp).of_iso_right e).congr_eq heq_hom
    (((nullhomotopyStructure A).congr_eq_iff_heq
      (CategoryTheory.Arrow.hom_ext _ _ (by simp [e, sq]) (by simp [e, sq]))).1
        (Subtype.ext ?_))
  rw [nullhomotopyStructure_congr_val, nullhomotopyStructure_congr_val,
    nullhomotopyStructure_whiskerRight_val]; simp [e]
end Existence
end Arrow

/-! ## Invertibility under fully faithful adjoints -/

namespace Adjunction
section HomotopyInvertibility
open NullhomotopyStructure
universe v₁ v₂ u₁ u₂
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- **`LemmaIso` (cokernel half)**: for `adj : C ⊣ U` with `[U.Full] [U.Faithful]`, if
`q : Y ⟶ Q` is part of an `(ofPrecoradical adj.unit)`-cokernel of `g`, then `IsIso (C.map q)`.
-/
theorem isIso_map_of_isHomotopyCokernel {C : B ⥤ A} {U : A ⥤ B} (adj : C ⊣ U)
    [U.Full] [U.Faithful] {X Y Q : B} {g : X ⟶ Y} {q : Y ⟶ Q}
    {θ : (ofPrecoradical adj.unit).hom (g ≫ q)}
    (hq : (ofPrecoradical adj.unit).IsHomotopyCokernel g q θ) : IsIso (C.map q) := by
  let ψ : (ofPrecoradical adj.unit).hom (g ≫ adj.unit.app Y) :=
    ⟨U.map (C.map g), (adj.unit.naturality g).symm⟩
  let h := hq.desc (adj.unit.app Y) ψ
  have hθh : θ.val ≫ h = U.map (C.map g) := by
    simpa using congrArg Subtype.val (hq.congr_whiskerRight_desc (adj.unit.app Y) ψ)
  let r : C.obj Q ⟶ C.obj Y := C.map h ≫ adj.counit.app (C.obj Y)
  have hqr : C.map q ≫ r = 𝟙 (C.obj Y) := by
    rw [← Category.assoc, ← C.map_comp, hq.comp_desc, adj.left_triangle_components]
  have hunitX : U.map (C.map (adj.unit.app X)) = adj.unit.app (U.obj (C.obj X)) :=
    (cancel_mono (U.map (adj.counit.app (C.obj X)))).1 <| by
      simp [← U.map_comp, adj.right_triangle_components]
  have hEq : h ≫ U.map (C.map q) = adj.unit.app Q := by
    refine hq.hom_ext_congr
      (by rw [← Category.assoc, hq.comp_desc]; exact (adj.unit.naturality q).symm) (Subtype.ext ?_)
    rw [ofPrecoradical_congr_val, ofPrecoradical_whiskerRight_val, ← Category.assoc, hθh,
      ofPrecoradical_whiskerRight_val, ← U.map_comp, ← C.map_comp]
    conv_lhs => rw [← θ.property]
    rw [C.map_comp, U.map_comp, hunitX]; exact (adj.unit.naturality θ.val).symm
  have : IsIso (C.map (adj.unit.app Q) ≫ adj.counit.app (C.obj Q)) :=
    (adj.left_triangle_components Q).symm ▸ IsIso.id _
  have := IsIso.of_isIso_comp_right (C.map (adj.unit.app Q)) (adj.counit.app (C.obj Q))
  have hCUeq : C.map (U.map (C.map q)) ≫ C.map (U.map r) = 𝟙 (C.obj ((C ⋙ U).obj Y)) := by
    rw [← C.map_comp, ← U.map_comp, hqr, U.map_id, C.map_id]; rfl
  have hCUepi : (inv (C.map (adj.unit.app Q)) ≫ C.map h) ≫ C.map (U.map (C.map q)) = 𝟙 _ := by
    rw [Category.assoc, ← C.map_comp, hEq, IsIso.inv_hom_id]
  have hcb : inv (C.map (adj.unit.app Q)) ≫ C.map h = C.map (U.map r) := by
    rw [← Category.comp_id (inv _ ≫ _), ← hCUeq, ← Category.assoc, hCUepi, Category.id_comp]
  have : IsIso (C.map (U.map (C.map q))) := ⟨⟨C.map (U.map r), hCUeq, hcb ▸ hCUepi⟩⟩
  have : IsIso (adj.counit.app (C.obj Y) ≫ C.map q) := by
    simpa [← adj.counit.naturality (C.map q)] using
      (inferInstance : IsIso (C.map (U.map (C.map q)) ≫ adj.counit.app (C.obj Q)))
  exact IsIso.of_isIso_comp_left (adj.counit.app (C.obj Y)) (C.map q)

/-- **`LemmaIso` (kernel half)**: for `adj : U ⊣ D` with `[U.Full] [U.Faithful]`, if
`n : N ⟶ X` is part of an `(ofPreradical adj.counit)`-kernel of `g`, then `IsIso (D.map n)`. -/
theorem isIso_map_of_isHomotopyKernel {U : A ⥤ B} {D : B ⥤ A} (adj : U ⊣ D)
    [U.Full] [U.Faithful] {N X Y : B} {n : N ⟶ X} {g : X ⟶ Y}
    {ν : (ofPreradical adj.counit).hom (n ≫ g)}
    (hn : (ofPreradical adj.counit).IsHomotopyKernel n g ν) : IsIso (D.map n) := by
  let e : (ofPreradical adj.counit).op ≅ ofPrecoradical adj.op.unit :=
    isoOfEquiv (fun _ _ _ ↦ ⟨fun φ ↦ ⟨φ.val.op, Quiver.Hom.unop_inj φ.property⟩,
      fun ψ ↦ ⟨ψ.val.unop, Quiver.Hom.op_inj ψ.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)
      (fun _ _ _ _ _ _ _ _ ↦ Subtype.ext <| by
        change ((ofPreradical adj.counit).congr _ _).val.op = _; simp [Category.assoc])
  have hc : (ofPreradical adj.counit).op.IsHomotopyCokernel g.op n.op ν := fun W f φ ↦ by
    obtain ⟨u, ⟨hu, hφ⟩, huq⟩ := hn f.unop φ
    exact ⟨u.op, ⟨Quiver.Hom.unop_inj hu, by simpa using hφ⟩, fun v ⟨hv, hvφ⟩ ↦
      Quiver.Hom.unop_inj (huq v.unop ⟨Quiver.Hom.op_inj hv, by simpa using hvφ⟩)⟩
  have : IsIso (D.map n).op :=
    isIso_map_of_isHomotopyCokernel adj.op (IsHomotopyCokernel.of_iso e hc)
  exact isIso_of_op (D.map n)
end HomotopyInvertibility
end Adjunction

namespace Arrow
section HomotopyInvertibility
universe v u
variable {A : Type u} [Category.{v} A]

/-- Every `(Arrow.nullhomotopyStructure A)`-cokernel `q` in `Arrow A` has `IsIso q.right`. -/
theorem isIso_right_of_isHomotopyCokernel {x y qObj : CategoryTheory.Arrow A} {g : x ⟶ y}
    {q : y ⟶ qObj} {θ : (nullhomotopyStructure A).hom (g ≫ q)}
    (hq : (nullhomotopyStructure A).IsHomotopyCokernel g q θ) : IsIso q.right :=
  Adjunction.isIso_map_of_isHomotopyCokernel (rightFuncIdAdj A)
    (hq.of_iso (nullhomotopyStructureIsoPrecoradical A))
/-- Every `(Arrow.nullhomotopyStructure A)`-kernel `n` in `Arrow A` has `IsIso n.left`. -/
theorem isIso_left_of_isHomotopyKernel {nObj x y : CategoryTheory.Arrow A} {n : nObj ⟶ x}
    {g : x ⟶ y} {ν : (nullhomotopyStructure A).hom (n ≫ g)}
    (hn : (nullhomotopyStructure A).IsHomotopyKernel n g ν) : IsIso n.left :=
  Adjunction.isIso_map_of_isHomotopyKernel (idLeftFuncAdj A)
    (hn.of_iso (nullhomotopyStructureIsoPreradical A))
end HomotopyInvertibility
end Arrow

/-! ## Non-vacuity and non-tautology witnesses in `Arrow Type` -/

section Witnesses

private lemma false_of_arrow_pt_id (d : (Arrow.nullhomotopyStructure Type).hom
    (𝟙 (CategoryTheory.Arrow.mk (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit))))) : False :=
  have h0 : ∀ b : Bool, d.val PUnit.unit = b := fun b ↦
    congrArg (fun f : Bool ⟶ Bool ↦ f b) d.property.1
  Bool.false_ne_true ((h0 false).symm.trans (h0 true))

/-- In `Arrow Type` equipped with `Arrow.nullhomotopyStructure Type`, there exist both a
`Θ`-trivial object and a non-`Θ`-trivial object (with `[Nontrivial]` domains). -/
theorem exists_trivialObj_and_not_arrow_type :
    ∃ x y : CategoryTheory.Arrow Type, Nontrivial x.left ∧ Nontrivial y.left ∧
      (Arrow.nullhomotopyStructure Type).trivialObj x ∧
      ¬ (Arrow.nullhomotopyStructure Type).trivialObj y :=
  ⟨CategoryTheory.Arrow.mk (TypeCat.ofHom (id : Bool → Bool)),
    CategoryTheory.Arrow.mk (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit)),
    inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    ⟨⟨𝟙 Bool, ⟨rfl, rfl⟩⟩⟩, fun ⟨d⟩ ↦ false_of_arrow_pt_id d⟩

/-- In `Arrow Type` equipped with `Arrow.nullhomotopyStructure Type`, there exist both a
`Θ`-orthogonal pair and a non-`Θ`-orthogonal pair (with `[Nontrivial]` objects). -/
theorem exists_isOrthogonal_and_not_arrow_type :
    ∃ t₁ f₁ t₂ f₂ : CategoryTheory.Arrow Type, Nontrivial t₁.left ∧ Nontrivial f₂.left ∧
      (Arrow.nullhomotopyStructure Type).IsOrthogonal t₁ f₁ ∧
      ¬ (Arrow.nullhomotopyStructure Type).IsOrthogonal t₂ f₂ := by
  let bId : CategoryTheory.Arrow Type := CategoryTheory.Arrow.mk (TypeCat.ofHom (id : Bool → Bool))
  let bPt : CategoryTheory.Arrow Type :=
    CategoryTheory.Arrow.mk (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit))
  refine ⟨bId, bPt, bPt, bPt, inferInstanceAs (Nontrivial Bool),
    inferInstanceAs (Nontrivial Bool), fun sq ↦ ⟨⟨⟨sq.left, ⟨rfl, by ext _; rfl⟩⟩⟩,
      ⟨fun d₁ d₂ ↦ Subtype.ext (d₁.property.1.trans d₂.property.1.symm)⟩⟩,
    fun hO ↦ let ⟨d⟩ := hO.nonempty (𝟙 bPt); false_of_arrow_pt_id d⟩
end Witnesses

end PaperLib.CategoryTheory
