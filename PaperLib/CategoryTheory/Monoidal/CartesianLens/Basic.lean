module

public import PaperLib.CategoryTheory.Monoidal.MonoidalContextTheory.Classification

/-!
# Asymmetric Cartesian Lenses and Behavioral Lens Laws

An asymmetric (monomorphic) cartesian lens `CartesianLens C V S` from view object `V` to global
source state `S` in a cartesian monoidal category `C` consists of a forward readout morphism
`get : S ⟶ V` and a backward update morphism `put : S ⊗ V ⟶ S`. Ordering parameters as `(V, S)`
makes sequential composition `f.comp g : CartesianLens C V V''` for `f : CartesianLens C V V'` and
`g : CartesianLens C V' V''` compose in covariant categorical order on views (contravariantly to
`ConcreteLens.comp` and `Optic.comp` on global states).

This module develops the foundational algebra and behavioral law hierarchy of asymmetric cartesian
lenses:

1. **Carrier, bridges, and sequential operations**: `CartesianLens`, equivalences `equivProd`,
   `equivConcreteLens`, and `equivOptic`, sequential identity `CartesianLens.id`, composition
   `CartesianLens.comp` with unitality and associativity, isomorphism lenses `CartesianLens.ofIso`,
   and binary product coordinate projections `CartesianLens.sndProj` and `CartesianLens.fstProj`.
2. **Behavioral lens laws and characterizations**: `IsPutGet`, `IsGetPut`, `IsPutPut`, and the
   composite classes `IsWellBehaved`, `IsPutGetPutPut`, and `IsVeryWellBehaved`, together with
   generalized-element (`lift`) rewrite lemmas, `.of_lift` constructors, and pointwise `Type u`
   characterizations via `CartesianLens.mkType`.
3. **Closure properties and strictness witnesses**: `IsVeryWellBehaved` instances for `id`,
   `ofIso`, `sndProj`, and `fstProj`; closure of `IsPutGet`, `IsGetPut`, `IsWellBehaved`,
   `IsPutGetPutPut` (without `IsGetPut`), and `IsVeryWellBehaved` under `CartesianLens.comp`; and
   concrete separation witnesses in `Type` separating all behavioral law combinations and showing
   that `IsPutPut` alone is not closed under composition without `IsPutGet`.

All proofs use only standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.CartesianLens`, `PaperLib.CategoryTheory.CartesianLens.equivProd`,
  `PaperLib.CategoryTheory.CartesianLens.equivConcreteLens`,
  `PaperLib.CategoryTheory.CartesianLens.equivOptic`.
- `PaperLib.CategoryTheory.CartesianLens.id`, `PaperLib.CategoryTheory.CartesianLens.comp`,
  `PaperLib.CategoryTheory.CartesianLens.ofIso`, `PaperLib.CategoryTheory.CartesianLens.sndProj`,
  `PaperLib.CategoryTheory.CartesianLens.fstProj`.
- `PaperLib.CategoryTheory.CartesianLens.IsPutGet`,
  `PaperLib.CategoryTheory.CartesianLens.IsGetPut`,
  `PaperLib.CategoryTheory.CartesianLens.IsPutPut`,
  `PaperLib.CategoryTheory.CartesianLens.IsWellBehaved`,
  `PaperLib.CategoryTheory.CartesianLens.IsPutGetPutPut`,
  `PaperLib.CategoryTheory.CartesianLens.IsVeryWellBehaved`.
- `PaperLib.CategoryTheory.CartesianLens.mkType`,
  `PaperLib.CategoryTheory.CartesianLens.constGetIdPutLens`,
  `PaperLib.CategoryTheory.CartesianLens.counterBumpLens`,
  `PaperLib.CategoryTheory.CartesianLens.changeCounterLens`,
  `PaperLib.CategoryTheory.CartesianLens.resetCounterLens`,
  `PaperLib.CategoryTheory.CartesianLens.fin3StepCounterLens`,
  `PaperLib.CategoryTheory.CartesianLens.fin3ChangeCounterLens`,
  `PaperLib.CategoryTheory.CartesianLens.boolWriteFlagLens`,
  `PaperLib.CategoryTheory.CartesianLens.putPutFlipLeft`,
  `PaperLib.CategoryTheory.CartesianLens.putPutFlipRight`.

## Main results

- Category laws and optic compatibility: `PaperLib.CategoryTheory.CartesianLens.id_comp`,
  `PaperLib.CategoryTheory.CartesianLens.comp_id`,
  `PaperLib.CategoryTheory.CartesianLens.comp_assoc`,
  `PaperLib.CategoryTheory.CartesianLens.equivOptic_id`,
  `PaperLib.CategoryTheory.CartesianLens.equivOptic_comp`.
- Pointwise `Type u` characterizations: `PaperLib.CategoryTheory.CartesianLens.isPutGet_type_iff`,
  `PaperLib.CategoryTheory.CartesianLens.isGetPut_type_iff`,
  `PaperLib.CategoryTheory.CartesianLens.isPutPut_type_iff`,
  `PaperLib.CategoryTheory.CartesianLens.isWellBehaved_type_iff`,
  `PaperLib.CategoryTheory.CartesianLens.isPutGetPutPut_type_iff`,
  `PaperLib.CategoryTheory.CartesianLens.isVeryWellBehaved_type_iff`.
- Compositional closure of behavioral laws and separation/non-closure witnesses:
  `PaperLib.CategoryTheory.CartesianLens.instIsVeryWellBehavedComp`,
  `PaperLib.CategoryTheory.CartesianLens.instIsPutGetPutPutComp`,
  `PaperLib.CategoryTheory.CartesianLens.not_isPutPut_comp_putPutFlip`,
  `PaperLib.CategoryTheory.CartesianLens.exists_isPutPut_not_isPutPut_comp`.

## References

- Mitchell Riley, *Categories of Optics* (2018), `doi:10.48550/arxiv.1809.00738`.
- Bryce Clarke, Derek Elkins, Jeremy Gibbons, Fosco Loregian, Bartosz Milewski, Emily Pillmore,
  and Mario Román, *Profunctor Optics, a Categorical Update*, Compositionality **6** (2024),
  `doi:10.32408/compositionality-6-1`.
- Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics
  **5**, Springer-Verlag, New York (1971), `doi:10.1007/978-1-4612-9839-7`.
- Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia of Mathematics and its Applications **50**, Cambridge University Press (1994),
  `doi:10.1017/cbo9780511525858`.
* Matt Wilson, *Categories of tagged lenses*, arXiv:2607.25706 (2026) (source licensed under CC
  BY 4.0).
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open CartesianMonoidalCategory MonoidalCategory

universe v u

/-! ### 1. Carrier and Equivalences -/

/-- An asymmetric (monomorphic) cartesian lens from view `V` to global state `S` in a cartesian
monoidal category `C`, consisting of a forward readout morphism `get : S ⟶ V` and a backward
update morphism `put : S ⊗ V ⟶ S`. -/
@[ext]
structure CartesianLens (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    (V S : C) : Type v where
  /-- Forward readout ("get") morphism `S ⟶ V` extracting the view from the global state. -/
  get : S ⟶ V
  /-- Backward update ("put") morphism `S ⊗ V ⟶ S` updating the global state with a new view. -/
  put : S ⊗ V ⟶ S

namespace CartesianLens

section Operations

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Equivalence between `CartesianLens C V S` and morphism pairs `(S ⟶ V) × (S ⊗ V ⟶ S)`. -/
@[expose, simps]
def equivProd (V S : C) : CartesianLens C V S ≃ (S ⟶ V) × (S ⊗ V ⟶ S) where
  toFun l := (l.get, l.put)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between asymmetric cartesian lenses `CartesianLens C V S` and monomorphic bimodal
concrete lenses `ConcreteLens C S S V V`. -/
@[expose, simps]
def equivConcreteLens (V S : C) : CartesianLens C V S ≃ ConcreteLens C S S V V where
  toFun l := ⟨l.get, l.put⟩
  invFun L := ⟨L.view, L.update⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between asymmetric cartesian lenses `CartesianLens C V S` and monomorphic cartesian
monoidal optics `Optic C S S V V`, via `equivConcreteLens` and `cartesianOpticEquivLens`. -/
@[expose]
def equivOptic (V S : C) : CartesianLens C V S ≃ Optic C S S V V :=
  (equivConcreteLens V S).trans (cartesianOpticEquivLens S S V V).symm

/-- Definitional unfolding of `equivOptic V S`. -/
lemma equivOptic_def (V S : C) :
    equivOptic V S = (equivConcreteLens V S).trans (cartesianOpticEquivLens S S V V).symm := rfl

/-- Explicit presentation of `equivOptic V S l` as `Optic.mk S (lift (𝟙 S) l.get) l.put`. -/
@[grind =]
lemma equivOptic_apply {V S : C} (l : CartesianLens C V S) :
    equivOptic V S l = Optic.mk S (lift (𝟙 S) l.get) l.put := rfl

/-- Evaluation of `(equivOptic V S).symm` on an optic representative `Optic.mk M l r`. -/
@[simp, grind =]
lemma equivOptic_symm_mk (V S M : C) (l : S ⟶ MonoidalLeftAction.actionObj M V)
    (r : MonoidalLeftAction.actionObj M V ⟶ S) :
    (equivOptic V S).symm (Optic.mk M l r) = ⟨l ≫ snd M V, ((l ≫ fst M V) ▷ V) ≫ r⟩ := rfl

/-! ### 2. Identity, Composition, Isomorphisms, and Product Projections -/

/-- The identity cartesian lens on `V`, with `get = 𝟙 V` and `put = snd V V`. -/
@[expose]
def id (V : C) : CartesianLens C V V := ⟨𝟙 V, snd V V⟩

/-- Definitional unfolding of `CartesianLens.id V`. -/
lemma id_def (V : C) : id V = ⟨𝟙 V, snd V V⟩ := rfl

/-- The readout morphism of `CartesianLens.id V` is `𝟙 V`. -/
@[simp, grind =] lemma id_get (V : C) : (id V).get = 𝟙 V := rfl

/-- The update morphism of `CartesianLens.id V` is `snd V V`. -/
@[simp, grind =] lemma id_put (V : C) : (id V).put = snd V V := rfl

/-- Sequential composition of cartesian lenses `f : CartesianLens C V V'` and
`g : CartesianLens C V' V''`, with readout `g.get ≫ f.get` and update
`lift (fst V'' V) ((g.get ▷ V) ≫ f.put) ≫ g.put`. -/
@[expose]
def comp {V V' V'' : C} (f : CartesianLens C V V') (g : CartesianLens C V' V'') :
    CartesianLens C V V'' :=
  ⟨g.get ≫ f.get, lift (fst V'' V) ((g.get ▷ V) ≫ f.put) ≫ g.put⟩

/-- Definitional unfolding of `CartesianLens.comp f g`. -/
lemma comp_def {V V' V'' : C} (f : CartesianLens C V V') (g : CartesianLens C V' V'') :
    f.comp g = ⟨g.get ≫ f.get, lift (fst V'' V) ((g.get ▷ V) ≫ f.put) ≫ g.put⟩ := rfl

/-- The readout morphism of `f.comp g` is `g.get ≫ f.get`. -/
@[simp, grind =]
lemma comp_get {V V' V'' : C} (f : CartesianLens C V V') (g : CartesianLens C V' V'') :
    (f.comp g).get = g.get ≫ f.get := rfl

/-- The update morphism of `f.comp g`. -/
@[simp, grind =]
lemma comp_put {V V' V'' : C} (f : CartesianLens C V V') (g : CartesianLens C V' V'') :
    (f.comp g).put = lift (fst V'' V) ((g.get ▷ V) ≫ f.put) ≫ g.put := rfl

/-- Generalized-element evaluation of `(f.comp g).put` against `lift s'' v`. -/
@[reassoc, grind =]
lemma lift_comp_put {V V' V'' : C} (f : CartesianLens C V V') (g : CartesianLens C V' V'')
    {Γ : C} (s'' : Γ ⟶ V'') (v : Γ ⟶ V) :
    lift s'' v ≫ (f.comp g).put = lift s'' (lift (s'' ≫ g.get) v ≫ f.put) ≫ g.put := by
  simp [comp_lift_assoc]

/-- Left unitality of sequential lens composition: `(id V).comp g = g`. -/
@[simp] lemma id_comp {V S : C} (g : CartesianLens C V S) : (id V).comp g = g := by ext <;> simp

/-- Right unitality of sequential lens composition: `f.comp (id S) = f`. -/
@[simp] lemma comp_id {V S : C} (f : CartesianLens C V S) : f.comp (id S) = f := by ext <;> simp

/-- Associativity of sequential lens composition. -/
lemma comp_assoc {V₁ V₂ V₃ V₄ : C} (f : CartesianLens C V₁ V₂) (g : CartesianLens C V₂ V₃)
    (h : CartesianLens C V₃ V₄) : (f.comp g).comp h = f.comp (g.comp h) := by
  ext
  · simp
  · simp only [comp_put, comp_get, comp_whiskerRight, Category.assoc, comp_lift_assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp

/-- `equivConcreteLens` sends `CartesianLens.id V` to `ConcreteLens.id V V`. -/
@[simp]
lemma equivConcreteLens_id (V : C) : equivConcreteLens V V (id V) = ConcreteLens.id V V := rfl

/-- `equivConcreteLens` contravariantly transports `CartesianLens.comp` to `ConcreteLens.comp`. -/
@[simp]
lemma equivConcreteLens_comp {V V' V'' : C} (f : CartesianLens C V V')
    (g : CartesianLens C V' V'') :
    equivConcreteLens V V'' (f.comp g) =
      ConcreteLens.comp (equivConcreteLens V' V'' g) (equivConcreteLens V V' f) := rfl

/-- `equivOptic` sends `CartesianLens.id V` to `Optic.id C V V`. -/
@[simp]
lemma equivOptic_id (V : C) : equivOptic V V (id V) = Optic.id C V V := by
  rw [equivOptic_def, Equiv.trans_apply, equivConcreteLens_id, cartesianOpticEquivLens_symm_id]

/-- `equivOptic` contravariantly transports `CartesianLens.comp` to `Optic.comp`. -/
@[simp]
lemma equivOptic_comp {V V' V'' : C} (f : CartesianLens C V V') (g : CartesianLens C V' V'') :
    equivOptic V V'' (f.comp g) = Optic.comp (equivOptic V' V'' g) (equivOptic V V' f) := by
  rw [equivOptic_def, Equiv.trans_apply, equivConcreteLens_comp, cartesianOpticEquivLens_symm_comp]
  rfl

/-- `(equivOptic V V).symm` sends `Optic.id C V V` to `CartesianLens.id V`. -/
@[simp]
lemma equivOptic_symm_id (V : C) : (equivOptic V V).symm (Optic.id C V V) = id V := by
  apply (equivOptic V V).injective
  rw [Equiv.apply_symm_apply, equivOptic_id]

/-- `(equivOptic V V'').symm` contravariantly transports `Optic.comp` to `CartesianLens.comp`. -/
@[simp]
lemma equivOptic_symm_comp {V V' V'' : C} (p : Optic C V'' V'' V' V') (q : Optic C V' V' V V) :
    (equivOptic V V'').symm (Optic.comp p q) =
      ((equivOptic V V').symm q).comp ((equivOptic V' V'').symm p) := by
  apply (equivOptic V V'').injective
  rw [Equiv.apply_symm_apply, equivOptic_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Canonical cartesian lens associated to an isomorphism `e : V ≅ S`, reading out via `e.inv`
and updating via `snd S V ≫ e.hom`. -/
@[expose]
def ofIso {V S : C} (e : V ≅ S) : CartesianLens C V S := ⟨e.inv, snd S V ≫ e.hom⟩

/-- Definitional unfolding of `CartesianLens.ofIso e`. -/
lemma ofIso_def {V S : C} (e : V ≅ S) : ofIso e = ⟨e.inv, snd S V ≫ e.hom⟩ := rfl

/-- The readout morphism of `ofIso e` is `e.inv`. -/
@[simp, grind =] lemma ofIso_get {V S : C} (e : V ≅ S) : (ofIso e).get = e.inv := rfl

/-- The update morphism of `ofIso e` is `snd S V ≫ e.hom`. -/
@[simp, grind =] lemma ofIso_put {V S : C} (e : V ≅ S) : (ofIso e).put = snd S V ≫ e.hom := rfl

/-- The lens of the identity isomorphism `Iso.refl V` is `CartesianLens.id V`. -/
@[simp] lemma ofIso_refl (V : C) : ofIso (Iso.refl V) = id V := by ext <;> simp

/-- `CartesianLens.ofIso` preserves composition of isomorphisms (`e₁ ≪≫ e₂`). -/
@[simp]
lemma ofIso_trans {V₁ V₂ V₃ : C} (e₁ : V₁ ≅ V₂) (e₂ : V₂ ≅ V₃) :
    (ofIso e₁).comp (ofIso e₂) = ofIso (e₁ ≪≫ e₂) := by ext <;> simp

/-- Second-coordinate projection lens `CartesianLens C V (U ⊗ V)` extracting `V` via `snd U V`
and updating the second factor via `fst U V ⊗ₘ 𝟙 V`. -/
@[expose]
def sndProj (U V : C) : CartesianLens C V (U ⊗ V) := ⟨snd U V, fst U V ⊗ₘ 𝟙 V⟩

/-- Definitional unfolding of `CartesianLens.sndProj U V`. -/
lemma sndProj_def (U V : C) : sndProj U V = ⟨snd U V, fst U V ⊗ₘ 𝟙 V⟩ := rfl

/-- The readout morphism of `sndProj U V` is `snd U V`. -/
@[simp, grind =] lemma sndProj_get (U V : C) : (sndProj U V).get = snd U V := rfl

/-- The update morphism of `sndProj U V` is `fst U V ⊗ₘ 𝟙 V`. -/
@[simp, grind =] lemma sndProj_put (U V : C) : (sndProj U V).put = fst U V ⊗ₘ 𝟙 V := rfl

/-- Generalized-element evaluation of `(sndProj U V).put` against `lift s v`. -/
@[reassoc, grind =]
lemma lift_sndProj_put {U V Γ : C} (s : Γ ⟶ U ⊗ V) (v : Γ ⟶ V) :
    lift s v ≫ (sndProj U V).put = lift (s ≫ fst U V) v := by simp

/-- First-coordinate projection lens `CartesianLens C V (V ⊗ U)` extracting `V` via `fst V U`
and updating the first factor while preserving the `U`-coordinate. -/
@[expose]
def fstProj (V U : C) : CartesianLens C V (V ⊗ U) :=
  ⟨fst V U, lift (snd (V ⊗ U) V) (fst (V ⊗ U) V ≫ snd V U)⟩

/-- Definitional unfolding of `CartesianLens.fstProj V U`. -/
lemma fstProj_def (V U : C) :
    fstProj V U = ⟨fst V U, lift (snd (V ⊗ U) V) (fst (V ⊗ U) V ≫ snd V U)⟩ := rfl

/-- The readout morphism of `fstProj V U` is `fst V U`. -/
@[simp, grind =] lemma fstProj_get (V U : C) : (fstProj V U).get = fst V U := rfl

/-- The update morphism of `fstProj V U`. -/
@[simp, grind =]
lemma fstProj_put (V U : C) :
    (fstProj V U).put = lift (snd (V ⊗ U) V) (fst (V ⊗ U) V ≫ snd V U) := rfl

/-- Generalized-element evaluation of `(fstProj V U).put` against `lift s v`. -/
@[reassoc, grind =]
lemma lift_fstProj_put {V U Γ : C} (s : Γ ⟶ V ⊗ U) (v : Γ ⟶ V) :
    lift s v ≫ (fstProj V U).put = lift v (s ≫ snd V U) := by simp

end Operations

/-! ### 3. Behavioral Lens Laws -/

section Laws

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {V S : C}

/-- The PutGet (acceptable) law for a cartesian lens `l : CartesianLens C V S`: extracting the
view immediately after updating returns the updated view, `l.put ≫ l.get = snd S V`. -/
@[mk_iff]
class IsPutGet (l : CartesianLens C V S) : Prop where
  /-- Updating the state and reading back the view recovers the view that was put. -/
  put_get : l.put ≫ l.get = snd S V

/-- The GetPut (stability) law for a cartesian lens `l : CartesianLens C V S`: updating the state
with its own current view is the identity on `S`, `lift (𝟙 S) l.get ≫ l.put = 𝟙 S`. -/
@[mk_iff]
class IsGetPut (l : CartesianLens C V S) : Prop where
  /-- Putting back the currently extracted view leaves the global state unchanged. -/
  get_put : lift (𝟙 S) l.get ≫ l.put = 𝟙 S

/-- The PutPut (overwrite) law for a cartesian lens `l : CartesianLens C V S`: a second update
completely overwrites an immediately preceding update,
`(l.put ▷ V) ≫ l.put = (fst S V ▷ V) ≫ l.put`. -/
@[mk_iff]
class IsPutPut (l : CartesianLens C V S) : Prop where
  /-- Two consecutive updates have the same effect as discarding the first update. -/
  put_put : (l.put ▷ V) ≫ l.put = (fst S V ▷ V) ≫ l.put

/-- A cartesian lens is *well-behaved* when it satisfies both `IsPutGet` and `IsGetPut`. -/
class IsWellBehaved (l : CartesianLens C V S) : Prop extends l.IsPutGet, l.IsGetPut

/-- Characterization of `IsWellBehaved` as the conjunction `IsPutGet ∧ IsGetPut`. -/
@[grind =]
lemma isWellBehaved_iff (l : CartesianLens C V S) :
    l.IsWellBehaved ↔ l.IsPutGet ∧ l.IsGetPut :=
  ⟨fun h ↦ ⟨h.toIsPutGet, h.toIsGetPut⟩, fun ⟨h₁, h₂⟩ ↦ { toIsPutGet := h₁, toIsGetPut := h₂ }⟩

/-- A cartesian lens satisfies `IsPutGetPutPut` when it satisfies both `IsPutGet` and `IsPutPut`
(without requiring `IsGetPut`). -/
class IsPutGetPutPut (l : CartesianLens C V S) : Prop extends l.IsPutGet, l.IsPutPut

/-- Characterization of `IsPutGetPutPut` as the conjunction `IsPutGet ∧ IsPutPut`. -/
@[grind =]
lemma isPutGetPutPut_iff (l : CartesianLens C V S) :
    l.IsPutGetPutPut ↔ l.IsPutGet ∧ l.IsPutPut :=
  ⟨fun h ↦ ⟨h.toIsPutGet, h.toIsPutPut⟩, fun ⟨h₁, h₂⟩ ↦ { toIsPutGet := h₁, toIsPutPut := h₂ }⟩

/-- A cartesian lens is *very well-behaved* when it satisfies all three behavioral laws
`IsPutGet`, `IsGetPut`, and `IsPutPut`. -/
class IsVeryWellBehaved (l : CartesianLens C V S) : Prop
    extends l.IsPutGet, l.IsGetPut, l.IsPutPut

/-- Characterization of `IsVeryWellBehaved` as `IsPutGet ∧ IsGetPut ∧ IsPutPut`. -/
@[grind =]
lemma isVeryWellBehaved_iff (l : CartesianLens C V S) :
    l.IsVeryWellBehaved ↔ l.IsPutGet ∧ l.IsGetPut ∧ l.IsPutPut :=
  ⟨fun h ↦ ⟨h.toIsPutGet, h.toIsGetPut, h.toIsPutPut⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ { toIsPutGet := h₁, toIsGetPut := h₂, toIsPutPut := h₃ }⟩

/-- Every very well-behaved cartesian lens is well-behaved (`IsPutGet` and `IsGetPut`). -/
instance instIsWellBehavedOfIsVeryWellBehaved (l : CartesianLens C V S) [l.IsVeryWellBehaved] :
    l.IsWellBehaved where

/-- Every very well-behaved cartesian lens satisfies `IsPutGetPutPut`
(`IsPutGet` and `IsPutPut`). -/
instance instIsPutGetPutPutOfIsVeryWellBehaved (l : CartesianLens C V S) [l.IsVeryWellBehaved] :
    l.IsPutGetPutPut where

/-- Categorical PutGet identity `l.put ≫ l.get = snd S V` for a lens satisfying `IsPutGet`. -/
@[reassoc (attr := simp)]
lemma put_get (l : CartesianLens C V S) [l.IsPutGet] : l.put ≫ l.get = snd S V :=
  IsPutGet.put_get

/-- Generalized-element PutGet identity: `lift s v ≫ l.put ≫ l.get = v`. -/
@[reassoc, grind =]
lemma lift_put_get (l : CartesianLens C V S) [l.IsPutGet] {Γ : C} (s : Γ ⟶ S) (v : Γ ⟶ V) :
    lift s v ≫ l.put ≫ l.get = v := by
  rw [put_get, lift_snd]

/-- Constructor for `IsPutGet` from generalized elements `(s : Γ ⟶ S, v : Γ ⟶ V)`. -/
lemma IsPutGet.of_lift {l : CartesianLens C V S}
    (h : ∀ {Γ : C} (s : Γ ⟶ S) (v : Γ ⟶ V), lift s v ≫ l.put ≫ l.get = v) : l.IsPutGet where
  put_get := by simpa [lift_fst_snd] using h (fst S V) (snd S V)

/-- Categorical GetPut identity `lift (𝟙 S) l.get ≫ l.put = 𝟙 S` for a lens satisfying
`IsGetPut`. -/
@[reassoc]
lemma get_put (l : CartesianLens C V S) [l.IsGetPut] : lift (𝟙 S) l.get ≫ l.put = 𝟙 S :=
  IsGetPut.get_put

/-- Generalized-element GetPut identity: `lift s (s ≫ l.get) ≫ l.put = s`. -/
@[reassoc (attr := simp)]
lemma lift_get_put (l : CartesianLens C V S) [l.IsGetPut] {Γ : C} (s : Γ ⟶ S) :
    lift s (s ≫ l.get) ≫ l.put = s := by
  have hs : lift s (s ≫ l.get) = s ≫ lift (𝟙 S) l.get := by simp
  rw [hs, Category.assoc, get_put, Category.comp_id]

/-- Constructor for `IsGetPut` from generalized elements `s : Γ ⟶ S`. -/
lemma IsGetPut.of_lift {l : CartesianLens C V S}
    (h : ∀ {Γ : C} (s : Γ ⟶ S), lift s (s ≫ l.get) ≫ l.put = s) : l.IsGetPut where
  get_put := by simpa using h (𝟙 S)

/-- Categorical PutPut identity `(l.put ▷ V) ≫ l.put = (fst S V ▷ V) ≫ l.put` for a lens
satisfying `IsPutPut`. -/
@[reassoc]
lemma put_put (l : CartesianLens C V S) [l.IsPutPut] :
    (l.put ▷ V) ≫ l.put = (fst S V ▷ V) ≫ l.put :=
  IsPutPut.put_put

/-- Generalized-element PutPut identity:
`lift (lift s v₁ ≫ l.put) v₂ ≫ l.put = lift s v₂ ≫ l.put`. -/
@[reassoc (attr := simp)]
lemma lift_put_put (l : CartesianLens C V S) [l.IsPutPut] {Γ : C}
    (s : Γ ⟶ S) (v₁ v₂ : Γ ⟶ V) :
    lift (lift s v₁ ≫ l.put) v₂ ≫ l.put = lift s v₂ ≫ l.put := by
  have hl : lift (lift s v₁ ≫ l.put) v₂ = lift (lift s v₁) v₂ ≫ (l.put ▷ V) := by simp
  have hr : lift s v₂ = lift (lift s v₁) v₂ ≫ (fst S V ▷ V) := by simp
  rw [hl, Category.assoc, put_put, ← Category.assoc, ← hr]

/-- Constructor for `IsPutPut` from generalized elements `(s : Γ ⟶ S, v₁ v₂ : Γ ⟶ V)`. -/
lemma IsPutPut.of_lift {l : CartesianLens C V S}
    (h : ∀ {Γ : C} (s : Γ ⟶ S) (v₁ v₂ : Γ ⟶ V),
      lift (lift s v₁ ≫ l.put) v₂ ≫ l.put = lift s v₂ ≫ l.put) : l.IsPutPut where
  put_put := by
    have key := h (fst (S ⊗ V) V ≫ fst S V) (fst (S ⊗ V) V ≫ snd S V) (snd (S ⊗ V) V)
    have h₁ : lift (fst (S ⊗ V) V ≫ fst S V) (fst (S ⊗ V) V ≫ snd S V) = fst (S ⊗ V) V := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    have h₂ : lift (fst (S ⊗ V) V ≫ l.put) (snd (S ⊗ V) V) = l.put ▷ V := by ext <;> simp
    have h₃ : lift (fst (S ⊗ V) V ≫ fst S V) (snd (S ⊗ V) V) = fst S V ▷ V := by ext <;> simp
    rw [h₁, h₂, h₃] at key
    exact key

end Laws

/-! ### 4. Pointwise Characterizations in `Type u` -/

section Types

/-- Construct a cartesian lens in `Type u` from set-level functions `g : S → V` and
`p : S × V → S`. -/
@[expose]
def mkType {V S : Type u} (g : S → V) (p : S × V → S) : CartesianLens (Type u) V S :=
  ⟨TypeCat.ofHom g, TypeCat.ofHom p⟩

/-- Definitional unfolding of `CartesianLens.mkType g p`. -/
lemma mkType_def {V S : Type u} (g : S → V) (p : S × V → S) :
    mkType g p = ⟨TypeCat.ofHom g, TypeCat.ofHom p⟩ := rfl

/-- Pointwise evaluation of `(mkType g p).get`. -/
@[simp, grind =]
lemma mkType_get_apply {V S : Type u} (g : S → V) (p : S × V → S) (s : S) :
    (mkType g p).get s = g s := rfl

/-- Pointwise evaluation of `(mkType g p).put`. -/
@[simp, grind =]
lemma mkType_put_apply {V S : Type u} (g : S → V) (p : S × V → S) (sv : S ⊗ V) :
    dsimp% (mkType g p).put sv = p sv := rfl

/-- Pointwise characterization of `IsPutGet` for a cartesian lens in `Type u`. -/
lemma isPutGet_type_iff {V S : Type u} (l : CartesianLens (Type u) V S) :
    l.IsPutGet ↔ ∀ (s : S) (v : V), l.get (l.put (s, v)) = v := by
  rw [isPutGet_iff]
  exact ⟨fun h s v ↦ congr($(h) (s, v)), fun h ↦ by ext ⟨s, v⟩; exact h s v⟩

/-- Pointwise characterization of `IsGetPut` for a cartesian lens in `Type u`. -/
lemma isGetPut_type_iff {V S : Type u} (l : CartesianLens (Type u) V S) :
    l.IsGetPut ↔ ∀ s : S, l.put (s, l.get s) = s := by
  rw [isGetPut_iff]
  exact ⟨fun h s ↦ congr($(h) s), fun h ↦ by ext s; exact h s⟩

/-- Pointwise characterization of `IsPutPut` for a cartesian lens in `Type u`. -/
lemma isPutPut_type_iff {V S : Type u} (l : CartesianLens (Type u) V S) :
    l.IsPutPut ↔ ∀ (s : S) (v₁ v₂ : V), l.put (l.put (s, v₁), v₂) = l.put (s, v₂) := by
  rw [isPutPut_iff]
  exact ⟨fun h s v₁ v₂ ↦ congr($(h) ((s, v₁), v₂)), fun h ↦ by ext ⟨⟨s, v₁⟩, v₂⟩; exact h s v₁ v₂⟩

/-- Pointwise characterization of `IsWellBehaved` for a cartesian lens in `Type u`. -/
lemma isWellBehaved_type_iff {V S : Type u} (l : CartesianLens (Type u) V S) :
    l.IsWellBehaved ↔
      (∀ (s : S) (v : V), l.get (l.put (s, v)) = v) ∧
      (∀ s : S, l.put (s, l.get s) = s) := by
  rw [isWellBehaved_iff, isPutGet_type_iff, isGetPut_type_iff]

/-- Pointwise characterization of `IsPutGetPutPut` for a cartesian lens in `Type u`. -/
lemma isPutGetPutPut_type_iff {V S : Type u} (l : CartesianLens (Type u) V S) :
    l.IsPutGetPutPut ↔
      (∀ (s : S) (v : V), l.get (l.put (s, v)) = v) ∧
      (∀ (s : S) (v₁ v₂ : V), l.put (l.put (s, v₁), v₂) = l.put (s, v₂)) := by
  rw [isPutGetPutPut_iff, isPutGet_type_iff, isPutPut_type_iff]

/-- Pointwise characterization of `IsVeryWellBehaved` for a cartesian lens in `Type u`. -/
lemma isVeryWellBehaved_type_iff {V S : Type u} (l : CartesianLens (Type u) V S) :
    l.IsVeryWellBehaved ↔
      (∀ (s : S) (v : V), l.get (l.put (s, v)) = v) ∧
      (∀ s : S, l.put (s, l.get s) = s) ∧
      (∀ (s : S) (v₁ v₂ : V), l.put (l.put (s, v₁), v₂) = l.put (s, v₂)) := by
  rw [isVeryWellBehaved_iff, isPutGet_type_iff, isGetPut_type_iff, isPutPut_type_iff]

end Types

/-! ### 5. Closure Properties of Behavioral Lens Laws -/

section LawClosure

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The identity lens `CartesianLens.id V` is very well-behaved. -/
instance instIsVeryWellBehavedId (V : C) : (id V).IsVeryWellBehaved where
  put_get := by simp
  get_put := by simp
  put_put := by simp

/-- The isomorphism lens `CartesianLens.ofIso e` is very well-behaved. -/
instance instIsVeryWellBehavedOfIso {V S : C} (e : V ≅ S) : (ofIso e).IsVeryWellBehaved where
  put_get := by simp
  get_put := by simp
  put_put := by simp

/-- The second-coordinate projection lens `CartesianLens.sndProj U V` is very well-behaved. -/
instance instIsVeryWellBehavedSndProj (U V : C) : (sndProj U V).IsVeryWellBehaved where
  put_get := by simp
  get_put := by simp
  put_put := (IsPutPut.of_lift fun s v₁ v₂ ↦ by simp).put_put

/-- The first-coordinate projection lens `CartesianLens.fstProj V U` is very well-behaved. -/
instance instIsVeryWellBehavedFstProj (V U : C) : (fstProj V U).IsVeryWellBehaved where
  put_get := by simp
  get_put := by simp
  put_put := (IsPutPut.of_lift fun s v₁ v₂ ↦ by simp).put_put

/-- Sequential composition `f.comp g` preserves `IsPutGet`. -/
instance instIsPutGetComp {V V' V'' : C} (f : CartesianLens C V V') (g : CartesianLens C V' V'')
    [f.IsPutGet] [g.IsPutGet] : (f.comp g).IsPutGet :=
  IsPutGet.of_lift fun s'' v ↦ by
    rw [← Category.assoc (lift s'' v), lift_comp_put, comp_get, Category.assoc,
      lift_put_get_assoc, Category.assoc, lift_put_get]

/-- Sequential composition `f.comp g` preserves `IsGetPut`. -/
instance instIsGetPutComp {V V' V'' : C} (f : CartesianLens C V V') (g : CartesianLens C V' V'')
    [f.IsGetPut] [g.IsGetPut] : (f.comp g).IsGetPut :=
  IsGetPut.of_lift fun s'' ↦ by
    rw [comp_get, lift_comp_put, ← Category.assoc s'' g.get f.get, lift_get_put, lift_get_put]

/-- Sequential composition `f.comp g` preserves `IsWellBehaved`. -/
instance instIsWellBehavedComp {V V' V'' : C} (f : CartesianLens C V V')
    (g : CartesianLens C V' V'') [f.IsWellBehaved] [g.IsWellBehaved] :
    (f.comp g).IsWellBehaved where

/-- Sequential composition `f.comp g` satisfies `IsPutPut` whenever `f` satisfies `IsPutPut` and
`g` satisfies both `IsPutGet` and `IsPutPut` (without requiring `IsGetPut` on either lens). -/
instance instIsPutPutComp {V V' V'' : C} (f : CartesianLens C V V') (g : CartesianLens C V' V'')
    [f.IsPutPut] [g.IsPutGet] [g.IsPutPut] : (f.comp g).IsPutPut :=
  IsPutPut.of_lift fun s'' v₁ v₂ ↦ by
    rw [lift_comp_put, lift_comp_put, Category.assoc _ g.put g.get, lift_put_get,
      lift_put_put, lift_put_put, ← lift_comp_put]

/-- Sequential composition `f.comp g` preserves `IsPutGetPutPut` without requiring `IsGetPut`. -/
instance instIsPutGetPutPutComp {V V' V'' : C} (f : CartesianLens C V V')
    (g : CartesianLens C V' V'') [f.IsPutGetPutPut] [g.IsPutGetPutPut] :
    (f.comp g).IsPutGetPutPut where

/-- Sequential composition `f.comp g` preserves `IsVeryWellBehaved`. -/
instance instIsVeryWellBehavedComp {V V' V'' : C} (f : CartesianLens C V V')
    (g : CartesianLens C V' V'') [f.IsVeryWellBehaved] [g.IsVeryWellBehaved] :
    (f.comp g).IsVeryWellBehaved where

end LawClosure

/-! ### 6. Separation Witnesses in `Type` -/

section SeparationWitnesses

/-- Raw lens on `Bool` with constant readout `false` and state-preserving update
`_root_.Prod.fst`. -/
@[expose]
def constGetIdPutLens : CartesianLens Type Bool Bool := mkType (fun _ ↦ false) _root_.Prod.fst

/-- Definitional unfolding of `constGetIdPutLens`. -/
lemma constGetIdPutLens_def : constGetIdPutLens = mkType (fun _ ↦ false) _root_.Prod.fst := rfl

/-- Pointwise readout evaluation of `constGetIdPutLens`. -/
@[simp, grind =] lemma constGetIdPutLens_get_apply (s : Bool) :
    constGetIdPutLens.get s = false := rfl

/-- Pointwise update evaluation of `constGetIdPutLens`. -/
@[simp, grind =] lemma constGetIdPutLens_put_apply (sv : Bool ⊗ Bool) :
    dsimp% constGetIdPutLens.put sv = sv.1 := rfl

/-- `constGetIdPutLens` satisfies `IsGetPut`. -/
instance instIsGetPutConstGetIdPutLens : constGetIdPutLens.IsGetPut :=
  (isGetPut_type_iff constGetIdPutLens).2 fun _ ↦ rfl

/-- `constGetIdPutLens` satisfies `IsPutPut`. -/
instance instIsPutPutConstGetIdPutLens : constGetIdPutLens.IsPutPut :=
  (isPutPut_type_iff constGetIdPutLens).2 fun _ _ _ ↦ rfl

/-- `constGetIdPutLens` fails `IsPutGet` (even though it satisfies `IsGetPut` and `IsPutPut`). -/
theorem not_isPutGet_constGetIdPutLens : ¬ constGetIdPutLens.IsPutGet := by
  rw [isPutGet_type_iff]
  exact fun h ↦ Bool.noConfusion (h false true)

/-- Write-counter lens from `Bool` to `ℕ × Bool` that reads the `Bool` component and increments
the `ℕ` write counter on every `put`. -/
@[expose]
def counterBumpLens : CartesianLens Type Bool (ℕ × Bool) :=
  mkType _root_.Prod.snd (fun sv ↦ (sv.1.1 + 1, sv.2))

/-- Definitional unfolding of `counterBumpLens`. -/
lemma counterBumpLens_def :
    counterBumpLens = mkType _root_.Prod.snd (fun sv ↦ (sv.1.1 + 1, sv.2)) := rfl

/-- Pointwise readout evaluation of `counterBumpLens`. -/
@[simp, grind =] lemma counterBumpLens_get_apply (s : ℕ × Bool) :
    counterBumpLens.get s = s.2 := rfl

/-- Pointwise update evaluation of `counterBumpLens`. -/
@[simp, grind =] lemma counterBumpLens_put_apply (sv : (ℕ × Bool) ⊗ Bool) :
    dsimp% counterBumpLens.put sv = (sv.1.1 + 1, sv.2) := rfl

/-- `counterBumpLens` satisfies `IsPutGet`. -/
instance instIsPutGetCounterBumpLens : counterBumpLens.IsPutGet :=
  (isPutGet_type_iff counterBumpLens).2 fun _ _ ↦ rfl

/-- `counterBumpLens` fails `IsGetPut` because writing back the unchanged view still increments
the counter. -/
theorem not_isGetPut_counterBumpLens : ¬ counterBumpLens.IsGetPut := by
  rw [isGetPut_type_iff]
  exact fun h ↦ Nat.succ_ne_zero 0 (congrArg _root_.Prod.fst (h (0, false)))

/-- `counterBumpLens` fails `IsPutPut` because two consecutive writes increment the counter twice
rather than once. -/
theorem not_isPutPut_counterBumpLens : ¬ counterBumpLens.IsPutPut := by
  rw [isPutPut_type_iff]
  exact fun h ↦ Nat.succ_ne_self 1 (congrArg _root_.Prod.fst (h (0, false) false false))

/-- Change-counting lens from `Bool` to `ℕ × Bool` that reads the `Bool` component and increments
the `ℕ` counter only when the updated view differs from the current view. -/
@[expose]
def changeCounterLens : CartesianLens Type Bool (ℕ × Bool) :=
  mkType _root_.Prod.snd (fun sv ↦ (if sv.2 == sv.1.2 then sv.1.1 else sv.1.1 + 1, sv.2))

/-- Definitional unfolding of `changeCounterLens`. -/
lemma changeCounterLens_def :
    changeCounterLens =
      mkType _root_.Prod.snd (fun sv ↦ (if sv.2 == sv.1.2 then sv.1.1 else sv.1.1 + 1, sv.2)) :=
  rfl

/-- Pointwise readout evaluation of `changeCounterLens`. -/
@[simp, grind =] lemma changeCounterLens_get_apply (s : ℕ × Bool) :
    changeCounterLens.get s = s.2 := rfl

/-- Pointwise update evaluation of `changeCounterLens`. -/
@[simp, grind =] lemma changeCounterLens_put_apply (sv : (ℕ × Bool) ⊗ Bool) :
    dsimp% changeCounterLens.put sv =
      (if sv.2 == sv.1.2 then sv.1.1 else sv.1.1 + 1, sv.2) := rfl

/-- `changeCounterLens` satisfies `IsPutGet`. -/
instance instIsPutGetChangeCounterLens : changeCounterLens.IsPutGet :=
  (isPutGet_type_iff changeCounterLens).2 fun _ _ ↦ rfl

/-- `changeCounterLens` satisfies `IsGetPut`. -/
instance instIsGetPutChangeCounterLens : changeCounterLens.IsGetPut := by
  rw [isGetPut_type_iff]; rintro ⟨n, b⟩; simp

/-- `changeCounterLens` is well-behaved (`IsPutGet` and `IsGetPut`). -/
instance instIsWellBehavedChangeCounterLens : changeCounterLens.IsWellBehaved where

/-- `changeCounterLens` fails `IsPutPut`: toggling `(0, false)` to `true` and back to `false`
yields `(2, false)`, whereas putting `false` directly into `(0, false)` yields `(0, false)`. -/
theorem not_isPutPut_changeCounterLens : ¬ changeCounterLens.IsPutPut := by
  rw [isPutPut_type_iff]
  exact fun h ↦ Nat.succ_ne_zero 1 (congrArg _root_.Prod.fst (h (0, false) true false))

/-- Metadata-resetting lens from `Bool` to `ℕ × Bool` that reads the `Bool` component and resets
the `ℕ` tag to `0` on every `put`. -/
@[expose]
def resetCounterLens : CartesianLens Type Bool (ℕ × Bool) :=
  mkType _root_.Prod.snd (fun sv ↦ (0, sv.2))

/-- Definitional unfolding of `resetCounterLens`. -/
lemma resetCounterLens_def : resetCounterLens = mkType _root_.Prod.snd (fun sv ↦ (0, sv.2)) := rfl

/-- Pointwise readout evaluation of `resetCounterLens`. -/
@[simp, grind =] lemma resetCounterLens_get_apply (s : ℕ × Bool) :
    resetCounterLens.get s = s.2 := rfl

/-- Pointwise update evaluation of `resetCounterLens`. -/
@[simp, grind =] lemma resetCounterLens_put_apply (sv : (ℕ × Bool) ⊗ Bool) :
    dsimp% resetCounterLens.put sv = (0, sv.2) := rfl

/-- `resetCounterLens` satisfies `IsPutGet`. -/
instance instIsPutGetResetCounterLens : resetCounterLens.IsPutGet :=
  (isPutGet_type_iff resetCounterLens).2 fun _ _ ↦ rfl

/-- `resetCounterLens` satisfies `IsPutPut`. -/
instance instIsPutPutResetCounterLens : resetCounterLens.IsPutPut :=
  (isPutPut_type_iff resetCounterLens).2 fun _ _ _ ↦ rfl

/-- `resetCounterLens` satisfies `IsPutGetPutPut` (`IsPutGet` and `IsPutPut`). -/
instance instIsPutGetPutPutResetCounterLens : resetCounterLens.IsPutGetPutPut where

/-- `resetCounterLens` fails `IsGetPut` on any state with nonzero counter `(1, false)`. -/
theorem not_isGetPut_resetCounterLens : ¬ resetCounterLens.IsGetPut := by
  rw [isGetPut_type_iff]
  exact fun h ↦ Nat.zero_ne_one (congrArg _root_.Prod.fst (h (1, false)))

/-- Finite-set step-counter lens from `Bool` to `Fin 3 × Bool` that reads the `Bool` component and
increments the `Fin 3` counter modulo `3` on every `put`. -/
@[expose]
def fin3StepCounterLens : CartesianLens Type Bool (Fin 3 × Bool) :=
  mkType _root_.Prod.snd (fun sv ↦ (sv.1.1 + 1, sv.2))

/-- Definitional unfolding of `fin3StepCounterLens`. -/
lemma fin3StepCounterLens_def :
    fin3StepCounterLens = mkType _root_.Prod.snd (fun sv ↦ (sv.1.1 + 1, sv.2)) := rfl

/-- Pointwise readout evaluation of `fin3StepCounterLens`. -/
@[simp, grind =] lemma fin3StepCounterLens_get_apply (s : Fin 3 × Bool) :
    fin3StepCounterLens.get s = s.2 := rfl

/-- Pointwise update evaluation of `fin3StepCounterLens`. -/
@[simp, grind =] lemma fin3StepCounterLens_put_apply (sv : (Fin 3 × Bool) ⊗ Bool) :
    dsimp% fin3StepCounterLens.put sv = (sv.1.1 + 1, sv.2) := rfl

/-- `fin3StepCounterLens` satisfies `IsPutGet`. -/
instance instIsPutGetFin3StepCounterLens : fin3StepCounterLens.IsPutGet :=
  (isPutGet_type_iff fin3StepCounterLens).2 fun _ _ ↦ rfl

/-- `fin3StepCounterLens` fails `IsGetPut` because writing back the unchanged view increments the
`Fin 3` counter from `0` to `1`. -/
theorem not_isGetPut_fin3StepCounterLens : ¬ fin3StepCounterLens.IsGetPut := by
  rw [isGetPut_type_iff]
  exact fun h ↦ Nat.succ_ne_zero 0 (congrArg (fun x ↦ x.1.val) (h (0, false)))

/-- `fin3StepCounterLens` fails `IsPutPut` because two consecutive writes advance the `Fin 3`
counter from `0` to `2` rather than `1`. -/
theorem not_isPutPut_fin3StepCounterLens : ¬ fin3StepCounterLens.IsPutPut := by
  rw [isPutPut_type_iff]
  exact fun h ↦ Nat.succ_ne_self 1 (congrArg (fun x ↦ x.1.val) (h (0, false) false false))

/-- Finite-set change-counting lens from `Bool` to `Fin 3 × Bool` that reads the `Bool` component
and increments the `Fin 3` counter only when the updated view differs from the current view. -/
@[expose]
def fin3ChangeCounterLens : CartesianLens Type Bool (Fin 3 × Bool) :=
  mkType _root_.Prod.snd (fun sv ↦ (if sv.2 == sv.1.2 then sv.1.1 else sv.1.1 + 1, sv.2))

/-- Definitional unfolding of `fin3ChangeCounterLens`. -/
lemma fin3ChangeCounterLens_def :
    fin3ChangeCounterLens =
      mkType _root_.Prod.snd (fun sv ↦ (if sv.2 == sv.1.2 then sv.1.1 else sv.1.1 + 1, sv.2)) :=
  rfl

/-- Pointwise readout evaluation of `fin3ChangeCounterLens`. -/
@[simp, grind =] lemma fin3ChangeCounterLens_get_apply (s : Fin 3 × Bool) :
    fin3ChangeCounterLens.get s = s.2 := rfl

/-- Pointwise update evaluation of `fin3ChangeCounterLens`. -/
@[simp, grind =] lemma fin3ChangeCounterLens_put_apply (sv : (Fin 3 × Bool) ⊗ Bool) :
    dsimp% fin3ChangeCounterLens.put sv =
      (if sv.2 == sv.1.2 then sv.1.1 else sv.1.1 + 1, sv.2) := rfl

/-- `fin3ChangeCounterLens` satisfies `IsPutGet`. -/
instance instIsPutGetFin3ChangeCounterLens : fin3ChangeCounterLens.IsPutGet :=
  (isPutGet_type_iff fin3ChangeCounterLens).2 fun _ _ ↦ rfl

/-- `fin3ChangeCounterLens` satisfies `IsGetPut`. -/
instance instIsGetPutFin3ChangeCounterLens : fin3ChangeCounterLens.IsGetPut := by
  rw [isGetPut_type_iff]; rintro ⟨i, b⟩; simp

/-- `fin3ChangeCounterLens` is well-behaved (`IsPutGet` and `IsGetPut`). -/
instance instIsWellBehavedFin3ChangeCounterLens : fin3ChangeCounterLens.IsWellBehaved where

/-- `fin3ChangeCounterLens` fails `IsPutPut`: toggling `(0, false)` to `true` and back to `false`
yields `(2, false)` in `Fin 3 × Bool`, whereas putting `false` directly yields `(0, false)`. -/
theorem not_isPutPut_fin3ChangeCounterLens : ¬ fin3ChangeCounterLens.IsPutPut := by
  rw [isPutPut_type_iff]
  exact fun h ↦ Nat.succ_ne_zero 1 (congrArg (fun x ↦ x.1.val) (h (0, false) true false))

/-- Finite-set write-flag lens from `Bool` to `Bool × Bool` that reads the second `Bool` component
and sets the first `Bool` write flag to `true` on every `put`. -/
@[expose]
def boolWriteFlagLens : CartesianLens Type Bool (Bool × Bool) :=
  mkType _root_.Prod.snd (fun sv ↦ (true, sv.2))

/-- Definitional unfolding of `boolWriteFlagLens`. -/
lemma boolWriteFlagLens_def :
    boolWriteFlagLens = mkType _root_.Prod.snd (fun sv ↦ (true, sv.2)) := rfl

/-- Pointwise readout evaluation of `boolWriteFlagLens`. -/
@[simp, grind =] lemma boolWriteFlagLens_get_apply (s : Bool × Bool) :
    boolWriteFlagLens.get s = s.2 := rfl

/-- Pointwise update evaluation of `boolWriteFlagLens`. -/
@[simp, grind =] lemma boolWriteFlagLens_put_apply (sv : (Bool × Bool) ⊗ Bool) :
    dsimp% boolWriteFlagLens.put sv = (true, sv.2) := rfl

/-- `boolWriteFlagLens` satisfies `IsPutGet`. -/
instance instIsPutGetBoolWriteFlagLens : boolWriteFlagLens.IsPutGet :=
  (isPutGet_type_iff boolWriteFlagLens).2 fun _ _ ↦ rfl

/-- `boolWriteFlagLens` satisfies `IsPutPut`. -/
instance instIsPutPutBoolWriteFlagLens : boolWriteFlagLens.IsPutPut :=
  (isPutPut_type_iff boolWriteFlagLens).2 fun _ _ _ ↦ rfl

/-- `boolWriteFlagLens` satisfies `IsPutGetPutPut` (`IsPutGet` and `IsPutPut`). -/
instance instIsPutGetPutPutBoolWriteFlagLens : boolWriteFlagLens.IsPutGetPutPut where

/-- `boolWriteFlagLens` fails `IsGetPut` on `(false, false)` because writing back `false` sets the
write flag to `true`. -/
theorem not_isGetPut_boolWriteFlagLens : ¬ boolWriteFlagLens.IsGetPut := by
  rw [isGetPut_type_iff]
  exact fun h ↦ Bool.noConfusion (congrArg _root_.Prod.fst (h (false, false)))

/-- Inner lens on `Bool` with identity readout and state-retaining update `_root_.Prod.fst`,
satisfying `IsPutPut` (and `IsGetPut`, while failing `IsPutGet`). -/
@[expose]
def putPutFlipLeft : CartesianLens Type Bool Bool := mkType (fun b ↦ b) _root_.Prod.fst

/-- Definitional unfolding of `putPutFlipLeft`. -/
lemma putPutFlipLeft_def : putPutFlipLeft = mkType (fun b ↦ b) _root_.Prod.fst := rfl

/-- Pointwise readout evaluation of `putPutFlipLeft`. -/
@[simp, grind =] lemma putPutFlipLeft_get_apply (b : Bool) : putPutFlipLeft.get b = b := rfl

/-- Pointwise update evaluation of `putPutFlipLeft`. -/
@[simp, grind =] lemma putPutFlipLeft_put_apply (sv : Bool ⊗ Bool) :
    dsimp% putPutFlipLeft.put sv = sv.1 := rfl

/-- `putPutFlipLeft` satisfies `IsGetPut`. -/
instance instIsGetPutPutPutFlipLeft : putPutFlipLeft.IsGetPut :=
  (isGetPut_type_iff putPutFlipLeft).2 fun _ ↦ rfl

/-- `putPutFlipLeft` satisfies `IsPutPut`. -/
instance instIsPutPutPutPutFlipLeft : putPutFlipLeft.IsPutPut :=
  (isPutPut_type_iff putPutFlipLeft).2 fun _ _ _ ↦ rfl

/-- `putPutFlipLeft` fails `IsPutGet` (even though it satisfies `IsGetPut` and `IsPutPut`). -/
theorem not_isPutGet_putPutFlipLeft : ¬ putPutFlipLeft.IsPutGet := by
  rw [isPutGet_type_iff]
  exact fun h ↦ Bool.noConfusion (h false true)

/-- Outer lens on `Bool` with negating readout `Bool.not` and view-overwriting update
`_root_.Prod.snd`, satisfying `IsPutPut` while failing `IsPutGet`. -/
@[expose]
def putPutFlipRight : CartesianLens Type Bool Bool := mkType Bool.not _root_.Prod.snd

/-- Definitional unfolding of `putPutFlipRight`. -/
lemma putPutFlipRight_def : putPutFlipRight = mkType Bool.not _root_.Prod.snd := rfl

/-- Pointwise readout evaluation of `putPutFlipRight`. -/
@[simp, grind =] lemma putPutFlipRight_get_apply (b : Bool) : putPutFlipRight.get b = !b := rfl

/-- Pointwise update evaluation of `putPutFlipRight`. -/
@[simp, grind =] lemma putPutFlipRight_put_apply (sv : Bool ⊗ Bool) :
    dsimp% putPutFlipRight.put sv = sv.2 := rfl

/-- `putPutFlipRight` satisfies `IsPutPut`. -/
instance instIsPutPutPutPutFlipRight : putPutFlipRight.IsPutPut :=
  (isPutPut_type_iff putPutFlipRight).2 fun _ _ _ ↦ rfl

/-- `IsPutPut` alone is not closed under sequential composition: both `putPutFlipLeft` and
`putPutFlipRight` satisfy `IsPutPut`, yet `(putPutFlipLeft.comp putPutFlipRight).put (s, v) = !s`
negates the state on every update and therefore fails `IsPutPut`. -/
theorem not_isPutPut_comp_putPutFlip : ¬ (putPutFlipLeft.comp putPutFlipRight).IsPutPut := by
  rw [isPutPut_type_iff]
  exact fun h ↦ Bool.noConfusion (h false false false)

/-- Existential separation theorem witnessing that `IsPutPut` is not closed under `CartesianLens`
composition in `Type` without `IsPutGet`. -/
theorem exists_isPutPut_not_isPutPut_comp :
    ∃ f g : CartesianLens Type Bool Bool,
      f.IsPutPut ∧ g.IsPutPut ∧ ¬ (f.comp g).IsPutPut :=
  ⟨putPutFlipLeft, putPutFlipRight, inferInstance, inferInstance, not_isPutPut_comp_putPutFlip⟩

end SeparationWitnesses

end CartesianLens

end PaperLib.CategoryTheory
