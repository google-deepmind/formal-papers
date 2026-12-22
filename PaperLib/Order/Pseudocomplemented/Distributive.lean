module

public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import PaperLib.Order.Pseudocomplemented.Basic

/-!
# Distributive $p$-Algebras, Morphisms, and Ribenboim's Equational Basis

Morphisms, first-order algebraic semantics, product compatibility, and Ribenboim's finite
equational basis for distributive pseudocomplemented lattices (distributive $p$-algebras):

1. **Pseudocomplemented Lattice Morphisms (`ComplPseudocomplementedLattice.PAlgHom`,
   `ComplPseudocomplementedLattice.PAlgEquiv`)**:
   Bundled homomorphisms (`A →ₚ B`) and order-isomorphisms (`A ≃ₚ B`) preserving `⊔`, `⊓`, `⊥`,
   and `ᶜ`.
2. **First-Order Language and Ribenboim Variety (`FirstOrder.Language.pAlgVariety`)**:
   The algebraic language `pAlgLanguage`, structures `pAlgStructure A`, categorical equivalences
   with `PAlgHom` and `PAlgEquiv`, product compatibility (`Pi.pAlgStructure`), Ribenboim's
   equational basis `pAlgVariety`, and `models_pAlgVariety_iff`.

## Main declarations

- `ComplPseudocomplementedLattice.PAlgHom`, `ComplPseudocomplementedLattice.PAlgEquiv`,
  `ComplPseudocomplementedLattice.PAlgHom.languageHomEquiv`,
  `ComplPseudocomplementedLattice.PAlgEquiv.languageEquivEquiv`, `Pi.pAlgStructure`
- `FirstOrder.Language.PAlgFunc`, `FirstOrder.Language.pAlgLanguage`,
  `FirstOrder.Language.pAlgStructure`, `FirstOrder.Language.pAlgStructure_pi_eq`,
  `FirstOrder.Language.PAlgEquationalAxiom`,
  `FirstOrder.Language.instFintypePAlgEquationalAxiom`, `FirstOrder.Language.pAlgVariety`,
  `FirstOrder.Language.models_pAlgVariety_of_complPseudocomplementedLattice`,
  `FirstOrder.Language.pAlgVariety.toComplPseudocomplementedLattice`,
  `FirstOrder.Language.pAlgVariety.toOrderTop`,
  `FirstOrder.Language.pAlgVariety.toIsDistribLattice`,
  `FirstOrder.Language.models_pAlgVariety_iff`

## References

* Zalán Gyenis, *Two questions of Kowalski-Słomczyńska*, arXiv:2607.19414 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory PaperLib

universe u v w w'

/-! ### Homomorphisms and Isomorphisms of Pseudocomplemented Lattices -/

namespace ComplPseudocomplementedLattice

/-- Bundled homomorphism between pseudocomplemented lattices preserving `⊔`, `⊓`, `⊥`, and `ᶜ`. -/
structure PAlgHom (A B : Type*) [ComplPseudocomplementedLattice A]
    [ComplPseudocomplementedLattice B] extends LatticeHom A B where
  /-- Preservation of `⊥`. -/
  protected map_bot' : toFun ⊥ = ⊥
  /-- Preservation of `ᶜ`. -/
  protected map_compl' : ∀ a : A, toFun aᶜ = (toFun a)ᶜ

/-- Bundled isomorphism between pseudocomplemented lattices preserving order and `ᶜ`. -/
structure PAlgEquiv (A B : Type*) [ComplPseudocomplementedLattice A]
    [ComplPseudocomplementedLattice B] extends A ≃o B where
  /-- Preservation of `ᶜ`. -/
  protected map_compl' : ∀ a : A, toFun aᶜ = (toFun a)ᶜ

/-- Notation for pseudocomplemented lattice homomorphisms. -/
scoped infixr:25 " →ₚ " => PAlgHom
/-- Notation for pseudocomplemented lattice isomorphisms. -/
scoped infixl:25 " ≃ₚ " => PAlgEquiv

namespace PAlgHom

variable {A B C : Type*} [ComplPseudocomplementedLattice A] [ComplPseudocomplementedLattice B]
  [ComplPseudocomplementedLattice C]

instance instFunLike : FunLike (PAlgHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨_, _⟩, _⟩, _, _⟩ := f; obtain ⟨⟨⟨_, _⟩, _⟩, _, _⟩ := g; congr

instance instLatticeHomClass : LatticeHomClass (PAlgHom A B) A B where
  map_sup f := f.map_sup'; map_inf f := f.map_inf'

instance instBotHomClass : BotHomClass (PAlgHom A B) A B where map_bot f := f.map_bot'

@[ext] theorem ext {f g : PAlgHom A B} (h : ∀ a : A, f a = g a) : f = g := DFunLike.ext f g h

@[grind =] theorem map_bot (f : PAlgHom A B) : f ⊥ = ⊥ := f.map_bot'

@[simp, grind =] theorem map_compl (f : PAlgHom A B) (a : A) : f aᶜ = (f a)ᶜ := f.map_compl' a

/-- `BoundedLatticeHomClass` instance on `PAlgHom A B` when both algebras have `[OrderTop]`. -/
instance instBoundedLatticeHomClass [OrderTop A] [OrderTop B] :
    @BoundedLatticeHomClass (PAlgHom A B) A B _ _
      { toOrderTop := ‹_›, toOrderBot := ‹ComplPseudocomplementedLattice A›.toOrderBot }
      { toOrderTop := ‹_›, toOrderBot := ‹ComplPseudocomplementedLattice B›.toOrderBot } _ :=
  let _ : BoundedOrder A :=
    { toOrderTop := ‹_›, toOrderBot := ‹ComplPseudocomplementedLattice A›.toOrderBot }
  let _ : BoundedOrder B :=
    { toOrderTop := ‹_›, toOrderBot := ‹ComplPseudocomplementedLattice B›.toOrderBot }
  { map_top := fun f ↦ by
      rw [← PaperLib.ComplPseudocomplementedLattice.compl_bot_eq_top, map_compl, map_bot,
        PaperLib.ComplPseudocomplementedLattice.compl_bot_eq_top]
    map_bot := fun f ↦ f.map_bot' }

@[simp, grind =] theorem map_top [OrderTop A] [OrderTop B] (f : PAlgHom A B) : f ⊤ = ⊤ := by
  rw [← PaperLib.ComplPseudocomplementedLattice.compl_bot_eq_top, map_compl, map_bot,
    PaperLib.ComplPseudocomplementedLattice.compl_bot_eq_top]

/-- Identity `PAlgHom` on `A`. -/
protected def id : PAlgHom A A where
  toLatticeHom := LatticeHom.id A; map_bot' := rfl; map_compl' _ := rfl

instance : Inhabited (PAlgHom A A) := ⟨PAlgHom.id⟩

@[simp, grind =] theorem id_apply (a : A) : (PAlgHom.id : PAlgHom A A) a = a := rfl

/-- Composition `g.comp f` of `PAlgHom` morphisms. -/
def comp (g : PAlgHom B C) (f : PAlgHom A B) : PAlgHom A C where
  toLatticeHom := g.toLatticeHom.comp f.toLatticeHom
  map_bot' := by change g (f ⊥) = ⊥; rw [map_bot, map_bot]
  map_compl' a := by change g (f aᶜ) = (g (f a))ᶜ; rw [map_compl, map_compl]

@[simp, grind =] theorem comp_apply (g : PAlgHom B C) (f : PAlgHom A B) (a : A) :
    (g.comp f) a = g (f a) := rfl

end PAlgHom

namespace PAlgEquiv

variable {A B C : Type*} [ComplPseudocomplementedLattice A] [ComplPseudocomplementedLattice B]
  [ComplPseudocomplementedLattice C]

instance instEquivLike : EquivLike (PAlgEquiv A B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ := e₁; obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ := e₂; congr

instance instOrderIsoClass : OrderIsoClass (PAlgEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

/-- Underlying `OrderIso A B` of a `PAlgEquiv A B`. -/
def toOrderIso (e : PAlgEquiv A B) : A ≃o B := e.toRelIso

@[ext] theorem ext {e₁ e₂ : PAlgEquiv A B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_compl (e : PAlgEquiv A B) (a : A) : e aᶜ = (e a)ᶜ := e.map_compl' a

@[grind =] theorem map_bot (e : PAlgEquiv A B) : e ⊥ = ⊥ :=
  le_bot_iff.mp <| ((e.map_rel_iff').mpr bot_le).trans_eq (e.right_inv ⊥)

@[grind =] theorem map_top [OrderTop A] [OrderTop B] (e : PAlgEquiv A B) : e ⊤ = ⊤ := by
  rw [← PaperLib.ComplPseudocomplementedLattice.compl_bot_eq_top, map_compl, map_bot,
    PaperLib.ComplPseudocomplementedLattice.compl_bot_eq_top]

/-- Identity `PAlgEquiv` on `A`. -/
protected def refl : PAlgEquiv A A :=
  { OrderIso.refl A with map_compl' := fun _ ↦ rfl }

instance : Inhabited (PAlgEquiv A A) := ⟨PAlgEquiv.refl⟩

@[simp, grind =] theorem refl_apply (a : A) : (PAlgEquiv.refl : PAlgEquiv A A) a = a := rfl

/-- Inverse `PAlgEquiv` `e.symm : PAlgEquiv B A`. -/
def symm (e : PAlgEquiv A B) : PAlgEquiv B A :=
  { e.toOrderIso.symm with
    map_compl' := PaperLib.ComplPseudocomplementedLattice.orderIso_map_compl e.toOrderIso.symm }

@[simp, grind =] theorem symm_apply_apply (e : PAlgEquiv A B) (a : A) : e.symm (e a) = a :=
  e.left_inv a

@[simp, grind =] theorem apply_symm_apply (e : PAlgEquiv A B) (b : B) : e (e.symm b) = b :=
  e.right_inv b

/-- Composition `e₁.trans e₂` of `PAlgEquiv` isomorphisms. -/
def trans (e₁ : PAlgEquiv A B) (e₂ : PAlgEquiv B C) : PAlgEquiv A C :=
  { e₁.toOrderIso.trans e₂.toOrderIso with
    map_compl' := fun a ↦ by change e₂ (e₁ aᶜ) = (e₂ (e₁ a))ᶜ; rw [map_compl, map_compl] }

@[simp, grind =] theorem trans_apply (e₁ : PAlgEquiv A B) (e₂ : PAlgEquiv B C) (a : A) :
    PAlgEquiv.trans e₁ e₂ a = e₂ (e₁ a) := rfl

/-- Forgetful conversion from `PAlgEquiv A B` to `PAlgHom A B`. -/
def toPAlgHom (e : PAlgEquiv A B) : PAlgHom A B where
  toLatticeHom := e.toOrderIso.toLatticeHom; map_bot' := e.map_bot; map_compl' := e.map_compl

@[simp, grind =] theorem toPAlgHom_apply (e : PAlgEquiv A B) (a : A) : e.toPAlgHom a = e a := rfl

/-- Upgrade a bijective `PAlgHom` to a `PAlgEquiv`. -/
noncomputable def ofBijective (f : PAlgHom A B) (hf : Function.Bijective f) : PAlgEquiv A B :=
  let iso : A ≃o B :=
    { Equiv.ofBijective f hf with
      map_rel_iff' := fun {a₁ a₂} ↦
        ⟨fun h ↦ by
          have hle : f a₁ ≤ f a₂ := h
          exact inf_eq_left.mp (hf.1 (by rw [map_inf, inf_eq_left.mpr hle])),
         fun h ↦ OrderHomClass.mono f h⟩ }
  { iso with map_compl' := f.map_compl }

@[simp, grind =] theorem ofBijective_apply (f : PAlgHom A B) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a := rfl

/-- Promote any order isomorphism `e : A ≃o B` to `PAlgEquiv A B`. -/
def ofOrderIso (e : A ≃o B) : PAlgEquiv A B :=
  { e with map_compl' := PaperLib.ComplPseudocomplementedLattice.orderIso_map_compl e }

@[simp, grind =] theorem ofOrderIso_apply (e : A ≃o B) (a : A) : ofOrderIso e a = e a := rfl

end PAlgEquiv

end ComplPseudocomplementedLattice

/-! ### First-Order Language and Equational Variety of Distributive $p$-Algebras -/

namespace FirstOrder.Language

/-- Function symbols for distributive $p$-algebras: `sup`, `inf`, `compl`, `bot`, and `top`. -/
inductive PAlgFunc : ℕ → Type
  | sup : PAlgFunc 2 | inf : PAlgFunc 2 | compl : PAlgFunc 1 | bot : PAlgFunc 0 | top : PAlgFunc 0
  deriving DecidableEq

/-- The algebraic first-order language `pAlgLanguage` of distributive $p$-algebras. -/
def pAlgLanguage : Language.{0, 0} :=
  { Functions := PAlgFunc, Relations := fun _ ↦ Empty }
  deriving IsAlgebraic

theorem pAlgLanguage_def :
    pAlgLanguage = { Functions := PAlgFunc, Relations := fun _ ↦ Empty } := rfl

@[simp, grind =] theorem pAlgLanguage_functions : pAlgLanguage.Functions = PAlgFunc := rfl

@[simp, grind =] theorem pAlgLanguage_relations : pAlgLanguage.Relations = fun _ ↦ Empty := rfl

/-- `Fintype` instance on `pAlgLanguage.Symbols` (5 symbols). -/
noncomputable instance instFintypePAlgLanguageSymbols : Fintype pAlgLanguage.Symbols := by
  let symOfFin : Fin 5 → pAlgLanguage.Symbols
    | 0 => Sum.inl ⟨2, .sup⟩ | 1 => Sum.inl ⟨2, .inf⟩ | 2 => Sum.inl ⟨1, .compl⟩
    | 3 => Sum.inl ⟨0, .bot⟩ | 4 => Sum.inl ⟨0, .top⟩
  refine Fintype.ofBijective symOfFin
    ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> cases h <;> rfl, ?_⟩
  rintro (⟨_, f⟩ | ⟨_, r⟩)
  · cases f; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  · exact Empty.elim r

/-- Canonical `pAlgLanguage.Structure` on a pseudocomplemented lattice with `[OrderTop]`. -/
@[instance_reducible]
def pAlgStructure (A : Type*) [ComplPseudocomplementedLattice A] [OrderTop A] :
    pAlgLanguage.Structure A where
  funMap
    | .sup => fun x ↦ x 0 ⊔ x 1 | .inf => fun x ↦ x 0 ⊓ x 1 | .compl => fun x ↦ (x 0)ᶜ
    | .bot => fun _ ↦ ⊥ | .top => fun _ ↦ ⊤
  RelMap r _ := Empty.elim r

section StructureAPI

variable {A B : Type*} [ComplPseudocomplementedLattice A] [OrderTop A]
  [ComplPseudocomplementedLattice B] [OrderTop B]

/-- Binary join term in `pAlgLanguage`. -/
@[reducible] def pAlgSup {α : Type*} (s t : pAlgLanguage.Term α) : pAlgLanguage.Term α :=
  Term.func (L := pAlgLanguage) PAlgFunc.sup ![s, t]

/-- Binary meet term in `pAlgLanguage`. -/
@[reducible] def pAlgInf {α : Type*} (s t : pAlgLanguage.Term α) : pAlgLanguage.Term α :=
  Term.func (L := pAlgLanguage) PAlgFunc.inf ![s, t]

/-- Pseudocomplement term in `pAlgLanguage`. -/
@[reducible] def pAlgCompl {α : Type*} (t : pAlgLanguage.Term α) : pAlgLanguage.Term α :=
  Term.func (L := pAlgLanguage) PAlgFunc.compl ![t]

/-- Bottom constant term in `pAlgLanguage`. -/
@[reducible] def pAlgBot {α : Type*} : pAlgLanguage.Term α :=
  Term.func (L := pAlgLanguage) PAlgFunc.bot Fin.elim0

/-- Top constant term in `pAlgLanguage`. -/
@[reducible] def pAlgTop {α : Type*} : pAlgLanguage.Term α :=
  Term.func (L := pAlgLanguage) PAlgFunc.top Fin.elim0

/-- Folded list meet term in `pAlgLanguage.Term α` with neutral element `pAlgTop`. -/
def finInfTerm {α : Type*} : List (pAlgLanguage.Term α) → pAlgLanguage.Term α
  | [] => pAlgTop | t :: ts => pAlgInf t (finInfTerm ts)

/-- Folded list join term in `pAlgLanguage.Term α` with neutral element `pAlgBot`. -/
def finSupTerm {α : Type*} : List (pAlgLanguage.Term α) → pAlgLanguage.Term α
  | [] => pAlgBot | t :: ts => pAlgSup t (finSupTerm ts)

@[simp] theorem realize_finInfTerm_map {α ι : Type*} [DecidableEq ι] (v : α → A)
    (l : List ι) (f : ι → pAlgLanguage.Term α) :
    @Term.realize pAlgLanguage A (pAlgStructure A) α v (finInfTerm (l.map f)) =
      l.toFinset.inf fun i ↦ @Term.realize pAlgLanguage A (pAlgStructure A) α v (f i) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hstep : @Term.realize pAlgLanguage A (pAlgStructure A) α v
        (pAlgInf (f a) (finInfTerm (t.map f))) =
        @Term.realize pAlgLanguage A (pAlgStructure A) α v (f a) ⊓
          @Term.realize pAlgLanguage A (pAlgStructure A) α v (finInfTerm (t.map f)) := rfl
    rw [List.map_cons, finInfTerm, hstep, ih, List.toFinset_cons, Finset.inf_insert]

@[simp] theorem realize_finSupTerm_map {α ι : Type*} [DecidableEq ι] (v : α → A)
    (l : List ι) (f : ι → pAlgLanguage.Term α) :
    @Term.realize pAlgLanguage A (pAlgStructure A) α v (finSupTerm (l.map f)) =
      l.toFinset.sup fun i ↦ @Term.realize pAlgLanguage A (pAlgStructure A) α v (f i) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hstep : @Term.realize pAlgLanguage A (pAlgStructure A) α v
        (pAlgSup (f a) (finSupTerm (t.map f))) =
        @Term.realize pAlgLanguage A (pAlgStructure A) α v (f a) ⊔
          @Term.realize pAlgLanguage A (pAlgStructure A) α v (finSupTerm (t.map f)) := rfl
    rw [List.map_cons, finSupTerm, hstep, ih, List.toFinset_cons, Finset.sup_insert]

end StructureAPI

end FirstOrder.Language

namespace ComplPseudocomplementedLattice

namespace PAlgHom

open FirstOrder.Language

variable {A B : Type*} [ComplPseudocomplementedLattice A] [OrderTop A]
  [ComplPseudocomplementedLattice B] [OrderTop B]

/-- Convert a `PAlgHom A B` into a first-order `pAlgLanguage`-homomorphism. -/
def toLanguageHom (f : PAlgHom A B) :
    @Hom pAlgLanguage A B (pAlgStructure A) (pAlgStructure B) := by
  let _ := pAlgStructure A; let _ := pAlgStructure B
  exact
    { toFun := f, map_rel' := @fun _ r ↦ Empty.elim r
      map_fun' := @fun _ op x ↦ by
        cases op
        · exact map_sup f (x 0) (x 1)
        · exact map_inf f (x 0) (x 1)
        · exact f.map_compl (x 0)
        · exact f.map_bot
        · exact f.map_top }

@[simp, grind =] theorem toLanguageHom_apply (f : PAlgHom A B) (a : A) :
    f.toLanguageHom a = f a := rfl

/-- Convert an injective `PAlgHom A B` into a first-order `pAlgLanguage`-embedding. -/
def toLanguageEmbedding (f : PAlgHom A B) (hf : Function.Injective f) :
    @Embedding pAlgLanguage A B (pAlgStructure A) (pAlgStructure B) := by
  let _ := pAlgStructure A; let _ := pAlgStructure B
  exact ⟨⟨f, hf⟩, f.toLanguageHom.map_fun', @fun _ r ↦ Empty.elim r⟩

@[simp, grind =] theorem toLanguageEmbedding_apply (f : PAlgHom A B)
    (hf : Function.Injective f) (a : A) : f.toLanguageEmbedding hf a = f a := rfl

/-- Convert a first-order `pAlgLanguage`-homomorphism into a `PAlgHom A B`. -/
def ofLanguageHom
    (f : @Hom pAlgLanguage A B (pAlgStructure A) (pAlgStructure B)) : PAlgHom A B := by
  let _ := pAlgStructure A; let _ := pAlgStructure B
  exact
    { toFun := f, map_sup' := fun a b ↦ f.map_fun PAlgFunc.sup ![a, b]
      map_inf' := fun a b ↦ f.map_fun PAlgFunc.inf ![a, b]
      map_bot' := f.map_fun PAlgFunc.bot Fin.elim0
      map_compl' := fun a ↦ f.map_fun PAlgFunc.compl ![a] }

@[simp, grind =] theorem ofLanguageHom_apply
    (f : @Hom pAlgLanguage A B (pAlgStructure A) (pAlgStructure B)) (a : A) :
    PAlgHom.ofLanguageHom f a = f a := rfl

/-- Canonical equivalence `PAlgHom A B ≃ (A →[pAlgLanguage] B)`. -/
def languageHomEquiv :
    PAlgHom A B ≃ @Hom pAlgLanguage A B (pAlgStructure A) (pAlgStructure B) where
  toFun := PAlgHom.toLanguageHom; invFun := PAlgHom.ofLanguageHom
  left_inv f := PAlgHom.ext fun _ ↦ rfl
  right_inv f := by
    let _ := pAlgStructure A; let _ := pAlgStructure B; exact Hom.ext fun _ ↦ rfl

end PAlgHom

namespace PAlgEquiv

open FirstOrder.Language

variable {A B : Type*} [ComplPseudocomplementedLattice A] [OrderTop A]
  [ComplPseudocomplementedLattice B] [OrderTop B]

/-- Convert a `PAlgEquiv A B` into a first-order `pAlgLanguage`-isomorphism. -/
def toLanguageEquiv (e : PAlgEquiv A B) :
    @Equiv pAlgLanguage A B (pAlgStructure A) (pAlgStructure B) := by
  let _ := pAlgStructure A; let _ := pAlgStructure B
  exact
    { toEquiv := e.toEquiv, map_rel' := @fun _ r ↦ Empty.elim r
      map_fun' := @fun _ op x ↦ by
        cases op
        · exact map_sup e (x 0) (x 1)
        · exact map_inf e (x 0) (x 1)
        · exact e.map_compl (x 0)
        · exact e.map_bot
        · exact e.map_top }

@[simp, grind =] theorem toLanguageEquiv_apply (e : PAlgEquiv A B) (a : A) :
    e.toLanguageEquiv a = e a := rfl

/-- Convert a first-order `pAlgLanguage`-isomorphism into a `PAlgEquiv A B`. -/
def ofLanguageEquiv
    (e : @Equiv pAlgLanguage A B (pAlgStructure A) (pAlgStructure B)) : PAlgEquiv A B := by
  let _ := pAlgStructure A; let _ := pAlgStructure B
  refine
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a₁ a₂} ↦
        ⟨fun h ↦ inf_eq_left.mp (e.injective ((e.map_fun PAlgFunc.inf ![a₁, a₂]).trans
           (inf_eq_left.mpr (h : e a₁ ≤ e a₂)))),
         fun h ↦ inf_eq_left.mp ((e.map_fun PAlgFunc.inf ![a₁, a₂]).symm.trans
           (congrArg e (inf_eq_left.mpr h)))⟩
      map_compl' := fun a ↦ e.map_fun PAlgFunc.compl ![a] }

@[simp, grind =] theorem ofLanguageEquiv_apply
    (e : @Equiv pAlgLanguage A B (pAlgStructure A) (pAlgStructure B)) (a : A) :
    PAlgEquiv.ofLanguageEquiv e a = e a := rfl

/-- Canonical equivalence `PAlgEquiv A B ≃ (A ≃[pAlgLanguage] B)`. -/
def languageEquivEquiv :
    PAlgEquiv A B ≃ @Equiv pAlgLanguage A B (pAlgStructure A) (pAlgStructure B) where
  toFun := PAlgEquiv.toLanguageEquiv; invFun := PAlgEquiv.ofLanguageEquiv
  left_inv e := PAlgEquiv.ext fun _ ↦ rfl
  right_inv e := by
    let _ := pAlgStructure A; let _ := pAlgStructure B
    exact FirstOrder.Language.Equiv.ext fun _ ↦ rfl

end PAlgEquiv

end ComplPseudocomplementedLattice

/-- `pAlgStructure` on an indexed product `∀ i, A i` equipped with
`Pi.instComplPseudocomplementedLattice` and `Pi.instOrderTop`. -/
@[instance_reducible]
def Pi.pAlgStructure {ι : Type*} (A : ι → Type*)
    [∀ i, ComplPseudocomplementedLattice (A i)] [∀ i, OrderTop (A i)] :
    FirstOrder.Language.pAlgLanguage.Structure (∀ i, A i) :=
  FirstOrder.Language.pAlgStructure (∀ i, A i)

namespace FirstOrder.Language

section PiCompatibility

/-- The product `pAlgStructure (∀ i, A i)` coincides with `FirstOrder.Language.piStructure`
over `pAlgLanguage`. -/
theorem pAlgStructure_pi_eq {ι : Type*} (A : ι → Type*)
    [∀ i, ComplPseudocomplementedLattice (A i)] [∀ i, OrderTop (A i)] :
    pAlgStructure (∀ i, A i) =
      @piStructure pAlgLanguage ι A (fun i ↦ pAlgStructure (A i)) := by
  apply Structure.ext
  · funext _ op x; cases op <;> rfl
  · funext _ r; exact Empty.elim r

end PiCompatibility

/-! ### Ribenboim's Finite Equational Axiomatization of Distributive $p$-Algebras -/

/-- Enumeration of the twelve minimal finitary equational axioms (Ribenboim's axiomatization)
cutting out distributive $p$-algebras over `pAlgLanguage`. -/
inductive PAlgEquationalAxiom : Type
  | supComm | supAssoc | infComm | infAssoc | supInfSelf | infSupSelf
  | botSup | topInf | supInfLeft | infComplInf | complBot | complTop
  deriving DecidableEq

/-- `Fintype` instance on `PAlgEquationalAxiom` (12 axioms). -/
instance instFintypePAlgEquationalAxiom : Fintype PAlgEquationalAxiom where
  elems := {.supComm, .supAssoc, .infComm, .infAssoc, .supInfSelf, .infSupSelf,
    .botSup, .topInf, .supInfLeft, .infComplInf, .complBot, .complTop}
  complete x := by
    cases x <;> simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self, or_false,
      or_true]

/-- The finitary `pAlgLanguage`-equation corresponding to each `PAlgEquationalAxiom`. -/
@[reducible]
def PAlgEquationalAxiom.toFinEquation : PAlgEquationalAxiom → pAlgLanguage.FinEquation
  | .supComm => ⟨2, pAlgSup (Term.var 0) (Term.var 1), pAlgSup (Term.var 1) (Term.var 0)⟩
  | .supAssoc => ⟨3, pAlgSup (pAlgSup (Term.var 0) (Term.var 1)) (Term.var 2),
      pAlgSup (Term.var 0) (pAlgSup (Term.var 1) (Term.var 2))⟩
  | .infComm => ⟨2, pAlgInf (Term.var 0) (Term.var 1), pAlgInf (Term.var 1) (Term.var 0)⟩
  | .infAssoc => ⟨3, pAlgInf (pAlgInf (Term.var 0) (Term.var 1)) (Term.var 2),
      pAlgInf (Term.var 0) (pAlgInf (Term.var 1) (Term.var 2))⟩
  | .supInfSelf => ⟨2, pAlgSup (Term.var 0) (pAlgInf (Term.var 0) (Term.var 1)), Term.var 0⟩
  | .infSupSelf => ⟨2, pAlgInf (Term.var 0) (pAlgSup (Term.var 0) (Term.var 1)), Term.var 0⟩
  | .botSup => ⟨1, pAlgSup pAlgBot (Term.var 0), Term.var 0⟩
  | .topInf => ⟨1, pAlgInf pAlgTop (Term.var 0), Term.var 0⟩
  | .supInfLeft => ⟨3, pAlgSup (Term.var 0) (pAlgInf (Term.var 1) (Term.var 2)),
      pAlgInf (pAlgSup (Term.var 0) (Term.var 1)) (pAlgSup (Term.var 0) (Term.var 2))⟩
  | .infComplInf => ⟨2, pAlgInf (Term.var 0) (pAlgCompl (pAlgInf (Term.var 0) (Term.var 1))),
      pAlgInf (Term.var 0) (pAlgCompl (Term.var 1))⟩
  | .complBot => ⟨0, pAlgCompl pAlgBot, pAlgTop⟩
  | .complTop => ⟨0, pAlgCompl pAlgTop, pAlgBot⟩

/-- The equational variety `pAlgVariety` of distributive $p$-algebras over `pAlgLanguage`. -/
def pAlgVariety : pAlgLanguage.Variety := ⟨Set.range PAlgEquationalAxiom.toFinEquation⟩

theorem pAlgVariety_def : pAlgVariety = ⟨Set.range PAlgEquationalAxiom.toFinEquation⟩ := rfl

private theorem inf_compl_inf_eq {A : Type*} [ComplPseudocomplementedLattice A] (x y : A) :
    x ⊓ (x ⊓ y)ᶜ = x ⊓ yᶜ := by
  refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
  · rw [← PaperLib.ComplPseudocomplementedLattice.inf_eq_bot_iff, ← inf_assoc, inf_comm y x,
      PaperLib.ComplPseudocomplementedLattice.inf_compl_eq_bot]
  · exact inf_le_right.trans (PaperLib.ComplPseudocomplementedLattice.compl_anti inf_le_right)

/-- Every distributive pseudocomplemented lattice `(A, ⊔, ⊓, ᶜ, ⊥, ⊤)` models `pAlgVariety`. -/
theorem models_pAlgVariety_of_complPseudocomplementedLattice (A : Type w)
    [ComplPseudocomplementedLattice A] [OrderTop A] [IsDistribLattice A] :
    @Variety.Models pAlgLanguage pAlgVariety A (pAlgStructure A) := by
  let _ := pAlgStructure A; rintro _ ⟨ax, rfl⟩
  cases ax <;> rw [satisfiesEquation_iff] <;> intro v
  · exact sup_comm (v 0) (v 1)
  · exact sup_assoc (v 0) (v 1) (v 2)
  · exact inf_comm (v 0) (v 1)
  · exact inf_assoc (v 0) (v 1) (v 2)
  · exact sup_inf_self
  · exact inf_sup_self
  · exact bot_sup_eq (v 0)
  · exact top_inf_eq (v 0)
  · exact IsDistribLattice.sup_inf_left (v 0) (v 1) (v 2)
  · exact inf_compl_inf_eq (v 0) (v 1)
  · exact PaperLib.ComplPseudocomplementedLattice.compl_bot_eq_top
  · exact PaperLib.ComplPseudocomplementedLattice.compl_top_eq_bot

private lemma realize_pAlgSup {A : Type w} [str : pAlgLanguage.Structure A] {α : Type*}
    (v : α → A) (s t : pAlgLanguage.Term α) :
    @Term.realize pAlgLanguage A str α v (pAlgSup s t) =
      @Structure.funMap pAlgLanguage A str 2 PAlgFunc.sup
        ![@Term.realize pAlgLanguage A str α v s, @Term.realize pAlgLanguage A str α v t] :=
  congrArg (@Structure.funMap pAlgLanguage A str 2 PAlgFunc.sup)
    (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_pAlgInf {A : Type w} [str : pAlgLanguage.Structure A] {α : Type*}
    (v : α → A) (s t : pAlgLanguage.Term α) :
    @Term.realize pAlgLanguage A str α v (pAlgInf s t) =
      @Structure.funMap pAlgLanguage A str 2 PAlgFunc.inf
        ![@Term.realize pAlgLanguage A str α v s, @Term.realize pAlgLanguage A str α v t] :=
  congrArg (@Structure.funMap pAlgLanguage A str 2 PAlgFunc.inf)
    (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_pAlgCompl {A : Type w} [str : pAlgLanguage.Structure A] {α : Type*}
    (v : α → A) (t : pAlgLanguage.Term α) :
    @Term.realize pAlgLanguage A str α v (pAlgCompl t) =
      @Structure.funMap pAlgLanguage A str 1 PAlgFunc.compl
        ![@Term.realize pAlgLanguage A str α v t] :=
  congrArg (@Structure.funMap pAlgLanguage A str 1 PAlgFunc.compl)
    (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_pAlgBot {A : Type w} [str : pAlgLanguage.Structure A] {α : Type*}
    (v : α → A) :
    @Term.realize pAlgLanguage A str α v pAlgBot =
      @Structure.funMap pAlgLanguage A str 0 PAlgFunc.bot ![] :=
  congrArg (@Structure.funMap pAlgLanguage A str 0 PAlgFunc.bot) (Subsingleton.elim _ ![])

private lemma realize_pAlgTop {A : Type w} [str : pAlgLanguage.Structure A] {α : Type*}
    (v : α → A) :
    @Term.realize pAlgLanguage A str α v pAlgTop =
      @Structure.funMap pAlgLanguage A str 0 PAlgFunc.top ![] :=
  congrArg (@Structure.funMap pAlgLanguage A str 0 PAlgFunc.top) (Subsingleton.elim _ ![])

/-- Canonical `ComplPseudocomplementedLattice A` induced by a model of `pAlgVariety`. -/
@[instance_reducible]
def pAlgVariety.toComplPseudocomplementedLattice {A : Type w} [str : pAlgLanguage.Structure A]
    (hA : pAlgVariety.Models A) : ComplPseudocomplementedLattice A :=
  let _ : Max A := ⟨fun a b ↦ Structure.funMap (L := pAlgLanguage) PAlgFunc.sup ![a, b]⟩
  let _ : Min A := ⟨fun a b ↦ Structure.funMap (L := pAlgLanguage) PAlgFunc.inf ![a, b]⟩
  let _ : Compl A := ⟨fun a ↦ Structure.funMap (L := pAlgLanguage) PAlgFunc.compl ![a]⟩
  let botVal : A := Structure.funMap (L := pAlgLanguage) PAlgFunc.bot ![]
  let topVal : A := Structure.funMap (L := pAlgLanguage) PAlgFunc.top ![]
  have hax : ∀ ax : PAlgEquationalAxiom,
      SatisfiesEquation A ax.toFinEquation.2.1 ax.toFinEquation.2.2 :=
    fun ax ↦ hA ax.toFinEquation ⟨ax, rfl⟩
  have hinfComm : ∀ a b : A, a ⊓ b = b ⊓ a := fun a b ↦ by
    have h := hax .infComm ![a, b]; rw [realize_pAlgInf, realize_pAlgInf] at h; exact h
  have hinfAssoc : ∀ a b c : A, (a ⊓ b) ⊓ c = a ⊓ (b ⊓ c) := fun a b c ↦ by
    have h := hax .infAssoc ![a, b, c]
    rw [realize_pAlgInf, realize_pAlgInf, realize_pAlgInf, realize_pAlgInf] at h; exact h
  have hinfSup : ∀ a b : A, a ⊓ (a ⊔ b) = a := fun a b ↦ by
    have h := hax .infSupSelf ![a, b]; rw [realize_pAlgInf, realize_pAlgSup] at h; exact h
  let lat : Lattice A := Lattice.mk'
    (fun a b ↦ by
      have h := hax .supComm ![a, b]; rw [realize_pAlgSup, realize_pAlgSup] at h; exact h)
    (fun a b c ↦ by
      have h := hax .supAssoc ![a, b, c]
      rw [realize_pAlgSup, realize_pAlgSup, realize_pAlgSup, realize_pAlgSup] at h; exact h)
    hinfComm hinfAssoc
    (fun a b ↦ by
      have h := hax .supInfSelf ![a, b]; rw [realize_pAlgSup, realize_pAlgInf] at h; exact h)
    hinfSup
  have hbotSup : ∀ a : A, botVal ⊔ a = a := fun a ↦ by
    have h := hax .botSup ![a]; rw [realize_pAlgSup, realize_pAlgBot] at h; exact h
  have htopInf : ∀ a : A, topVal ⊓ a = a := fun a ↦ by
    have h := hax .topInf ![a]; rw [realize_pAlgInf, realize_pAlgTop] at h; exact h
  have hinfCompl : ∀ a b : A, a ⊓ (a ⊓ b)ᶜ = a ⊓ bᶜ := fun a b ↦ by
    have h := hax .infComplInf ![a, b]
    rw [realize_pAlgInf, realize_pAlgCompl, realize_pAlgInf, realize_pAlgInf, realize_pAlgCompl]
      at h
    exact h
  have hcomplBot : botValᶜ = topVal := by
    have h := hax .complBot ![]; rw [realize_pAlgCompl, realize_pAlgBot, realize_pAlgTop] at h
    exact h
  have hcomplTop : topValᶜ = botVal := by
    have h := hax .complTop ![]; rw [realize_pAlgCompl, realize_pAlgTop, realize_pAlgBot] at h
    exact h
  let obot : OrderBot A :=
    { bot := botVal, bot_le := fun a ↦ (@sup_eq_right A lat.toSemilatticeSup _ _).mp (hbotSup a) }
  have hinfBot : ∀ a : A, a ⊓ botVal = botVal := fun a ↦ by
    rw [← hbotSup a, hinfComm (botVal ⊔ a) botVal, hinfSup botVal a]
  have hinfTopR : ∀ a : A, a ⊓ topVal = a := fun a ↦ (hinfComm a topVal).trans (htopInf a)
  have hselfCompl : ∀ a : A, a ⊓ aᶜ = botVal := fun a ↦ by
    calc a ⊓ aᶜ = a ⊓ (a ⊓ topVal)ᶜ := by rw [hinfTopR]
      _ = a ⊓ topValᶜ := hinfCompl a topVal
      _ = botVal := by rw [hcomplTop, hinfBot]
  { toLattice := lat, toOrderBot := obot, toCompl := ‹Compl A›
    inf_eq_bot_iff_le_compl := fun x y ↦
      ⟨fun hxy ↦ by
        have hy : y ⊓ xᶜ = y := by
          calc y ⊓ xᶜ = (y ⊓ topVal) ⊓ xᶜ := by rw [hinfTopR]
            _ = y ⊓ (topVal ⊓ xᶜ) := hinfAssoc y topVal xᶜ
            _ = y ⊓ xᶜ := by rw [hinfComm topVal xᶜ, hinfTopR]
            _ = y ⊓ (y ⊓ x)ᶜ := (hinfCompl y x).symm
            _ = y ⊓ botValᶜ := by rw [hinfComm y x]; exact congrArg (y ⊓ ·ᶜ) hxy
            _ = y := by rw [hcomplBot, hinfTopR]
        exact (@inf_eq_left A lat.toSemilatticeInf _ _).mp hy,
       fun hyx ↦ by
        have hle : @LE.le A lat.toLE (x ⊓ y) botVal :=
          (@inf_le_inf_left A lat.toSemilatticeInf _ _ x hyx).trans_eq (hselfCompl x)
        exact @le_antisymm A lat.toPartialOrder _ _ hle (obot.bot_le _)⟩ }

/-- Canonical `OrderTop A` induced by a model of `pAlgVariety`. -/
@[instance_reducible]
def pAlgVariety.toOrderTop {A : Type w} [str : pAlgLanguage.Structure A]
    (hA : pAlgVariety.Models A) :
    @OrderTop A (pAlgVariety.toComplPseudocomplementedLattice hA).toLE :=
  let _ := (pAlgVariety.toComplPseudocomplementedLattice hA).toLattice
  { top := Structure.funMap (L := pAlgLanguage) PAlgFunc.top ![]
    le_top := fun a ↦ inf_eq_right.mp (by
      have h := satisfiesEquation_iff.mp (hA _ ⟨.topInf, rfl⟩) ![a]
      rw [realize_pAlgInf, realize_pAlgTop] at h; exact h) }

/-- Canonical `IsDistribLattice A` induced by a model of `pAlgVariety`. -/
theorem pAlgVariety.toIsDistribLattice {A : Type w} [str : pAlgLanguage.Structure A]
    (hA : pAlgVariety.Models A) :
    @IsDistribLattice A (pAlgVariety.toComplPseudocomplementedLattice hA).toLattice :=
  let _ := (pAlgVariety.toComplPseudocomplementedLattice hA).toLattice
  ⟨fun x y z ↦ by
    have h := satisfiesEquation_iff.mp (hA _ ⟨.supInfLeft, rfl⟩) ![x, y, z]
    rw [realize_pAlgSup, realize_pAlgInf, realize_pAlgInf, realize_pAlgSup, realize_pAlgSup] at h
    exact h.symm.le⟩

/-- Coherence theorem: `pAlgStructure` built from the canonical instances of `pAlgVariety.Models A`
coincides with the original `pAlgLanguage.Structure A`. -/
theorem pAlgVariety.pAlgStructure_toComplPseudocomplementedLattice {A : Type w}
    [str : pAlgLanguage.Structure A] (hA : pAlgVariety.Models A) :
    @pAlgStructure A (pAlgVariety.toComplPseudocomplementedLattice hA) (pAlgVariety.toOrderTop hA) =
      str := by
  apply Structure.ext
  · funext _ op x
    rcases op with _ | _ | _ | _ | _
    · exact congrArg (@Structure.funMap pAlgLanguage A str 2 PAlgFunc.sup)
        (funext fun i ↦ by fin_cases i <;> rfl)
    · exact congrArg (@Structure.funMap pAlgLanguage A str 2 PAlgFunc.inf)
        (funext fun i ↦ by fin_cases i <;> rfl)
    · exact congrArg (@Structure.funMap pAlgLanguage A str 1 PAlgFunc.compl)
        (funext fun i ↦ by fin_cases i; rfl)
    · exact congrArg (@Structure.funMap pAlgLanguage A str 0 PAlgFunc.bot) (Subsingleton.elim _ _)
    · exact congrArg (@Structure.funMap pAlgLanguage A str 0 PAlgFunc.top) (Subsingleton.elim _ _)
  · funext _ r; exact Empty.elim r

/-- Characterization of `pAlgVariety.Models A` as structures induced by distributive
pseudocomplemented lattices. -/
theorem models_pAlgVariety_iff (A : Type w) [str : pAlgLanguage.Structure A] :
    pAlgVariety.Models A ↔
      ∃ (instP : ComplPseudocomplementedLattice A) (instT : @OrderTop A instP.toLE),
        @IsDistribLattice A instP.toLattice ∧ @pAlgStructure A instP instT = str := by
  refine ⟨fun hA ↦ ⟨pAlgVariety.toComplPseudocomplementedLattice hA, pAlgVariety.toOrderTop hA,
    pAlgVariety.toIsDistribLattice hA,
    pAlgVariety.pAlgStructure_toComplPseudocomplementedLattice hA⟩, ?_⟩
  rintro ⟨instP, instT, instD, rfl⟩; exact models_pAlgVariety_of_complPseudocomplementedLattice A

end FirstOrder.Language
