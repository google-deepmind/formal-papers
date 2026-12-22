module

public import PaperLib.Order.Lattice.MacNeilleCompletion
public import PaperLib.Order.Lattice.Orthoposet.Basic

/-!
# Complete Ortholattices, Morphisms, Subortholattices, and MacNeille Completions

This module develops complete ortholattices (`CompleteOrtholattice`), bundled ortholattice
homomorphisms (`OrtholatticeHom`, infix `→ₒ`) and isomorphisms (`OrtholatticeEquiv`, infix
`≃ₒ`), bundled ortholattice subalgebras (`Subortholattice`), and MacLaren's theorem that the
Dedekind–MacNeille completion `DedekindCut P` of any orthoposet `P` (in particular any
ortholattice `L`) is a complete ortholattice whose principal embedding preserves all existing
suprema and infima (Day's regular completion property).

## Main declarations

- `CompleteOrtholattice`, `CompleteBooleanAlgebra.toCompleteOrtholattice`,
  `ClosedSubmodule.instCompleteOrtholattice`: complete ortholattices extending `CompleteLattice`
  and `Ortholattice` without lattice diamonds.
- `OrtholatticeHom`, `OrtholatticeEquiv`, `OrtholatticeHom.range`,
  `OrtholatticeHom.rangeRestrict`, `OrtholatticeHom.equivRange`: bundled morphisms,
  isomorphisms, range subortholattices, and corestriction equivalences.
- `Subortholattice`, `Subortholattice.instOrtholattice`, `Subortholattice.subtype`: `SetLike`
  ortholattice subalgebras inheriting `Ortholattice` and injective inclusion morphisms.
- `DedekindCut.instCompl`, `DedekindCut.instCompleteOrtholattice`,
  `DedekindCut.instOrtholattice`, `DedekindCut.principal_compl`,
  `DedekindCut.principalOrtholatticeHom`, `DedekindCut.isRegularCompletion_principal`:
  MacLaren–Day regular completion of orthoposets and ortholattices.

## References

* Chun-Yu Lin, Joseph McDonald, *Functional monadic ortholattices and locally finite $σ$-free
  polyadic ortholattices*, arXiv:2506.08271 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-- A complete ortholattice is both a complete lattice and an ortholattice sharing the same
underlying lattice and bounded order structure. -/
class CompleteOrtholattice (L : Type*) extends CompleteLattice L, Ortholattice L

instance (priority := 100) CompleteBooleanAlgebra.toCompleteOrtholattice
    {L : Type*} [CompleteBooleanAlgebra L] : CompleteOrtholattice L where
  __ := (inferInstance : CompleteLattice L)
  __ := BooleanAlgebra.toOrtholattice

instance ClosedSubmodule.instCompleteOrtholattice {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    CompleteOrtholattice (ClosedSubmodule 𝕜 E) where
  __ := (inferInstance : CompleteLattice (ClosedSubmodule 𝕜 E))
  __ := ClosedSubmodule.instOrthomodularLattice.toOrtholattice

namespace Ortholattice

/-- Convert a distributive ortholattice into a Boolean algebra sharing its `Lattice`,
`BoundedOrder`, and `Compl` instances. -/
@[instance_reducible]
def toBooleanAlgebraOfDistrib {L : Type*} [Ortholattice L]
    (hdist : ∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) : BooleanAlgebra L :=
  let ld : DistribLattice L :=
    { (inferInstance : Lattice L) with
      le_sup_inf := fun x y z ↦ by
        have hc := congrArg Compl.compl (hdist xᶜ yᶜ zᶜ)
        simpa only [compl_inf, compl_sup, compl_compl] using hc.ge }
  { ld, (inferInstance : BoundedOrder L), (inferInstance : Compl L) with
    sdiff := fun x y ↦ x ⊓ yᶜ
    sdiff_eq := fun _ _ ↦ rfl
    himp := fun x y ↦ xᶜ ⊔ y
    himp_eq := fun _ _ ↦ sup_comm _ _
    inf_compl_le_bot := fun x ↦ (inf_compl_eq_bot x).le
    top_le_sup_compl := fun x ↦ (sup_compl_eq_top x).ge }

end Ortholattice

/-- A bundled homomorphism of ortholattices preserving `⊔`, `⊓`, `⊤`, `⊥`, and `ᶜ`. -/
structure OrtholatticeHom (A B : Type*) [Ortholattice A] [Ortholattice B]
    extends BoundedLatticeHom A B where
  /-- Every ortholattice homomorphism commutes with orthocomplementation `ᶜ`. -/
  map_compl' : ∀ a : A, toFun aᶜ = (toFun a)ᶜ

@[inherit_doc]
scoped[Ortholattice] infixr:25 " →ₒ " => OrtholatticeHom

open scoped Ortholattice

namespace OrtholatticeHom

section Basic

variable {A B C D : Type*} [Ortholattice A] [Ortholattice B] [Ortholattice C] [Ortholattice D]

/-- `FunLike` instance for `OrtholatticeHom`. -/
instance instFunLike : FunLike (A →ₒ B) A B where
  coe f := f.toBoundedLatticeHom
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `BoundedLatticeHomClass` instance for `OrtholatticeHom`. -/
instance instBoundedLatticeHomClass : BoundedLatticeHomClass (A →ₒ B) A B where
  map_sup f := map_sup f.toBoundedLatticeHom
  map_inf f := map_inf f.toBoundedLatticeHom
  map_top f := map_top f.toBoundedLatticeHom
  map_bot f := map_bot f.toBoundedLatticeHom

/-- Pointwise extensionality for ortholattice homomorphisms. -/
@[ext] theorem ext {f g : A →ₒ B} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `f.toBoundedLatticeHom` agrees with `f`. -/
@[simp, grind =] theorem toBoundedLatticeHom_apply (f : A →ₒ B) (a : A) :
    f.toBoundedLatticeHom a = f a := rfl

/-- Every ortholattice homomorphism commutes with `ᶜ`. -/
@[simp, grind =] theorem map_compl (f : A →ₒ B) (a : A) : f aᶜ = (f a)ᶜ := f.map_compl' a

/-- Every ortholattice homomorphism is monotone. -/
theorem mono (f : A →ₒ B) : Monotone f := OrderHomClass.mono f

variable (A) in
/-- The identity ortholattice homomorphism on `A`. -/
protected def id : A →ₒ A where
  toBoundedLatticeHom := BoundedLatticeHom.id A
  map_compl' _ := rfl

/-- Pointwise evaluation of `OrtholatticeHom.id`. -/
@[simp, grind =] theorem id_apply (a : A) : OrtholatticeHom.id A a = a := rfl

/-- Composition of ortholattice homomorphisms. -/
def comp (g : B →ₒ C) (f : A →ₒ B) : A →ₒ C where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_compl' a := by
    change g (f aᶜ) = (g (f a))ᶜ
    rw [f.map_compl, g.map_compl]

/-- Pointwise evaluation of `OrtholatticeHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : B →ₒ C) (f : A →ₒ B) (a : A) :
    (g.comp f) a = g (f a) := rfl

/-- Associativity of ortholattice homomorphism composition. -/
theorem comp_assoc (h : C →ₒ D) (g : B →ₒ C) (f : A →ₒ B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for ortholattice homomorphism composition. -/
@[simp, grind =] theorem comp_id (f : A →ₒ B) : f.comp (OrtholatticeHom.id A) = f := by
  ext a; rfl

/-- Left identity law for ortholattice homomorphism composition. -/
@[simp, grind =] theorem id_comp (f : A →ₒ B) : (OrtholatticeHom.id B).comp f = f := by
  ext a; rfl

/-- An injective ortholattice homomorphism reflects and preserves the partial order. -/
theorem map_le_map_iff_of_injective {f : A →ₒ B} (hf : Function.Injective f) {a b : A} :
    f a ≤ f b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ f.mono h⟩
  have hinf : f (a ⊓ b) = f a := by rw [map_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp (hf hinf)

/-- View an injective ortholattice homomorphism as an `OrderEmbedding`. -/
def toOrderEmbedding (f : A →ₒ B) (hf : Function.Injective f) : A ↪o B where
  toFun := f
  inj' := hf
  map_rel_iff' := map_le_map_iff_of_injective hf

/-- Pointwise evaluation of `OrtholatticeHom.toOrderEmbedding`. -/
@[simp, grind =] theorem toOrderEmbedding_apply (f : A →ₒ B) (hf : Function.Injective f) (a : A) :
    f.toOrderEmbedding hf a = f a := rfl

/-- Construct an ortholattice homomorphism from a function preserving `⊤`, `⊥`, `ᶜ`, binary joins,
and binary meets. -/
def ofMapInfSupCompl (f : A → B) (htop : f ⊤ = ⊤) (hbot : f ⊥ = ⊥)
    (hcompl : ∀ a : A, f aᶜ = (f a)ᶜ) (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b)
    (hinf : ∀ a b : A, f (a ⊓ b) = f a ⊓ f b) : A →ₒ B where
  toFun := f
  map_sup' := hsup
  map_inf' := hinf
  map_top' := htop
  map_bot' := hbot
  map_compl' := hcompl

/-- Pointwise evaluation of `OrtholatticeHom.ofMapInfSupCompl`. -/
@[simp, grind =] theorem ofMapInfSupCompl_apply (f : A → B) (htop : f ⊤ = ⊤) (hbot : f ⊥ = ⊥)
    (hcompl : ∀ a : A, f aᶜ = (f a)ᶜ) (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b)
    (hinf : ∀ a b : A, f (a ⊓ b) = f a ⊓ f b) (a : A) :
    ofMapInfSupCompl f htop hbot hcompl hsup hinf a = f a := rfl

end Basic

end OrtholatticeHom

/-- A bundled isomorphism of ortholattices: an order isomorphism commuting with `ᶜ`. -/
structure OrtholatticeEquiv (A B : Type*) [Ortholattice A] [Ortholattice B] extends A ≃o B where
  /-- Every ortholattice isomorphism commutes with orthocomplementation `ᶜ`. -/
  map_compl' : ∀ a : A, toFun aᶜ = (toFun a)ᶜ

@[inherit_doc]
scoped[Ortholattice] infixl:25 " ≃ₒ " => OrtholatticeEquiv

namespace OrtholatticeEquiv

section Basic

variable {A B C : Type*} [Ortholattice A] [Ortholattice B] [Ortholattice C]

/-- `EquivLike` instance for `OrtholatticeEquiv`. -/
instance instEquivLike : EquivLike (A ≃ₒ B) A B where
  coe e := e.toRelIso
  inv e := e.toRelIso.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact OrderIso.ext h₁

/-- `OrderIsoClass` instance for `OrtholatticeEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (A ≃ₒ B) A B where
  map_le_map_iff e _ _ := e.map_rel_iff'

/-- Pointwise extensionality for ortholattice isomorphisms. -/
@[ext] theorem ext {e₁ e₂ : A ≃ₒ B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercion of `e.toRelIso` agrees with `e`. -/
@[simp, grind =] theorem toRelIso_apply (e : A ≃ₒ B) (a : A) : e.toRelIso a = e a := rfl

/-- Every ortholattice isomorphism commutes with `ᶜ`. -/
@[simp, grind =] theorem map_compl (e : A ≃ₒ B) (a : A) : e aᶜ = (e a)ᶜ := e.map_compl' a

/-- View an ortholattice isomorphism as an `OrtholatticeHom`. -/
def toOrtholatticeHom (e : A ≃ₒ B) : A →ₒ B where
  toBoundedLatticeHom := OrderIso.toBoundedLatticeHom e.toRelIso
  map_compl' := e.map_compl

/-- Pointwise evaluation of `OrtholatticeEquiv.toOrtholatticeHom`. -/
@[simp, grind =] theorem toOrtholatticeHom_apply (e : A ≃ₒ B) (a : A) :
    e.toOrtholatticeHom a = e a := rfl

variable (A) in
/-- Identity ortholattice isomorphism on `A`. -/
def refl : A ≃ₒ A where
  toRelIso := OrderIso.refl A
  map_compl' _ := rfl

/-- Pointwise evaluation of `OrtholatticeEquiv.refl`. -/
@[simp, grind =] theorem refl_apply (a : A) : refl A a = a := rfl

/-- Inverse of an ortholattice isomorphism. -/
def symm (e : A ≃ₒ B) : B ≃ₒ A where
  toRelIso := e.toRelIso.symm
  map_compl' b := e.toRelIso.injective <| by
    have hb₁ : e (e.toRelIso.symm bᶜ) = bᶜ := e.toRelIso.apply_symm_apply bᶜ
    have hb₂ : e (e.toRelIso.symm b) = b := e.toRelIso.apply_symm_apply b
    change e (e.toRelIso.symm bᶜ) = e (e.toRelIso.symm b)ᶜ
    rw [hb₁, e.map_compl, hb₂]

/-- Left cancellation `e.symm (e a) = a`. -/
@[simp, grind =] theorem symm_apply_apply (e : A ≃ₒ B) (a : A) : e.symm (e a) = a :=
  e.left_inv a

/-- Right cancellation `e (e.symm b) = b`. -/
@[simp, grind =] theorem apply_symm_apply (e : A ≃ₒ B) (b : B) : e (e.symm b) = b :=
  e.right_inv b

/-- Double symmetry `e.symm.symm = e`. -/
@[simp, grind =] theorem symm_symm (e : A ≃ₒ B) : e.symm.symm = e := rfl

/-- Transitive composition of ortholattice isomorphisms. -/
def trans (e₁ : A ≃ₒ B) (e₂ : B ≃ₒ C) : A ≃ₒ C where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_compl' a := by
    change e₂ (e₁ aᶜ) = (e₂ (e₁ a))ᶜ
    rw [e₁.map_compl, e₂.map_compl]

/-- Pointwise evaluation of `OrtholatticeEquiv.trans`. -/
@[simp, grind =] theorem trans_apply (e₁ : A ≃ₒ B) (e₂ : B ≃ₒ C) (a : A) :
    (e₁.trans e₂) a = e₂ (e₁ a) := rfl

/-- Construct an `OrtholatticeEquiv` from a bijective `OrtholatticeHom`. -/
noncomputable def ofBijective (f : A →ₒ B) (hf : Function.Bijective f) : A ≃ₒ B :=
  { OrderIso.ofRelIsoLT
      { toEquiv := Equiv.ofBijective f hf
        map_rel_iff' := fun {a b} ↦ by
          change f a < f b ↔ a < b
          exact lt_iff_lt_of_le_iff_le' (f.map_le_map_iff_of_injective hf.1)
            (f.map_le_map_iff_of_injective hf.1) } with
    map_compl' := f.map_compl }

/-- Pointwise evaluation of `OrtholatticeEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : A →ₒ B) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a := rfl

end Basic

end OrtholatticeEquiv

/-- A subortholattice of an ortholattice `A` is a sublattice containing `⊥` and closed under
orthocomplementation `ᶜ` (and hence also containing `⊤ = ⊥ᶜ`). -/
structure Subortholattice (A : Type*) [Ortholattice A] extends Sublattice A where
  /-- A subortholattice contains `⊥`. -/
  bot_mem' : (⊥ : A) ∈ carrier
  /-- A subortholattice is closed under orthocomplementation `ᶜ`. -/
  compl_mem' : ∀ ⦃a : A⦄, a ∈ carrier → aᶜ ∈ carrier

namespace Subortholattice

section Basic

variable {A : Type*} [Ortholattice A]

/-- `SetLike` instance on `Subortholattice A`. -/
instance instSetLike : SetLike (Subortholattice A) A where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr; exact SetLike.coe_injective h

/-- Partial order by inclusion on `Subortholattice A`. -/
instance instPartialOrder : PartialOrder (Subortholattice A) := .ofSetLike (Subortholattice A)

/-- Extensionality for subortholattices. -/
@[ext] theorem ext {S T : Subortholattice A} (h : ∀ a : A, a ∈ S ↔ a ∈ T) : S = T :=
  SetLike.ext h

/-- A subortholattice contains `⊥`. -/
theorem bot_mem (S : Subortholattice A) : (⊥ : A) ∈ S := S.bot_mem'

/-- A subortholattice is closed under `ᶜ`. -/
theorem compl_mem (S : Subortholattice A) {a : A} (ha : a ∈ S) : aᶜ ∈ S := S.compl_mem' ha

/-- A subortholattice contains `⊤`. -/
theorem top_mem (S : Subortholattice A) : (⊤ : A) ∈ S :=
  Ortholattice.compl_bot (L := A) ▸ S.compl_mem S.bot_mem

/-- A subortholattice is closed under binary joins `⊔`. -/
theorem sup_mem (S : Subortholattice A) {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⊔ b ∈ S :=
  S.toSublattice.sup_mem ha hb

/-- A subortholattice is closed under binary meets `⊓`. -/
theorem inf_mem (S : Subortholattice A) {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⊓ b ∈ S :=
  S.toSublattice.inf_mem ha hb

/-- Every subortholattice inherits a canonical `Ortholattice` structure. -/
instance instOrtholattice (S : Subortholattice A) : Ortholattice S where
  __ := S.toSublattice.instLatticeCoe
  bot := ⟨⊥, S.bot_mem⟩
  top := ⟨⊤, S.top_mem⟩
  le_top x := le_top (a := (x : A))
  bot_le x := bot_le (a := (x : A))
  compl x := ⟨(x : A)ᶜ, S.compl_mem x.property⟩
  compl_compl x := Subtype.ext (Ortholattice.compl_compl (x : A))
  compl_anti h := Ortholattice.compl_anti h
  inf_compl_eq_bot x := Subtype.ext (Ortholattice.inf_compl_eq_bot (x : A))
  sup_compl_eq_top x := Subtype.ext (Ortholattice.sup_compl_eq_top (x : A))

/-- Coercion of `⊥` in a subortholattice is `⊥`. -/
@[norm_cast] theorem coe_bot (S : Subortholattice A) : ((⊥ : S) : A) = ⊥ := rfl

/-- Coercion of `⊤` in a subortholattice is `⊤`. -/
@[norm_cast] theorem coe_top (S : Subortholattice A) : ((⊤ : S) : A) = ⊤ := rfl

/-- Coercion of `xᶜ` in a subortholattice is `(x : A)ᶜ`. -/
@[simp, norm_cast, grind =] theorem coe_compl (S : Subortholattice A) (x : S) :
    ((xᶜ : S) : A) = (x : A)ᶜ := rfl

/-- Coercion of `x ⊔ y` in a subortholattice is `(x : A) ⊔ (y : A)`. -/
@[simp, norm_cast, grind =] theorem coe_sup (S : Subortholattice A) (x y : S) :
    ((x ⊔ y : S) : A) = (x : A) ⊔ (y : A) := rfl

/-- Coercion of `x ⊓ y` in a subortholattice is `(x : A) ⊓ (y : A)`. -/
@[simp, norm_cast, grind =] theorem coe_inf (S : Subortholattice A) (x y : S) :
    ((x ⊓ y : S) : A) = (x : A) ⊓ (y : A) := rfl

/-- Canonical inclusion morphism `S →ₒ A` of a subortholattice `S`. -/
def subtype (S : Subortholattice A) : S →ₒ A where
  toFun := Subtype.val
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_compl' _ := rfl

/-- Pointwise evaluation of `Subortholattice.subtype`. -/
@[simp, grind =] theorem subtype_apply (S : Subortholattice A) (x : S) :
    S.subtype x = (x : A) := rfl

/-- The inclusion morphism `Subortholattice.subtype` is injective. -/
theorem subtype_injective (S : Subortholattice A) : Function.Injective S.subtype :=
  Subtype.coe_injective

end Basic

end Subortholattice

namespace OrtholatticeHom

section Range

variable {A B : Type*} [Ortholattice A] [Ortholattice B]

/-- The image subortholattice `f.range : Subortholattice B` of an ortholattice homomorphism
`f : A →ₒ B`. -/
def range (f : A →ₒ B) : Subortholattice B where
  carrier := Set.range f
  supClosed' := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a ⊔ b, map_sup f a b⟩
  infClosed' := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a ⊓ b, map_inf f a b⟩
  bot_mem' := ⟨⊥, map_bot f⟩
  compl_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨aᶜ, f.map_compl a⟩

/-- Membership in `f.range` is membership in `Set.range f`. -/
@[simp, grind =] theorem mem_range {f : A →ₒ B} {b : B} : b ∈ f.range ↔ ∃ a : A, f a = b :=
  Iff.rfl

/-- Corestriction of `f : A →ₒ B` onto its range `f.range`. -/
def rangeRestrict (f : A →ₒ B) : A →ₒ f.range where
  toFun a := ⟨f a, a, rfl⟩
  map_sup' a b := Subtype.ext (map_sup f a b)
  map_inf' a b := Subtype.ext (map_inf f a b)
  map_top' := Subtype.ext (map_top f)
  map_bot' := Subtype.ext (map_bot f)
  map_compl' a := Subtype.ext (f.map_compl a)

/-- Pointwise evaluation of `OrtholatticeHom.rangeRestrict`. -/
@[simp, grind =] theorem coe_rangeRestrict (f : A →ₒ B) (a : A) :
    (f.rangeRestrict a : B) = f a := rfl

/-- Corestriction `f.rangeRestrict` is surjective onto `f.range`. -/
theorem rangeRestrict_surjective (f : A →ₒ B) : Function.Surjective f.rangeRestrict :=
  fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩

/-- An injective ortholattice homomorphism induces an isomorphism `A ≃ₒ f.range`. -/
noncomputable def equivRange (f : A →ₒ B) (hf : Function.Injective f) : A ≃ₒ f.range :=
  OrtholatticeEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

/-- Pointwise evaluation of `OrtholatticeHom.equivRange`. -/
@[simp, grind =] theorem coe_equivRange (f : A →ₒ B) (hf : Function.Injective f) (a : A) :
    (f.equivRange hf a : B) = f a := rfl

end Range

end OrtholatticeHom

namespace DedekindCut

section MacNeilleOrthoposet

variable {P : Type*} [PaperLib.Orthoposet P]

private lemma upperBounds_image_compl_intent (C : DedekindCut P) :
    upperBounds (Compl.compl '' C.intent) = Compl.compl '' C.extent := by
  ext b
  constructor
  · intro hb
    refine ⟨bᶜ, ?_, PaperLib.Orthoposet.compl_compl b⟩
    rw [← C.lowerPolar_intent, _root_.mem_lowerPolar_iff]
    intro y hy
    rw [PaperLib.Orthoposet.compl_le_iff_compl_le]
    exact hb ⟨y, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩ z ⟨y, hy, rfl⟩
    rw [PaperLib.Orthoposet.compl_le_compl_iff]
    exact Concept.rel_extent_intent hx hy

private lemma lowerBounds_image_compl_extent (C : DedekindCut P) :
    lowerBounds (Compl.compl '' C.extent) = Compl.compl '' C.intent := by
  ext a
  constructor
  · intro ha
    refine ⟨aᶜ, ?_, PaperLib.Orthoposet.compl_compl a⟩
    rw [← C.upperPolar_extent, _root_.mem_upperPolar_iff]
    intro x hx
    rw [PaperLib.Orthoposet.le_compl_iff_le_compl]
    exact ha ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩ z ⟨x, hx, rfl⟩
    rw [PaperLib.Orthoposet.compl_le_compl_iff]
    exact Concept.rel_extent_intent hx hy

/-- Orthocomplementation on the Dedekind–MacNeille completion `DedekindCut P` of an orthoposet `P`,
given by `(Cᶜ).left = Compl.compl '' C.right` and `(Cᶜ).right = Compl.compl '' C.left`. -/
instance instCompl : Compl (DedekindCut P) where
  compl C :=
    { extent := Compl.compl '' C.intent
      intent := Compl.compl '' C.extent
      upperPolar_extent := by
        simpa [_root_.upperPolar_le] using upperBounds_image_compl_intent C
      lowerPolar_intent := by
        simpa [_root_.lowerPolar_le] using lowerBounds_image_compl_extent C }

/-- Left set (extent) of the orthocomplement `Cᶜ` in `DedekindCut P`. -/
@[simp, grind =] theorem left_compl (C : DedekindCut P) :
    (Cᶜ).left = Compl.compl '' C.right := rfl

/-- Right set (intent) of the orthocomplement `Cᶜ` in `DedekindCut P`. -/
@[simp, grind =] theorem right_compl (C : DedekindCut P) :
    (Cᶜ).right = Compl.compl '' C.left := rfl

/-- MacLaren's theorem (complete ortholattice form): `DedekindCut P` is a `CompleteOrtholattice`
for every orthoposet `P`, sharing `CompleteLattice (DedekindCut P)` definitionally. -/
instance instCompleteOrtholattice : CompleteOrtholattice (DedekindCut P) :=
  { (inferInstance : CompleteLattice (DedekindCut P)), (instCompl (P := P)) with
    compl_compl C := by
      apply DedekindCut.ext
      change Compl.compl '' (Compl.compl '' C.extent) = C.extent
      rw [Set.image_image]
      simp
    compl_anti {C D} hCD := by
      rw [← left_subset_left_iff, left_compl, left_compl]
      exact Set.image_mono (right_subset_right_iff.mpr hCD)
    inf_compl_eq_bot C := by
      rw [eq_bot_iff, ← left_subset_left_iff]
      intro x hx
      have hx' : x ∈ C.left ∩ (Cᶜ).left := hx
      rcases hx' with ⟨hxC, y, hyC, hyx⟩
      have hxxc : x ≤ xᶜ := by
        have hxy : x ≤ y := Concept.rel_extent_intent hxC hyC
        have hxc : xᶜ = y := hyx ▸ PaperLib.Orthoposet.compl_compl y
        exact hxc ▸ hxy
      have hbot : x = ⊥ := PaperLib.Orthoposet.le_compl_self_iff.mp hxxc
      change x ∈ (⊥ : DedekindCut P).left
      rw [← principal_bot (P := P), left_principal, hbot]
      exact Set.mem_Iic.mpr le_rfl
    sup_compl_eq_top C := by
      rw [eq_top_iff, ← right_subset_right_iff]
      intro y hy
      have hy' : y ∈ C.right ∩ (Cᶜ).right := hy
      rcases hy' with ⟨hyC, x, hxC, hxy⟩
      have hycy : yᶜ ≤ y := by
        have hxy' : x ≤ y := Concept.rel_extent_intent hxC hyC
        have hyc : yᶜ = x := hxy ▸ PaperLib.Orthoposet.compl_compl x
        exact hyc ▸ hxy'
      have htop : y = ⊤ := PaperLib.Orthoposet.compl_le_self_iff.mp hycy
      change y ∈ (⊤ : DedekindCut P).right
      rw [← principal_top (P := P), right_principal, htop]
      exact Set.mem_Ici.mpr le_rfl }

/-- MacLaren's theorem: the Dedekind–MacNeille completion `DedekindCut P` of any orthoposet `P`
is an ortholattice. -/
instance instOrtholattice : Ortholattice (DedekindCut P) :=
  CompleteOrtholattice.toOrtholattice

/-- On an orthoposet `P`, `DedekindCut.principal` commutes with orthocomplementation `ᶜ`. -/
@[simp, grind =] theorem principal_compl (x : P) :
    DedekindCut.principal xᶜ = (DedekindCut.principal x)ᶜ := by
  apply DedekindCut.ext
  ext y
  rw [left_principal, left_compl, right_principal]
  simp only [Set.mem_Iic, Set.mem_image, Set.mem_Ici]
  exact ⟨fun hy ↦
      ⟨yᶜ, PaperLib.Orthoposet.le_compl_iff_le_compl.mp hy, PaperLib.Orthoposet.compl_compl y⟩,
    fun ⟨z, hxz, hzy⟩ ↦ hzy ▸ PaperLib.Orthoposet.compl_anti hxz⟩

end MacNeilleOrthoposet

section MacNeilleOrtholattice

variable {L : Type*} [Ortholattice L]

/-- The canonical MacNeille completion embedding `DedekindCut.principalOrtholatticeHom : L →ₒ
DedekindCut L` of an ortholattice `L` into its complete ortholattice of Dedekind cuts. -/
def principalOrtholatticeHom : L →ₒ DedekindCut L where
  toFun := DedekindCut.principal
  map_sup' := DedekindCut.principal_sup
  map_inf' := DedekindCut.principal_inf
  map_top' := DedekindCut.principal_top
  map_bot' := DedekindCut.principal_bot
  map_compl' x := DedekindCut.principal_compl x

/-- Pointwise evaluation of `DedekindCut.principalOrtholatticeHom`. -/
@[simp, grind =] theorem principalOrtholatticeHom_apply (x : L) :
    principalOrtholatticeHom x = DedekindCut.principal x := rfl

/-- `DedekindCut.principalOrtholatticeHom` is injective. -/
theorem principalOrtholatticeHom_injective :
    Function.Injective (principalOrtholatticeHom : L →ₒ DedekindCut L) :=
  DedekindCut.principalEmbedding.injective

/-- Day–MacLaren regular completion theorem: for any ortholattice `L`,
`DedekindCut.principalOrtholatticeHom : L →ₒ DedekindCut L` is an injective ortholattice
homomorphism into a complete ortholattice that is join-dense and meet-dense and preserves all
existing suprema and infima. -/
theorem isRegularCompletion_principal :
    Function.Injective (principalOrtholatticeHom : L →ₒ DedekindCut L) ∧
      (∀ C : DedekindCut L, (⨆ a ∈ C.left, principalOrtholatticeHom a) = C) ∧
      (∀ C : DedekindCut L, (⨅ b ∈ C.right, principalOrtholatticeHom b) = C) ∧
      (∀ {S : Set L} {x : L}, IsLUB S x →
        IsLUB (principalOrtholatticeHom '' S) (principalOrtholatticeHom x)) ∧
      (∀ {S : Set L} {x : L}, IsGLB S x →
        IsGLB (principalOrtholatticeHom '' S) (principalOrtholatticeHom x)) :=
  ⟨principalOrtholatticeHom_injective,
    fun C ↦ DedekindCut.biSup_left_principal C,
    fun C ↦ DedekindCut.biInf_right_principal C,
    fun h ↦ DedekindCut.isLUB_image_principal h,
    fun h ↦ DedekindCut.isGLB_image_principal h⟩

end MacNeilleOrtholattice

section OrthoposetEmbedding

variable {A P : Type*} [Ortholattice A] [PaperLib.Orthoposet P]

/-- Lift a map `f : A → P` from an ortholattice into an orthoposet preserving `⊤`, `⊥`, `ᶜ`, and
binary meets (`IsGLB {f a, f b} (f (a ⊓ b))`) to an ortholattice homomorphism
`A →ₒ DedekindCut P` via `DedekindCut.principal ∘ f`. Binary joins follow by De Morgan duality
and `DedekindCut.isLUB_image_principal`. -/
def homOfOrthoposetInf (f : A → P) (htop : f ⊤ = ⊤) (hbot : f ⊥ = ⊥)
    (hcompl : ∀ a : A, f aᶜ = (f a)ᶜ) (hinf : ∀ a b : A, IsGLB {f a, f b} (f (a ⊓ b))) :
    A →ₒ DedekindCut P where
  toFun a := DedekindCut.principal (f a)
  map_sup' a b := by
    have hinfc := hinf aᶜ bᶜ
    rw [← Ortholattice.compl_sup, hcompl (a ⊔ b), hcompl a, hcompl b] at hinfc
    have hlub : IsLUB {f a, f b} (f (a ⊔ b)) := by
      rw [← PaperLib.Orthoposet.compl_compl (f (a ⊔ b))]
      exact PaperLib.Orthoposet.isGLB_pair_compl_iff_isLUB.mp hinfc
    have hpc := DedekindCut.isLUB_image_principal hlub
    rw [Set.image_pair] at hpc
    exact hpc.unique isLUB_pair
  map_inf' a b := by
    have hpc := DedekindCut.isGLB_image_principal (hinf a b)
    rw [Set.image_pair] at hpc
    exact hpc.unique isGLB_pair
  map_top' := by rw [htop, DedekindCut.principal_top]
  map_bot' := by rw [hbot, DedekindCut.principal_bot]
  map_compl' a := by rw [hcompl, DedekindCut.principal_compl]

/-- Pointwise evaluation of `DedekindCut.homOfOrthoposetInf`. -/
@[simp, grind =] theorem homOfOrthoposetInf_apply (f : A → P) (htop : f ⊤ = ⊤) (hbot : f ⊥ = ⊥)
    (hcompl : ∀ a : A, f aᶜ = (f a)ᶜ) (hinf : ∀ a b : A, IsGLB {f a, f b} (f (a ⊓ b))) (a : A) :
    homOfOrthoposetInf f htop hbot hcompl hinf a = DedekindCut.principal (f a) := rfl

/-- `DedekindCut.homOfOrthoposetInf f` is injective whenever `f` is injective. -/
theorem homOfOrthoposetInf_injective {f : A → P} (htop : f ⊤ = ⊤) (hbot : f ⊥ = ⊥)
    (hcompl : ∀ a : A, f aᶜ = (f a)ᶜ) (hinf : ∀ a b : A, IsGLB {f a, f b} (f (a ⊓ b)))
    (hf : Function.Injective f) :
    Function.Injective (homOfOrthoposetInf f htop hbot hcompl hinf) :=
  DedekindCut.principalEmbedding.injective.comp hf

end OrthoposetEmbedding

end DedekindCut

namespace Ortholattice

section OrtholatticeBasicWitnesses

/-- Positive non-distributive `CompleteOrtholattice` witness on the Hilbert closed subspaces
`ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`. -/
theorem exists_nontrivial_nonDistrib_completeOrtholattice :
    ∃ (L : Type) (_ : CompleteOrtholattice L),
      Nontrivial L ∧ ∃ x y z : L, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) := by
  obtain ⟨X, Y, Z, hne⟩ := ClosedSubmodule.not_distrib_closedSubmodule_euclideanFin2
  have hnt : Nontrivial (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ⟨⟨X ⊓ (Y ⊔ Z), (X ⊓ Y) ⊔ (X ⊓ Z), hne⟩⟩
  exact ⟨ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)), inferInstance, hnt, X, Y, Z, hne⟩

/-- Sharpness witness: on `BenzeneO6`, `DedekindCut.principalOrtholatticeHom` embeds `BenzeneO6`
into the complete ortholattice `DedekindCut BenzeneO6` while preserving non-distributivity. -/
theorem not_distrib_dedekindCut_benzeneO6 :
    ∃ x y z : DedekindCut BenzeneO6, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) := by
  let f := (DedekindCut.principalOrtholatticeHom : BenzeneO6 →ₒ DedekindCut BenzeneO6)
  refine ⟨f .bCompl, f .b, f .a, ?_⟩
  intro h
  have h1 : f (.bCompl ⊓ (.b ⊔ .a)) = f ((.bCompl ⊓ .b) ⊔ (.bCompl ⊓ .a)) := by
    rw [map_inf, map_sup, map_sup, map_inf, map_inf]
    exact h
  have h2 := DedekindCut.principalOrtholatticeHom_injective (L := BenzeneO6) h1
  have hL : BenzeneO6.bCompl ⊓ (BenzeneO6.b ⊔ BenzeneO6.a) = BenzeneO6.bCompl := by decide
  have hR : (BenzeneO6.bCompl ⊓ BenzeneO6.b) ⊔ (BenzeneO6.bCompl ⊓ BenzeneO6.a) = BenzeneO6.a := by
    decide
  rw [hL, hR] at h2
  exact (by decide : BenzeneO6.bCompl ≠ BenzeneO6.a) h2

end OrtholatticeBasicWitnesses

end Ortholattice
