/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.BooleanAlgebra.Quotient
public import PaperLib.Order.Lattice.FilterIdeal

/-!
# Generalized Boolean Algebras: Relative Complements, Proper Homomorphisms, and Ultrafilters

This module develops the order-algebraic foundations of generalized Boolean algebras (relatively
complemented distributive lattices with bottom element, not necessarily possessing a top element):

1. **Relative complement identities**: Identifies `e \ f` with the complement of `e ⊓ f` inside
   the unital principal-interval Boolean algebra `Set.Iic e` (`Set.Iic.instBooleanAlgebra`),
   characterizes `e \ f` as the greatest element below `e` disjoint from `f`, and establishes the
   relative complement calculus (`(e \ f) \ g = e \ (f ⊔ g) = (e \ f) ⊓ (e \ g)`,
   `(e ⊔ f) \ i = (e \ i) ⊔ (f \ i)`, `e \ (i ⊔ (j \ i)) = (e \ i) ⊓ (e \ j)`,
   `e = (e ⊓ f) ⊔ (e \ f)`, `e ⊔ (f \ e) = e ⊔ f`).
2. **Homomorphisms, proper homomorphisms, and isomorphisms**: Defines
   `PaperLib.GeneralizedBooleanAlgHom` (extending `LatticeHom` and `BotHom`, automatically
   preserving `\` via `PaperLib.GeneralizedBooleanAlgHom.map_sdiff`), the properness predicate
   `PaperLib.GeneralizedBooleanAlgHom.IsProper` (equivalently `rangeIdeal f = Set.univ`), bundled
   `PaperLib.ProperGeneralizedBooleanAlgHom`, and bundled isomorphisms
   `PaperLib.GeneralizedBooleanAlgEquiv` extending `OrderIso`, together with positive and negative
   witnesses on `Bool`.
3. **Maximal proper filters, prime filters/ideals, and ultrafilter separation**: Defines
   `PaperLib.Order.PFilter.IsMaximalProper` on general preorders via
   `Maximal _root_.Order.PFilter.IsProper`, bridges Mathlib's `Order.IsPFilter` and
   `Order.PFilter.IsPrime` to down-directed upper sets and disjunctive proper filters, proves the
   distributive-lattice Prime Ideal Separation Theorem via Zorn's lemma, and establishes all six
   parts of the generalized Boolean algebra ultrafilter and prime-ideal theory together with the
   bundled ultrafilter type `PaperLib.GenBoolUltrafilter` and its contravariant pullback
   `PaperLib.GenBoolUltrafilter.comap` along proper homomorphisms.

## Main definitions

- `PaperLib.GeneralizedBooleanAlgHom`, `PaperLib.GeneralizedBooleanAlgHom.IsProper`,
  `PaperLib.GeneralizedBooleanAlgHom.rangeIdeal`, `PaperLib.ProperGeneralizedBooleanAlgHom`,
  `PaperLib.GeneralizedBooleanAlgEquiv`: homomorphisms, proper homomorphisms, and isomorphisms of
  generalized Boolean algebras.
- `PaperLib.Order.PFilter.IsMaximalProper`, `PaperLib.GenBoolUltrafilter`,
  `PaperLib.GenBoolUltrafilter.comap`: maximal proper filters, bundled ultrafilters on generalized
  Boolean algebras, and pullback along proper homomorphisms.

## Main results

- `PaperLib.GeneralizedBooleanAlgebra.sdiff_eq_Iic_compl_inf`,
  `PaperLib.GeneralizedBooleanAlgebra.le_sdiff_iff_le_and_inf_eq_bot`,
  `PaperLib.GeneralizedBooleanAlgebra.isGreatest_sdiff`,
  `PaperLib.GeneralizedBooleanAlgebra.sdiff_sdiff_eq_sdiff_sup`,
  `PaperLib.GeneralizedBooleanAlgebra.sdiff_sup_eq_sdiff_inf_sdiff`,
  `PaperLib.GeneralizedBooleanAlgebra.sdiff_sdiff_eq_sdiff_inf_sdiff`,
  `PaperLib.GeneralizedBooleanAlgebra.sup_sdiff_distrib_right`,
  `PaperLib.GeneralizedBooleanAlgebra.sdiff_sup_sdiff_cancel_right`,
  `PaperLib.GeneralizedBooleanAlgebra.eq_inf_sup_sdiff`,
  `PaperLib.GeneralizedBooleanAlgebra.sup_sdiff_eq_sup`: relative complement identities.
- `PaperLib.GeneralizedBooleanAlgHom.map_sdiff`,
  `PaperLib.GeneralizedBooleanAlgHom.isProper_iff_rangeIdeal_eq_univ`: automatic relative
  complement preservation and image-ideal characterization of properness.
- `PaperLib.Order.isPFilter_iff_nonempty_directedOn_isUpperSet`,
  `PaperLib.Order.PFilter.isPrime_iff_isProper_and_sup`,
  `PaperLib.Order.Ideal.exists_maximal_disjoint_filter`,
  `PaperLib.Order.Ideal.isPrime_of_maximal_disjoint_filter`,
  `PaperLib.Order.PFilter.exists_isMaximalProper_le_and_disjoint_ideal`,
  `PaperLib.Order.PFilter.exists_isMaximalProper_mem_of_ne_bot`,
  `PaperLib.Order.PFilter.isMaximalProper_iff_isPrime`,
  `PaperLib.Order.PFilter.isMaximalProper_iff_inf_mem_or_sdiff_mem`,
  `PaperLib.Order.PFilter.tfae_isMaximalProper`,
  `PaperLib.Order.Ideal.isMaximal_iff_isPrime_of_generalizedBooleanAlgebra`,
  `PaperLib.Order.PFilter.exists_isPrime_coe_eq_iff_exists_isPrime_ideal_coe_eq_compl`: maximal
  proper filters, prime ideals, and separation theorems.
- `PaperLib.GenBoolUltrafilter.exists_mem_of_ne_bot`,
  `PaperLib.GenBoolUltrafilter.exists_le_and_disjoint_ideal`,
  `PaperLib.GenBoolUltrafilter.exists_mem_and_notMem_of_not_le`,
  `PaperLib.GenBoolUltrafilter.exists_mem_and_notMem_of_ne`: ultrafilter existence and separation.

## References

- M. H. Stone, *Postulates for Boolean Algebras and Generalized Boolean Algebras*, Amer. J. Math.
  **57** (1935), 703–732, `doi:10.2307/2371008`.
- M. H. Stone, *The theory of representations for Boolean algebras*, Trans. Amer. Math. Soc.
  **40** (1936), 37–111, `doi:10.1090/s0002-9947-1936-1501865-8`.
- N. H. McCoy and D. Montgomery, *A representation of generalized Boolean rings*, Duke Math. J.
  **3** (1937), 455–459, `doi:10.1215/s0012-7094-37-00335-1`.
- G. Grätzer, *Lattice Theory: Foundation*, Birkhäuser/Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN 978-3-0348-0018-1.
-/

public section

namespace PaperLib


/-! ### Relative complement identities in generalized Boolean algebras -/

namespace GeneralizedBooleanAlgebra

section RelativeComplement

variable {B : Type*} [GeneralizedBooleanAlgebra B]

/-- In a generalized Boolean algebra, `e \ f` equals the complement of `e ⊓ f` taken inside the
principal lower-interval Boolean algebra `Set.Iic e`. -/
theorem sdiff_eq_Iic_compl_inf (e f : B) :
    ((⟨e ⊓ f, inf_le_left⟩ᶜ : Set.Iic e) : B) = e \ f := by
  rw [Set.Iic.coe_compl]; exact sdiff_inf_self_left e f

/-- An element `z` lies below `e \ f` if and only if `z ≤ e` and `z ⊓ f = ⊥`. -/
theorem le_sdiff_iff_le_and_inf_eq_bot {e f z : B} :
    z ≤ e \ f ↔ z ≤ e ∧ z ⊓ f = ⊥ := by rw [le_sdiff, disjoint_iff]

/-- The relative difference `e \ f` is the greatest element `z` satisfying `z ≤ e` and
`z ⊓ f = ⊥`. -/
theorem isGreatest_sdiff (e f : B) :
    IsGreatest {z : B | z ≤ e ∧ z ⊓ f = ⊥} (e \ f) :=
  ⟨⟨sdiff_le, inf_sdiff_self_left⟩, fun _ hz ↦ le_sdiff_iff_le_and_inf_eq_bot.mpr hz⟩

/-- Iterated relative complement combines denominators via join: `(e \ f) \ g = e \ (f ⊔ g)`. -/
theorem sdiff_sdiff_eq_sdiff_sup (e f g : B) : (e \ f) \ g = e \ (f ⊔ g) := sdiff_sdiff e f g

/-- Relative complement turns a join in the second argument into a meet:
`e \ (f ⊔ g) = (e \ f) ⊓ (e \ g)`. -/
theorem sdiff_sup_eq_sdiff_inf_sdiff (e f g : B) : e \ (f ⊔ g) = (e \ f) ⊓ (e \ g) := sdiff_sup

/-- Iterated relative complement distributes as a meet: `(e \ f) \ g = (e \ f) ⊓ (e \ g)`. -/
theorem sdiff_sdiff_eq_sdiff_inf_sdiff (e f g : B) : (e \ f) \ g = (e \ f) ⊓ (e \ g) :=
  sdiff_sdiff_left'

/-- Relative complement distributes from the right over joins:
`(e ⊔ f) \ i = (e \ i) ⊔ (f \ i)`. -/
theorem sup_sdiff_distrib_right (e f i : B) : (e ⊔ f) \ i = (e \ i) ⊔ (f \ i) := sup_sdiff

/-- Absorption of a relative complement inside a subtracted join:
`e \ (i ⊔ (j \ i)) = (e \ i) ⊓ (e \ j)`. -/
theorem sdiff_sup_sdiff_cancel_right (e i j : B) : e \ (i ⊔ (j \ i)) = (e \ i) ⊓ (e \ j) := by
  rw [sup_sdiff_self_right, sdiff_sup]

/-- Every element `e` splits as the disjoint join of `e ⊓ f` and `e \ f`. -/
theorem eq_inf_sup_sdiff (e f : B) : e = (e ⊓ f) ⊔ (e \ f) := (sup_inf_sdiff e f).symm

/-- Adjoining the relative complement `f \ e` to `e` recovers `e ⊔ f`. -/
theorem sup_sdiff_eq_sup (e f : B) : e ⊔ (f \ e) = e ⊔ f := sup_sdiff_self_right e f

end RelativeComplement

end GeneralizedBooleanAlgebra

/-! ### Homomorphisms, proper homomorphisms, and isomorphisms -/

section Homomorphisms

/-- A homomorphism of generalized Boolean algebras: a lattice homomorphism preserving `⊥`.
Preservation of relative complements `\` follows automatically
(`GeneralizedBooleanAlgHom.map_sdiff`). -/
@[ext]
structure GeneralizedBooleanAlgHom (A B : Type*)
    [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B]
    extends LatticeHom A B, BotHom A B

/-- Forget the lattice structure of a generalized Boolean algebra homomorphism, retaining the
underlying `BotHom`. -/
add_decl_doc GeneralizedBooleanAlgHom.toBotHom

namespace GeneralizedBooleanAlgHom

section Basic

variable {A B C D : Type*}
  [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B]
  [GeneralizedBooleanAlgebra C] [GeneralizedBooleanAlgebra D]

/-- Coercion of `GeneralizedBooleanAlgHom` to an underlying function. -/
instance instFunLike : FunLike (GeneralizedBooleanAlgHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk fl fb =>
    cases g with | mk gl gb =>
    have hfl : fl = gl := DFunLike.coe_injective h
    subst hfl
    rfl

/-- Every `GeneralizedBooleanAlgHom` is a lattice homomorphism. -/
@[expose] instance instLatticeHomClass : LatticeHomClass (GeneralizedBooleanAlgHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'

/-- Every `GeneralizedBooleanAlgHom` preserves `⊥`. -/
@[expose] instance instBotHomClass : BotHomClass (GeneralizedBooleanAlgHom A B) A B where
  map_bot f := f.map_bot'

@[simp, grind =] lemma toFun_eq_coe (f : GeneralizedBooleanAlgHom A B) : f.toFun = f := rfl

@[simp, grind =]
lemma coe_toLatticeHom (f : GeneralizedBooleanAlgHom A B) : ⇑f.toLatticeHom = f := rfl

@[simp, grind =] lemma coe_toBotHom (f : GeneralizedBooleanAlgHom A B) : ⇑f.toBotHom = f := rfl

/-- Function-extensionality principle for `GeneralizedBooleanAlgHom`. -/
theorem fun_ext_iff {f g : GeneralizedBooleanAlgHom A B} : f = g ↔ ∀ a, f a = g a :=
  DFunLike.ext_iff

/-- Every homomorphism of generalized Boolean algebras automatically preserves relative
complements `\`. -/
@[simp, grind =]
theorem map_sdiff (f : GeneralizedBooleanAlgHom A B) (a b : A) : f (a \ b) = f a \ f b :=
  (sdiff_unique
    (by rw [← map_inf, ← map_sup, sup_inf_sdiff])
    (by rw [← map_inf, ← map_inf, inf_inf_sdiff, map_bot])).symm

variable (A) in
/-- The identity homomorphism of a generalized Boolean algebra `A`. -/
@[expose] protected def id : GeneralizedBooleanAlgHom A A where
  toFun := id
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl

@[simp, grind =] lemma id_apply (a : A) : GeneralizedBooleanAlgHom.id A a = a := rfl

@[simp] lemma coe_id : ⇑(GeneralizedBooleanAlgHom.id A) = id := rfl

/-- Composition of generalized Boolean algebra homomorphisms. -/
@[expose] def comp (g : GeneralizedBooleanAlgHom B C) (f : GeneralizedBooleanAlgHom A B) :
    GeneralizedBooleanAlgHom A C where
  toFun := g ∘ f
  map_sup' _ _ := by simp
  map_inf' _ _ := by simp
  map_bot' := by simp

@[simp, grind =]
lemma comp_apply (g : GeneralizedBooleanAlgHom B C) (f : GeneralizedBooleanAlgHom A B) (a : A) :
    g.comp f a = g (f a) := rfl

@[simp]
lemma coe_comp (g : GeneralizedBooleanAlgHom B C) (f : GeneralizedBooleanAlgHom A B) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp]
lemma comp_id (f : GeneralizedBooleanAlgHom A B) :
    f.comp (GeneralizedBooleanAlgHom.id A) = f := by ext; rfl

@[simp]
lemma id_comp (f : GeneralizedBooleanAlgHom A B) :
    (GeneralizedBooleanAlgHom.id B).comp f = f := by ext; rfl

@[simp]
lemma comp_assoc (h : GeneralizedBooleanAlgHom C D) (g : GeneralizedBooleanAlgHom B C)
    (f : GeneralizedBooleanAlgHom A B) : (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

variable (A B) in
/-- The constant-`⊥` homomorphism between generalized Boolean algebras. -/
@[expose] def bot : GeneralizedBooleanAlgHom A B where
  toFun _ := ⊥
  map_sup' _ _ := (sup_idem ⊥).symm
  map_inf' _ _ := (inf_idem ⊥).symm
  map_bot' := rfl

@[simp, grind =] lemma bot_apply (a : A) : bot A B a = ⊥ := rfl

/-- `GeneralizedBooleanAlgHom A B` is inhabited by the constant-`⊥` homomorphism. -/
instance instInhabited : Inhabited (GeneralizedBooleanAlgHom A B) := ⟨bot A B⟩

end Basic

section Properness

variable {A B C : Type*}
  [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B] [GeneralizedBooleanAlgebra C]

/-- A homomorphism `f : GeneralizedBooleanAlgHom A B` is proper if every element of `B` is bounded
above by an element in the image of `f` (equivalently, the order ideal generated by the image of
`f` is all of `B`). -/
@[expose] def IsProper (f : GeneralizedBooleanAlgHom A B) : Prop := ∀ b : B, ∃ a : A, b ≤ f a

/-- Definitional characterization of `GeneralizedBooleanAlgHom.IsProper`. -/
@[grind =]
lemma isProper_iff (f : GeneralizedBooleanAlgHom A B) :
    f.IsProper ↔ ∀ b : B, ∃ a : A, b ≤ f a := Iff.rfl

/-- The order ideal of `B` generated by the image of `f : GeneralizedBooleanAlgHom A B`. -/
@[expose] def rangeIdeal (f : GeneralizedBooleanAlgHom A B) : _root_.Order.Ideal B where
  carrier := {b : B | ∃ a : A, b ≤ f a}
  lower' := fun {_ _} hxy ⟨a, ha⟩ ↦ ⟨a, hxy.trans ha⟩
  nonempty' := ⟨⊥, ⊥, bot_le⟩
  directed' := fun _ ⟨a₁, ha₁⟩ _ ⟨a₂, ha₂⟩ ↦
    ⟨f a₁ ⊔ f a₂, ⟨a₁ ⊔ a₂, by rw [map_sup]⟩, ha₁.trans le_sup_left, ha₂.trans le_sup_right⟩

theorem rangeIdeal_def (f : GeneralizedBooleanAlgHom A B) :
    (f.rangeIdeal : Set B) = {b : B | ∃ a : A, b ≤ f a} := rfl

@[simp, grind =]
lemma mem_rangeIdeal {f : GeneralizedBooleanAlgHom A B} {b : B} :
    b ∈ f.rangeIdeal ↔ ∃ a : A, b ≤ f a := Iff.rfl

/-- A homomorphism of generalized Boolean algebras is proper if and only if the order ideal
generated by its image is all of `B`. -/
theorem isProper_iff_rangeIdeal_eq_univ (f : GeneralizedBooleanAlgHom A B) :
    f.IsProper ↔ (f.rangeIdeal : Set B) = Set.univ := by
  rw [isProper_iff, Set.eq_univ_iff_forall]; rfl

/-- Every surjective homomorphism of generalized Boolean algebras is proper. -/
theorem IsProper.of_surjective {f : GeneralizedBooleanAlgHom A B} (hf : Function.Surjective f) :
    f.IsProper := fun b ↦ let ⟨a, ha⟩ := hf b; ⟨a, ha.ge⟩

variable (A) in
/-- The identity homomorphism is proper. -/
theorem IsProper.id : (GeneralizedBooleanAlgHom.id A).IsProper := fun a ↦ ⟨a, le_rfl⟩

/-- Proper homomorphisms are closed under composition. -/
theorem IsProper.comp {g : GeneralizedBooleanAlgHom B C} {f : GeneralizedBooleanAlgHom A B}
    (hg : g.IsProper) (hf : f.IsProper) : (g.comp f).IsProper := fun c ↦ by
  obtain ⟨b, hbc⟩ := hg c; obtain ⟨a, hab⟩ := hf b; exact ⟨a, hbc.trans (OrderHomClass.mono g hab)⟩

/-- Non-vacuity witness: there exists a proper homomorphism on `Bool`. -/
theorem exists_isProper : ∃ f : GeneralizedBooleanAlgHom Bool Bool, f.IsProper :=
  ⟨GeneralizedBooleanAlgHom.id Bool, IsProper.id Bool⟩

/-- Non-tautology witness: the constant-`⊥` homomorphism on `Bool` is not proper. -/
theorem exists_not_isProper : ∃ f : GeneralizedBooleanAlgHom Bool Bool, ¬ f.IsProper := by
  refine ⟨bot Bool Bool, fun h ↦ ?_⟩
  obtain ⟨a, ha⟩ := h true
  rw [bot_apply] at ha; exact absurd ha (by decide)

end Properness

end GeneralizedBooleanAlgHom

/-- A bundled proper homomorphism of generalized Boolean algebras. -/
@[ext]
structure ProperGeneralizedBooleanAlgHom (A B : Type*)
    [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B]
    extends GeneralizedBooleanAlgHom A B where
  /-- Proof that the underlying homomorphism is proper. -/
  isProper' : toGeneralizedBooleanAlgHom.IsProper

namespace ProperGeneralizedBooleanAlgHom

variable {A B C D : Type*}
  [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B]
  [GeneralizedBooleanAlgebra C] [GeneralizedBooleanAlgebra D]

/-- Coercion of `ProperGeneralizedBooleanAlgHom` to an underlying function. -/
instance instFunLike : FunLike (ProperGeneralizedBooleanAlgHom A B) A B where
  coe f := f.toGeneralizedBooleanAlgHom
  coe_injective f g h := by
    cases f with | mk hf hp =>
    cases g with | mk hg hq =>
    have hfg : hf = hg := DFunLike.coe_injective h
    subst hfg
    rfl

/-- Every `ProperGeneralizedBooleanAlgHom` is a lattice homomorphism. -/
@[expose]
instance instLatticeHomClass : LatticeHomClass (ProperGeneralizedBooleanAlgHom A B) A B where
  map_sup f := f.toGeneralizedBooleanAlgHom.map_sup'
  map_inf f := f.toGeneralizedBooleanAlgHom.map_inf'

/-- Every `ProperGeneralizedBooleanAlgHom` preserves `⊥`. -/
@[expose] instance instBotHomClass : BotHomClass (ProperGeneralizedBooleanAlgHom A B) A B where
  map_bot f := f.toGeneralizedBooleanAlgHom.map_bot'

@[simp, grind =]
lemma coe_toGeneralizedBooleanAlgHom (f : ProperGeneralizedBooleanAlgHom A B) :
    ⇑f.toGeneralizedBooleanAlgHom = f := rfl

/-- The underlying homomorphism of a `ProperGeneralizedBooleanAlgHom` is proper. -/
theorem isProper (f : ProperGeneralizedBooleanAlgHom A B) :
    f.toGeneralizedBooleanAlgHom.IsProper := f.isProper'

/-- Every proper homomorphism preserves relative complements `\`. -/
@[simp, grind =]
theorem map_sdiff (f : ProperGeneralizedBooleanAlgHom A B) (a b : A) : f (a \ b) = f a \ f b :=
  f.toGeneralizedBooleanAlgHom.map_sdiff a b

variable (A) in
/-- The identity proper homomorphism on `A`. -/
@[expose] protected def id : ProperGeneralizedBooleanAlgHom A A where
  toGeneralizedBooleanAlgHom := GeneralizedBooleanAlgHom.id A
  isProper' := GeneralizedBooleanAlgHom.IsProper.id A

@[simp, grind =] lemma id_apply (a : A) : ProperGeneralizedBooleanAlgHom.id A a = a := rfl

@[simp] lemma coe_id : ⇑(ProperGeneralizedBooleanAlgHom.id A) = id := rfl

/-- Composition of proper homomorphisms of generalized Boolean algebras. -/
@[expose]
def comp (g : ProperGeneralizedBooleanAlgHom B C) (f : ProperGeneralizedBooleanAlgHom A B) :
    ProperGeneralizedBooleanAlgHom A C where
  toGeneralizedBooleanAlgHom := g.toGeneralizedBooleanAlgHom.comp f.toGeneralizedBooleanAlgHom
  isProper' := g.isProper'.comp f.isProper'

@[simp, grind =]
lemma comp_apply (g : ProperGeneralizedBooleanAlgHom B C)
    (f : ProperGeneralizedBooleanAlgHom A B) (a : A) : g.comp f a = g (f a) := rfl

@[simp]
lemma coe_comp (g : ProperGeneralizedBooleanAlgHom B C)
    (f : ProperGeneralizedBooleanAlgHom A B) : ⇑(g.comp f) = g ∘ f := rfl

@[simp]
lemma comp_id (f : ProperGeneralizedBooleanAlgHom A B) :
    f.comp (ProperGeneralizedBooleanAlgHom.id A) = f := by ext; rfl

@[simp]
lemma id_comp (f : ProperGeneralizedBooleanAlgHom A B) :
    (ProperGeneralizedBooleanAlgHom.id B).comp f = f := by ext; rfl

@[simp]
lemma comp_assoc (h : ProperGeneralizedBooleanAlgHom C D)
    (g : ProperGeneralizedBooleanAlgHom B C) (f : ProperGeneralizedBooleanAlgHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

end ProperGeneralizedBooleanAlgHom

/-- An isomorphism of generalized Boolean algebras, bundled as an order isomorphism. -/
@[ext]
structure GeneralizedBooleanAlgEquiv (A B : Type*)
    [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B]
    extends A ≃o B

namespace GeneralizedBooleanAlgEquiv

variable {A B C : Type*}
  [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B] [GeneralizedBooleanAlgebra C]

/-- `EquivLike` instance for `GeneralizedBooleanAlgEquiv`. -/
instance instEquivLike : EquivLike (GeneralizedBooleanAlgEquiv A B) A B where
  coe e := e.toRelIso
  inv e := e.toRelIso.symm
  left_inv e := e.toRelIso.left_inv
  right_inv e := e.toRelIso.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk o₁ =>
    cases e₂ with | mk o₂ =>
    exact congrArg mk (DFunLike.coe_injective h₁)

/-- `OrderIsoClass` instance for `GeneralizedBooleanAlgEquiv`. -/
@[expose] instance instOrderIsoClass : OrderIsoClass (GeneralizedBooleanAlgEquiv A B) A B where
  map_le_map_iff e := e.toRelIso.map_rel_iff

@[simp, grind =] lemma coe_toOrderIso (e : GeneralizedBooleanAlgEquiv A B) : ⇑e.toRelIso = e := rfl

/-- Underlying homomorphism of a `GeneralizedBooleanAlgEquiv`. -/
@[expose] def toHom (e : GeneralizedBooleanAlgEquiv A B) : GeneralizedBooleanAlgHom A B where
  toFun := e
  map_sup' a b := map_sup e a b
  map_inf' a b := map_inf e a b
  map_bot' := map_bot e

@[simp, grind =]
lemma toHom_apply (e : GeneralizedBooleanAlgEquiv A B) (a : A) : e.toHom a = e a := rfl

/-- Every isomorphism of generalized Boolean algebras is a proper homomorphism. -/
@[expose] def toProperHom (e : GeneralizedBooleanAlgEquiv A B) :
    ProperGeneralizedBooleanAlgHom A B where
  toGeneralizedBooleanAlgHom := e.toHom
  isProper' := GeneralizedBooleanAlgHom.IsProper.of_surjective (EquivLike.surjective e)

@[simp, grind =]
lemma toProperHom_apply (e : GeneralizedBooleanAlgEquiv A B) (a : A) : e.toProperHom a = e a := rfl

/-- Construct a `GeneralizedBooleanAlgEquiv` from an equivalence preserving `⊔`. -/
@[expose] def ofSupInfEquiv (e : A ≃ B) (hsup : ∀ a b : A, e (a ⊔ b) = e a ⊔ e b) :
    GeneralizedBooleanAlgEquiv A B where
  toEquiv := e
  map_rel_iff' := fun {a b} ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have heq : e (a ⊔ b) = e b := by rw [hsup, sup_eq_right.mpr h]
      exact sup_eq_right.mp (e.injective heq)
    · rw [← sup_eq_right, ← hsup, sup_eq_right.mpr h]

@[simp, grind =]
lemma ofSupInfEquiv_apply (e : A ≃ B) (hsup : ∀ a b : A, e (a ⊔ b) = e a ⊔ e b) (a : A) :
    ofSupInfEquiv e hsup a = e a := rfl

variable (A) in
/-- Reflexivity of `GeneralizedBooleanAlgEquiv`. -/
@[expose] def refl : GeneralizedBooleanAlgEquiv A A where
  toEquiv := Equiv.refl A
  map_rel_iff' := Iff.rfl

@[simp, grind =] lemma refl_apply (a : A) : refl A a = a := rfl

/-- Symmetry of `GeneralizedBooleanAlgEquiv`. -/
@[expose] def symm (e : GeneralizedBooleanAlgEquiv A B) : GeneralizedBooleanAlgEquiv B A where
  toEquiv := e.toRelIso.symm.toEquiv
  map_rel_iff' := e.toRelIso.symm.map_rel_iff'

@[simp, grind =]
lemma symm_apply_apply (e : GeneralizedBooleanAlgEquiv A B) (a : A) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a

@[simp, grind =]
lemma apply_symm_apply (e : GeneralizedBooleanAlgEquiv A B) (b : B) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b

@[simp] lemma symm_symm (e : GeneralizedBooleanAlgEquiv A B) : e.symm.symm = e := rfl

/-- Transitivity of `GeneralizedBooleanAlgEquiv`. -/
@[expose] def trans (e₁ : GeneralizedBooleanAlgEquiv A B) (e₂ : GeneralizedBooleanAlgEquiv B C) :
    GeneralizedBooleanAlgEquiv A C where
  toEquiv := e₁.toRelIso.toEquiv.trans e₂.toRelIso.toEquiv
  map_rel_iff' := (e₁.toRelIso.trans e₂.toRelIso).map_rel_iff'

@[simp, grind =]
lemma trans_apply (e₁ : GeneralizedBooleanAlgEquiv A B) (e₂ : GeneralizedBooleanAlgEquiv B C)
    (a : A) : (e₁.trans e₂) a = e₂ (e₁ a) := rfl

/-- Every generalized Boolean algebra isomorphism preserves `⊥`. -/
@[grind =]
theorem map_bot (e : GeneralizedBooleanAlgEquiv A B) : e ⊥ = ⊥ := BotHomClass.map_bot e

/-- Every generalized Boolean algebra isomorphism preserves `⊔`. -/
@[grind =]
theorem map_sup (e : GeneralizedBooleanAlgEquiv A B) (a b : A) : e (a ⊔ b) = e a ⊔ e b :=
  SupHomClass.map_sup e a b

/-- Every generalized Boolean algebra isomorphism preserves `⊓`. -/
@[grind =]
theorem map_inf (e : GeneralizedBooleanAlgEquiv A B) (a b : A) : e (a ⊓ b) = e a ⊓ e b :=
  InfHomClass.map_inf e a b

/-- Every generalized Boolean algebra isomorphism preserves relative complements `\`. -/
@[simp, grind =]
theorem map_sdiff (e : GeneralizedBooleanAlgEquiv A B) (a b : A) : e (a \ b) = e a \ e b :=
  e.toHom.map_sdiff a b

end GeneralizedBooleanAlgEquiv

end Homomorphisms

/-! ### Maximal proper filters, prime filters/ideals, and Ultrafilter Separation -/

section FiltersIdealsSeparation

namespace Order

/-- Mathlib's `Order.IsPFilter F` coincides with the standard definition of an order filter: a
nonempty, downward-directed, upward-closed subset of a preorder `P`. -/
theorem isPFilter_iff_nonempty_directedOn_isUpperSet {P : Type*} [Preorder P] {F : Set P} :
    _root_.Order.IsPFilter F ↔ F.Nonempty ∧ DirectedOn (· ≥ ·) F ∧ IsUpperSet F :=
  ⟨fun h ↦ ⟨h.Nonempty, h.Directed, fun _ _ hab hx ↦ h.IsLowerSet hab hx⟩,
    fun ⟨hne, hdir, hup⟩ ↦ _root_.Order.IsPFilter.of_def hne hdir fun hxy hx ↦ hup hxy hx⟩

namespace PFilter

section PreorderMaximalProper

variable {P : Type*} [Preorder P]

/-- A filter `F : Order.PFilter P` is maximal proper (an ultrafilter in the general poset sense)
if it is maximal among proper filters under subset inclusion. -/
@[expose] def IsMaximalProper (F : _root_.Order.PFilter P) : Prop :=
  Maximal _root_.Order.PFilter.IsProper F

/-- Definitional characterization of `Order.PFilter.IsMaximalProper`. -/
@[grind =]
lemma isMaximalProper_iff {F : _root_.Order.PFilter P} :
    IsMaximalProper F ↔
      F.IsProper ∧ ∀ G : _root_.Order.PFilter P, G.IsProper → F ≤ G → G ≤ F := Iff.rfl

/-- Every maximal proper filter is proper. -/
theorem IsMaximalProper.isProper {F : _root_.Order.PFilter P} (hF : IsMaximalProper F) :
    F.IsProper :=
  hF.prop

/-- Any proper filter containing a maximal proper filter equals it. -/
theorem IsMaximalProper.eq_of_le {F G : _root_.Order.PFilter P} (hF : IsMaximalProper F)
    (hG : G.IsProper) (hle : F ≤ G) : F = G := le_antisymm hle (hF.le_of_ge hG hle)

/-- A filter `F : Order.PFilter P` is maximal proper if and only if its dual ideal `F.dual` on
`Pᵒᵈ` is a maximal ideal (`Order.Ideal.IsMaximal`). -/
theorem isMaximalProper_iff_dual_isMaximal {F : _root_.Order.PFilter P} :
    IsMaximalProper F ↔ F.dual.IsMaximal := by
  rw [isMaximalProper_iff, _root_.Order.Ideal.isMaximal_iff]
  refine ⟨fun ⟨hF, hmax⟩ ↦ ⟨_root_.Order.PFilter.isProper_dual_iff.mpr hF, fun J hFJ ↦ ?_⟩,
    fun ⟨hF, hmax⟩ ↦ ⟨_root_.Order.PFilter.isProper_dual_iff.mp hF, fun G hG hFG ↦ ?_⟩⟩
  · by_contra hne
    have hGprop : (⟨J⟩ : _root_.Order.PFilter P).IsProper :=
      _root_.Order.PFilter.isProper_dual_iff.mp ⟨hne⟩
    exact hFJ.not_ge (hmax ⟨J⟩ hGprop hFJ.le)
  · by_contra hnot; exact hG (hmax (lt_of_le_not_ge hFG hnot))

/-- On a preorder with bottom element, `⊥` does not belong to any maximal proper filter. -/
theorem IsMaximalProper.bot_notMem {L : Type*} [Preorder L] [OrderBot L]
    {F : _root_.Order.PFilter L}
    (hF : IsMaximalProper F) : (⊥ : L) ∉ F :=
  _root_.Order.PFilter.isProper_iff_bot_notMem.mp hF.isProper

/-- Non-vacuity witness: on `Bool`, `Order.PFilter.principal true` is maximal proper. -/
theorem exists_nontrivial_isMaximalProper :
    ∃ (L : Type) (_ : GeneralizedBooleanAlgebra L) (_ : Nontrivial L) (F : _root_.Order.PFilter L),
      IsMaximalProper F := by
  refine ⟨Bool, inferInstance, inferInstance, _root_.Order.PFilter.principal true, ?_⟩
  rw [isMaximalProper_iff]
  refine ⟨_root_.Order.PFilter.isProper_of_notMem (x := false) (by simp), fun G hG _ x hx ↦ ?_⟩
  cases x with
  | false => exact (_root_.Order.PFilter.isProper_iff_bot_notMem.mp hG hx).elim
  | true => exact _root_.Order.PFilter.mem_principal.mpr le_rfl

/-- Non-tautology witness: on `Bool`, the top filter `⊤` is not maximal proper. -/
theorem exists_nontrivial_not_isMaximalProper :
    ∃ (L : Type) (_ : GeneralizedBooleanAlgebra L) (_ : Nontrivial L) (F : _root_.Order.PFilter L),
      ¬ IsMaximalProper F :=
  ⟨Bool, inferInstance, inferInstance, ⊤, fun h ↦ h.isProper rfl⟩

end PreorderMaximalProper

section SemilatticeSupPrime

variable {L : Type*} [SemilatticeSup L]

/-- On a join-semilattice `L`, a filter `F : Order.PFilter L` is prime (`Order.PFilter.IsPrime`)
if and only if `F` is proper and satisfies `a ⊔ b ∈ F → a ∈ F ∨ b ∈ F` for all `a, b : L`. -/
theorem isPrime_iff_isProper_and_sup {F : _root_.Order.PFilter L} :
    F.IsPrime ↔ F.IsProper ∧ ∀ a b : L, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F := by
  rw [_root_.Order.PFilter.isPrime_iff]
  refine ⟨fun h ↦ ⟨_root_.Order.PFilter.isProper_iff.mpr (Set.nonempty_compl.mp h.Nonempty),
      fun a b hab ↦ ?_⟩,
    fun ⟨hprop, hsup⟩ ↦ ⟨fun x y hxy hx hy ↦ hx (F.mem_of_le hxy hy),
      Set.nonempty_compl.mpr hprop, fun x hx y hy ↦
        ⟨x ⊔ y, fun hxy ↦ (hsup x y hxy).elim hx hy, le_sup_left, le_sup_right⟩⟩⟩
  by_contra hnot; push Not at hnot
  obtain ⟨z, hz, haz, hbz⟩ := h.Directed a hnot.1 b hnot.2
  exact hz (F.mem_of_le (sup_le haz hbz) hab)

end SemilatticeSupPrime

end PFilter

namespace Ideal

section PrimeIdealSeparation

variable {L : Type*} [DistribLattice L]

/-- **Prime Ideal Separation (Zorn extension)**: given an ideal `I` and a filter `F` of a
distributive lattice `L` with `I ∩ F = ∅`, there exists an ideal `I'` maximal among ideals
containing `I` and disjoint from `F`. -/
theorem exists_maximal_disjoint_filter (I : _root_.Order.Ideal L) (F : _root_.Order.PFilter L)
    (hdisj : Disjoint (I : Set L) (F : Set L)) :
    ∃ I' : _root_.Order.Ideal L, I ≤ I' ∧
      Maximal (fun J : _root_.Order.Ideal L ↦ Disjoint (J : Set L) (F : Set L)) I' := by
  let S : Set (Set L) := {s : Set L | Order.IsIdeal s ∧ Disjoint s (F : Set L)}
  obtain ⟨m, hIm, hm_max⟩ := zorn_subset_nonempty S (fun c hcS hc_chain hc_ne ↦
    ⟨⋃₀ c, ⟨_root_.Order.isIdeal_sUnion_of_isChain (fun s hs ↦ (hcS hs).1) hc_chain hc_ne,
      Set.disjoint_sUnion_left.mpr fun s hs ↦ (hcS hs).2⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩)
    (I : Set L) ⟨I.isIdeal, hdisj⟩
  exact ⟨hm_max.prop.1.toIdeal, hIm, hm_max.prop.2,
    fun J hJ hle ↦ hm_max.le_of_ge ⟨J.isIdeal, hJ⟩ hle⟩

/-- Every ideal `I'` maximal with respect to being disjoint from a filter `F` in a distributive
lattice `L` is a prime ideal. -/
theorem isPrime_of_maximal_disjoint_filter {I' : _root_.Order.Ideal L} {F : _root_.Order.PFilter L}
    (hmax : Maximal (fun J : _root_.Order.Ideal L ↦ Disjoint (J : Set L) (F : Set L)) I') :
    I'.IsPrime := by
  obtain ⟨f₀, hf₀⟩ := F.nonempty
  have hprop : I'.IsProper :=
    _root_.Order.Ideal.isProper_of_notMem (p := f₀) fun hf₀' ↦
    Set.disjoint_left.mp hmax.prop hf₀' hf₀
  refine _root_.Order.Ideal.IsPrime.of_mem_or_mem fun {x y} hxy ↦ ?_
  by_contra hnot; push Not at hnot
  obtain ⟨hx, hy⟩ := hnot
  have hdisj_x :
      ¬ Disjoint ((I' ⊔ _root_.Order.Ideal.principal x : _root_.Order.Ideal L) : Set L)
        (F : Set L) :=
    fun h ↦ hx (_root_.Order.Ideal.principal_le_iff.mp
      (le_sup_right.trans (hmax.le_of_ge h le_sup_left)))
  have hdisj_y :
      ¬ Disjoint ((I' ⊔ _root_.Order.Ideal.principal y : _root_.Order.Ideal L) : Set L)
        (F : Set L) :=
    fun h ↦ hy (_root_.Order.Ideal.principal_le_iff.mp
      (le_sup_right.trans (hmax.le_of_ge h le_sup_left)))
  rw [Set.not_disjoint_iff] at hdisj_x hdisj_y
  obtain ⟨fx, hfxJ, hfxF⟩ := hdisj_x; obtain ⟨fy, hfyJ, hfyF⟩ := hdisj_y
  change fx ∈ I' ⊔ _root_.Order.Ideal.principal x at hfxJ
  change fy ∈ I' ⊔ _root_.Order.Ideal.principal y at hfyJ
  rw [_root_.Order.Ideal.mem_sup] at hfxJ hfyJ
  obtain ⟨a, ha, u, hu, hfx_le⟩ := hfxJ; obtain ⟨b, hb, v, hv, hfy_le⟩ := hfyJ
  rw [_root_.Order.Ideal.mem_principal] at hu hv
  have hinf_le : fx ⊓ fy ≤ (a ⊔ b) ⊔ (x ⊓ y) := calc
    fx ⊓ fy ≤ (a ⊔ x) ⊓ (b ⊔ y) :=
      inf_le_inf (hfx_le.trans (sup_le_sup_left hu a)) (hfy_le.trans (sup_le_sup_left hv b))
    _ ≤ (a ⊔ b ⊔ x) ⊓ (a ⊔ b ⊔ y) :=
      inf_le_inf (sup_le_sup_right le_sup_left x) (sup_le_sup_right le_sup_right y)
    _ = (a ⊔ b) ⊔ (x ⊓ y) := (sup_inf_left (a ⊔ b) x y).symm
  exact Set.disjoint_left.mp hmax.prop
    (I'.lower hinf_le (I'.sup_mem (I'.sup_mem ha hb) hxy)) (F.inf_mem hfxF hfyF)

end PrimeIdealSeparation

end Ideal

section GeneralizedBooleanCharacterization

variable {B : Type*} [GeneralizedBooleanAlgebra B]

/-- Private helper: adjoining an element `b` that meets every member of a filter `F` yields a
filter extending `F`. -/
private def adjoinElemFilter (F : _root_.Order.PFilter B) (b : B) : _root_.Order.PFilter B :=
  _root_.Order.IsPFilter.toPFilter <|
    _root_.Order.IsPFilter.of_def (F := {z : B | ∃ p ∈ F, p ⊓ b ≤ z})
      (let ⟨p₀, hp₀⟩ := F.nonempty; ⟨p₀ ⊓ b, p₀, hp₀, le_rfl⟩)
      (fun x ⟨p₁, hp₁, hx⟩ y ⟨p₂, hp₂, hy⟩ ↦
        ⟨x ⊓ y, ⟨p₁ ⊓ p₂, F.inf_mem hp₁ hp₂,
          (by ac_rfl : (p₁ ⊓ p₂) ⊓ b = (p₁ ⊓ b) ⊓ (p₂ ⊓ b)).trans_le (inf_le_inf hx hy)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hxy ⟨p, hp, hpx⟩ ↦ ⟨p, hp, hpx.trans hxy⟩)

private lemma le_adjoinElemFilter (F : _root_.Order.PFilter B) (b : B) : F ≤ adjoinElemFilter F b :=
  fun p hp ↦ ⟨p, hp, inf_le_left⟩

namespace PFilter

/-- In a generalized Boolean algebra, a filter `F` is maximal proper if and only if it is proper
and for all `a, b : B`, `a ∈ F` implies `a ⊓ b ∈ F` or `a \ b ∈ F`. -/
theorem isMaximalProper_iff_inf_mem_or_sdiff_mem {F : _root_.Order.PFilter B} :
    IsMaximalProper F ↔ F.IsProper ∧ ∀ a b : B, a ∈ F → a ⊓ b ∈ F ∨ a \ b ∈ F := by
  refine ⟨fun hmax ↦ ⟨hmax.isProper, fun a b ha ↦ ?_⟩, fun ⟨hprop, hsplit⟩ ↦ ?_⟩
  · by_cases hbot : ∃ p ∈ F, p ⊓ b = ⊥
    · obtain ⟨p, hp, hpb⟩ := hbot
      exact Or.inr <| F.mem_of_le (GeneralizedBooleanAlgebra.le_sdiff_iff_le_and_inf_eq_bot.mpr
        ⟨inf_le_left, by rw [inf_assoc, hpb, inf_bot_eq]⟩) (F.inf_mem ha hp)
    · push Not at hbot
      have hGprop : (adjoinElemFilter F b).IsProper := by
        rw [_root_.Order.PFilter.isProper_iff_bot_notMem]
        rintro ⟨p, hp, hpbot⟩
        exact hbot p hp (le_bot_iff.mp hpbot)
      have hFeq : F = adjoinElemFilter F b := hmax.eq_of_le hGprop (le_adjoinElemFilter F b)
      have hbF : b ∈ F := hFeq.symm ▸ (let ⟨p₀, hp₀⟩ := F.nonempty; ⟨p₀, hp₀, inf_le_right⟩)
      exact Or.inl (F.inf_mem ha hbF)
  · rw [isMaximalProper_iff]
    refine ⟨hprop, fun G hG hFG x hxG ↦ ?_⟩
    obtain ⟨a, haF⟩ := F.nonempty
    rcases hsplit a x haF with hax | hasx
    · exact F.mem_of_le inf_le_right hax
    · exfalso
      have hbotG : (a \ x) ⊓ x ∈ G := G.inf_mem (hFG hasx) hxG
      rw [inf_sdiff_self_left] at hbotG
      exact _root_.Order.PFilter.isProper_iff_bot_notMem.mp hG hbotG

/-- In a generalized Boolean algebra, a filter is maximal proper if and only if it is prime. -/
theorem isMaximalProper_iff_isPrime {F : _root_.Order.PFilter B} :
    IsMaximalProper F ↔ F.IsPrime := by
  rw [isMaximalProper_iff_inf_mem_or_sdiff_mem, isPrime_iff_isProper_and_sup]
  refine ⟨fun ⟨hprop, hsplit⟩ ↦ ⟨hprop, fun a b hab ↦ ?_⟩,
    fun ⟨hprop, hsup⟩ ↦ ⟨hprop, fun a b ha ↦ ?_⟩⟩
  · rcases hsplit (a ⊔ b) a hab with ha' | hb'
    · exact Or.inl (F.mem_of_le inf_le_right ha')
    · exact Or.inr (F.mem_of_le (sdiff_le_iff'.mpr (sup_comm a b).le) hb')
  · rw [GeneralizedBooleanAlgebra.eq_inf_sup_sdiff a b] at ha; exact hsup (a ⊓ b) (a \ b) ha

/-- Three-way characterization of ultrafilters (maximal proper filters) in a generalized Boolean
algebra: (0) maximal proper, (1) prime, and (2) proper with the relative-complement dichotomy
`a ∈ F → a ⊓ b ∈ F ∨ a \ b ∈ F`. -/
theorem tfae_isMaximalProper (F : _root_.Order.PFilter B) :
    List.TFAE
      [ IsMaximalProper F
      , F.IsPrime
      , F.IsProper ∧ ∀ a b : B, a ∈ F → a ⊓ b ∈ F ∨ a \ b ∈ F ] := by
  tfae_have 1 ↔ 2 := isMaximalProper_iff_isPrime
  tfae_have 1 ↔ 3 := isMaximalProper_iff_inf_mem_or_sdiff_mem
  tfae_finish

/-- Given an ideal `I` and a filter `F` in a generalized Boolean algebra `B` with `I ∩ F = ∅`,
there exists a maximal proper filter `F'` extending `F` and disjoint from `I`. -/
theorem exists_isMaximalProper_le_and_disjoint_ideal (I : _root_.Order.Ideal B)
    (F : _root_.Order.PFilter B)
    (hdisj : Disjoint (I : Set B) (F : Set B)) :
    ∃ F' : _root_.Order.PFilter B,
      F ≤ F' ∧ IsMaximalProper F' ∧ Disjoint (I : Set B) (F' : Set B) := by
  obtain ⟨I', hII', hI'max⟩ := PaperLib.Order.Ideal.exists_maximal_disjoint_filter I F hdisj
  have hI'prime : I'.IsPrime :=
    PaperLib.Order.Ideal.isPrime_of_maximal_disjoint_filter hI'max
  let F' : _root_.Order.PFilter B := (_root_.Order.Ideal.primeComplEquiv B ⟨I', hI'prime⟩).val
  have hF'coe : (F' : Set B) = (I' : Set B)ᶜ :=
    _root_.Order.Ideal.coe_primeComplEquiv_apply ⟨I', hI'prime⟩
  refine ⟨F', fun x hxF ↦ ?_,
    isMaximalProper_iff_isPrime.mpr
        (_root_.Order.Ideal.primeComplEquiv B ⟨I', hI'prime⟩).property, ?_⟩
  · change x ∈ (F' : Set B); rw [hF'coe]
    exact fun hxI' ↦ Set.disjoint_left.mp hI'max.prop hxI' hxF
  · rw [hF'coe]; exact Set.disjoint_compl_right_iff_subset.mpr hII'

/-- Every nonzero element `a ≠ ⊥` of a generalized Boolean algebra belongs to a maximal proper
filter (ultrafilter). -/
theorem exists_isMaximalProper_mem_of_ne_bot {a : B} (ha : a ≠ ⊥) :
    ∃ F : _root_.Order.PFilter B, IsMaximalProper F ∧ a ∈ F := by
  have hdisj :
      Disjoint ((⊥ : _root_.Order.Ideal B) : Set B)
        ((_root_.Order.PFilter.principal a) : Set B) := by
    rw [Set.disjoint_left]
    intro x hxbot hxa
    rw [← _root_.Order.Ideal.principal_bot, SetLike.mem_coe, _root_.Order.Ideal.mem_principal,
      le_bot_iff] at hxbot
    rw [SetLike.mem_coe, _root_.Order.PFilter.mem_principal, hxbot, le_bot_iff] at hxa
    exact ha hxa
  obtain ⟨F', hle, hmax, _⟩ :=
    exists_isMaximalProper_le_and_disjoint_ideal (⊥ : _root_.Order.Ideal B)
      (_root_.Order.PFilter.principal a)
      hdisj
  exact ⟨F', hmax, hle (_root_.Order.PFilter.mem_principal.mpr le_rfl)⟩

/-- Subset complementation gives a bidirectional correspondence between prime filter carriers and
prime ideal carriers, bridging directly to `Order.Ideal.primeComplEquiv`. -/
theorem exists_isPrime_coe_eq_iff_exists_isPrime_ideal_coe_eq_compl {P : Type*} [Preorder P]
    {S : Set P} :
    (∃ F : _root_.Order.PFilter P, F.IsPrime ∧ (F : Set P) = S) ↔
      ∃ I : _root_.Order.Ideal P, I.IsPrime ∧ (I : Set P) = Sᶜ := by
  refine ⟨fun ⟨F, hF, hFS⟩ ↦ ?_, fun ⟨I, hI, hIS⟩ ↦ ?_⟩
  · let p := (_root_.Order.Ideal.primeComplEquiv P).symm ⟨F, hF⟩
    exact ⟨p.val, p.property, (_root_.Order.Ideal.coe_primeComplEquiv_symm_apply ⟨F, hF⟩).trans
      (congrArg compl hFS)⟩
  · let p := _root_.Order.Ideal.primeComplEquiv P ⟨I, hI⟩
    exact ⟨p.val, p.property, (_root_.Order.Ideal.coe_primeComplEquiv_apply ⟨I, hI⟩).trans <| by
      rw [hIS, compl_compl]⟩

end PFilter

namespace Ideal

/-- In a generalized Boolean algebra, a proper ideal is maximal (`Order.Ideal.IsMaximal`) if and
only if it is prime (`Order.Ideal.IsPrime`). -/
theorem isMaximal_iff_isPrime_of_generalizedBooleanAlgebra {I : _root_.Order.Ideal B} :
    I.IsMaximal ↔ I.IsPrime := by
  refine ⟨fun hI ↦ @_root_.Order.Ideal.IsMaximal.isPrime B _ I hI, fun hI ↦ ?_⟩
  rw [_root_.Order.Ideal.isMaximal_iff]
  refine ⟨hI.toIsProper, fun J hIJ ↦ ?_⟩
  obtain ⟨y, hyJ, hyI⟩ := Set.exists_of_ssubset hIJ
  rw [Set.eq_univ_iff_forall]
  intro x
  have hdisj : (x \ y) ⊓ y ∈ I := by rw [inf_sdiff_self_left]; exact I.bot_mem
  have hxyI : x \ y ∈ I := (hI.mem_or_mem hdisj).resolve_right hyI
  have hxJ : x ⊓ y ⊔ x \ y ∈ J := J.sup_mem (J.lower inf_le_right hyJ) (hIJ.le hxyI)
  rwa [sup_inf_sdiff] at hxJ

end Ideal

end GeneralizedBooleanCharacterization

end Order

end FiltersIdealsSeparation

/-! ### Bundled ultrafilters on generalized Boolean algebras and contravariant pullback -/

section BundledUltrafilters

/-- An ultrafilter (maximal proper filter) on a generalized Boolean algebra `B`. -/
@[ext]
structure GenBoolUltrafilter (B : Type*) [GeneralizedBooleanAlgebra B] where
  /-- The underlying order filter on `B`. -/
  toPFilter : _root_.Order.PFilter B
  /-- Maximality among proper filters. -/
  isMaximalProper : PaperLib.Order.PFilter.IsMaximalProper toPFilter

namespace GenBoolUltrafilter

variable {A B C : Type*}
  [GeneralizedBooleanAlgebra A] [GeneralizedBooleanAlgebra B] [GeneralizedBooleanAlgebra C]

/-- `SetLike` instance viewing a `GenBoolUltrafilter B` as a subset of `B`. -/
instance instSetLike : SetLike (GenBoolUltrafilter B) B where
  coe U := U.toPFilter
  coe_injective _ _ h := GenBoolUltrafilter.ext (SetLike.coe_injective h)

@[simp, grind =]
lemma mem_toPFilter (U : GenBoolUltrafilter B) (a : B) : a ∈ U.toPFilter ↔ a ∈ U := Iff.rfl

/-- Every `GenBoolUltrafilter B` has a prime underlying `Order.PFilter B`. -/
theorem isPrime (U : GenBoolUltrafilter B) : U.toPFilter.IsPrime :=
  PaperLib.Order.PFilter.isMaximalProper_iff_isPrime.mp U.isMaximalProper

/-- Every `GenBoolUltrafilter B` has a proper underlying `Order.PFilter B`. -/
theorem isProper (U : GenBoolUltrafilter B) : U.toPFilter.IsProper := U.isMaximalProper.isProper

/-- The bottom element `⊥` never belongs to a `GenBoolUltrafilter B`. -/
@[simp] theorem bot_notMem (U : GenBoolUltrafilter B) : (⊥ : B) ∉ U :=
  U.isMaximalProper.bot_notMem

/-- Upward closure of a `GenBoolUltrafilter B`. -/
theorem mem_of_le (U : GenBoolUltrafilter B) {a b : B} (hab : a ≤ b) (ha : a ∈ U) : b ∈ U :=
  U.toPFilter.mem_of_le hab ha

/-- Nonemptiness of a `GenBoolUltrafilter B`. -/
theorem nonempty (U : GenBoolUltrafilter B) : (U : Set B).Nonempty := U.toPFilter.nonempty

/-- Meet membership in a `GenBoolUltrafilter B`. -/
@[simp, grind =]
theorem mem_inf_iff (U : GenBoolUltrafilter B) (a b : B) : a ⊓ b ∈ U ↔ a ∈ U ∧ b ∈ U :=
  _root_.Order.PFilter.inf_mem_iff

/-- Join membership in a `GenBoolUltrafilter B` (primality). -/
@[simp, grind =]
theorem mem_sup_iff (U : GenBoolUltrafilter B) (a b : B) : a ⊔ b ∈ U ↔ a ∈ U ∨ b ∈ U :=
  ⟨(PaperLib.Order.PFilter.isPrime_iff_isProper_and_sup.mp U.isPrime).2 a b,
    fun h ↦ h.elim (U.mem_of_le le_sup_left) (U.mem_of_le le_sup_right)⟩

/-- Relative complement dichotomy inside a `GenBoolUltrafilter B`: if `a ∈ U`, then either
`b ∈ U` or `a \ b ∈ U`. -/
theorem mem_or_sdiff_mem (U : GenBoolUltrafilter B) {a : B} (ha : a ∈ U) (b : B) :
    b ∈ U ∨ a \ b ∈ U := by
  rcases (PaperLib.Order.PFilter.isMaximalProper_iff_inf_mem_or_sdiff_mem.mp
    U.isMaximalProper).2 a b ha
    with h | h
  · exact Or.inl (U.mem_of_le inf_le_right h)
  · exact Or.inr h

/-- Every nonzero element `a ≠ ⊥` belongs to some `GenBoolUltrafilter B`. -/
theorem exists_mem_of_ne_bot {a : B} (ha : a ≠ ⊥) : ∃ U : GenBoolUltrafilter B, a ∈ U :=
  let ⟨F, hFmax, haF⟩ := PaperLib.Order.PFilter.exists_isMaximalProper_mem_of_ne_bot ha
  ⟨⟨F, hFmax⟩, haF⟩

/-- Every filter `F` disjoint from an ideal `I` extends to a `GenBoolUltrafilter B` disjoint from
`I`. -/
theorem exists_le_and_disjoint_ideal (I : _root_.Order.Ideal B) (F : _root_.Order.PFilter B)
    (hdisj : Disjoint (I : Set B) (F : Set B)) :
    ∃ U : GenBoolUltrafilter B, F ≤ U.toPFilter ∧ Disjoint (I : Set B) (U : Set B) :=
  let ⟨F', hle, hmax, hdisj'⟩ :=
    PaperLib.Order.PFilter.exists_isMaximalProper_le_and_disjoint_ideal I F hdisj
  ⟨⟨F', hmax⟩, hle, hdisj'⟩

/-- Order separation by ultrafilters: if `¬ a ≤ b`, there is an ultrafilter containing `a` and
omitting `b`. -/
theorem exists_mem_and_notMem_of_not_le {a b : B} (h : ¬ a ≤ b) :
    ∃ U : GenBoolUltrafilter B, a ∈ U ∧ b ∉ U := by
  obtain ⟨U, hmem⟩ := exists_mem_of_ne_bot fun heq ↦ h (sdiff_eq_bot_iff.mp heq)
  refine ⟨U, U.mem_of_le sdiff_le hmem, fun hb ↦ ?_⟩
  have hbot : (a \ b) ⊓ b ∈ U := (U.mem_inf_iff (a \ b) b).mpr ⟨hmem, hb⟩
  rw [inf_sdiff_self_left] at hbot; exact U.bot_notMem hbot

/-- Point separation by ultrafilters: for any two distinct elements `a ≠ b`, there is an
ultrafilter containing one and omitting the other. -/
theorem exists_mem_and_notMem_of_ne {a b : B} (h : a ≠ b) :
    ∃ U : GenBoolUltrafilter B, (a ∈ U ∧ b ∉ U) ∨ (b ∈ U ∧ a ∉ U) := by
  by_cases hab : a ≤ b
  · obtain ⟨U, hbU, haU⟩ := exists_mem_and_notMem_of_not_le fun h' ↦ h (le_antisymm hab h')
    exact ⟨U, Or.inr ⟨hbU, haU⟩⟩
  · obtain ⟨U, haU, hbU⟩ := exists_mem_and_notMem_of_not_le hab
    exact ⟨U, Or.inl ⟨haU, hbU⟩⟩

/-- Contravariant pullback of a `GenBoolUltrafilter B` along a proper homomorphism
`f : ProperGeneralizedBooleanAlgHom A B`. Properness ensures that the preimage is nonempty. -/
@[expose] def comap (f : ProperGeneralizedBooleanAlgHom A B) (U : GenBoolUltrafilter B) :
    GenBoolUltrafilter A where
  toPFilter := _root_.Order.IsPFilter.toPFilter <|
    _root_.Order.IsPFilter.of_def (F := f ⁻¹' (U : Set B))
      (by obtain ⟨b, hbU⟩ := U.nonempty; obtain ⟨a, hba⟩ := f.isProper b
          exact ⟨a, U.mem_of_le hba hbU⟩)
      (fun x hx y hy ↦ ⟨x ⊓ y, by
        change f (x ⊓ y) ∈ U; rw [map_inf, mem_inf_iff]; exact ⟨hx, hy⟩,
        inf_le_left, inf_le_right⟩)
      (fun hxy hx ↦ U.mem_of_le (OrderHomClass.mono f hxy) hx)
  isMaximalProper := by
    rw [PaperLib.Order.PFilter.isMaximalProper_iff_isPrime,
      PaperLib.Order.PFilter.isPrime_iff_isProper_and_sup]
    refine ⟨_root_.Order.PFilter.isProper_iff_bot_notMem.mpr ?_, fun x y hxy ↦ ?_⟩
    · change f ⊥ ∉ U; rw [map_bot]; exact U.bot_notMem
    · change f (x ⊔ y) ∈ U at hxy; rw [map_sup, mem_sup_iff] at hxy; exact hxy

theorem comap_def (f : ProperGeneralizedBooleanAlgHom A B) (U : GenBoolUltrafilter B) :
    (U.comap f : Set A) = f ⁻¹' (U : Set B) := rfl

/-- Membership in `GenBoolUltrafilter.comap f U` is given by `f a ∈ U`. -/
@[simp, grind =]
lemma mem_comap (f : ProperGeneralizedBooleanAlgHom A B) (U : GenBoolUltrafilter B) (a : A) :
    a ∈ U.comap f ↔ f a ∈ U := Iff.rfl

@[simp, grind =] lemma comap_id (U : GenBoolUltrafilter A) :
    U.comap (ProperGeneralizedBooleanAlgHom.id A) = U := SetLike.ext fun _ ↦ Iff.rfl

/-- Pullback of ultrafilters is contravariantly functorial under composition of proper
homomorphisms. -/
@[simp, grind =] lemma comap_comp (g : ProperGeneralizedBooleanAlgHom B C)
    (f : ProperGeneralizedBooleanAlgHom A B) (U : GenBoolUltrafilter C) :
    U.comap (g.comp f) = (U.comap g).comap f := SetLike.ext fun _ ↦ Iff.rfl

end GenBoolUltrafilter

end BundledUltrafilters

end PaperLib
