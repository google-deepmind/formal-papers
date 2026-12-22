module

public import PaperLib.Logic.NonClassical.ModalAlgebra
public import Mathlib.Order.Heyting.Hom

import Mathlib.Order.Fin.Basic

/-!
# Heyting Algebras with Operators, Morphisms, and Dunn / Fischer Servi Extensions

This module develops Heyting algebras with operators (`HeytingModalAlgebra`, often called
HK-algebras in intuitionistic modal logic), their morphisms and isomorphisms, and the canonical
equational extensions of Dunn (`IsDunn`) and Fischer Servi (`IsFischerServi`):
1. **Heyting algebras with operators (`HeytingModalAlgebra`)**: Heyting algebras equipped with
   normal necessity $\Box$ ($\Box \top = \top$, $\Box(a \sqcap b) = \Box a \sqcap \Box b$) and
   normal possibility $\Diamond$ ($\Diamond \bot = \bot$, $\Diamond(a \sqcup b) = \Diamond a \sqcup
   \Diamond b$), with monotonicity, join-superadditivity, meet-submultiplicativity, and
   implicational normality.
2. **Morphisms (`HeytingModalHomClass`, `HeytingModalHom`, `HeytingModalEquiv`)**: bundled
   homomorphisms and isomorphisms preserving the Heyting and modal operations, including
   upgrade of bijective homomorphisms (`HeytingModalEquiv.ofBijective`).
3. **Axiomatic extensions**: Dunn's axioms `IsDunn` (`(D1)` and `(D2)`), Fischer Servi's axioms
   `IsFischerServi` (`(FS1)` and `(FS2)`), isomorphism invariance, and the canonical embedding of
   classical normal `ModalAlgebra`s into Dunn and Fischer Servi `HeytingModalAlgebra`s.

## Main declarations

- `HeytingModalAlgebra`, `HeytingModalAlgebra.box_mono`, `HeytingModalAlgebra.diamond_mono`,
  `HeytingModalAlgebra.le_box_sup`, `HeytingModalAlgebra.diamond_inf_le`,
  `HeytingModalAlgebra.box_himp_le`: Heyting algebras with operators and basic calculus.
- `HeytingModalHomClass`, `HeytingModalHom`, `HeytingModalEquiv`,
  `HeytingModalEquiv.ofBijective`: morphisms and isomorphisms of Heyting algebras with operators.
- `HeytingModalAlgebra.IsDunn`, `HeytingModalAlgebra.isDunn_def`,
  `HeytingModalAlgebra.isDunn_iff`, `HeytingModalAlgebra.IsFischerServi`,
  `HeytingModalAlgebra.isFischerServi_def`, `HeytingModalAlgebra.isFischerServi_iff`,
  `HeytingModalEquiv.isDunn_iff`, `HeytingModalEquiv.isFischerServi_iff`: Dunn and Fischer Servi
  axiomatic extensions.
- `ModalAlgebra.toHeytingModalAlgebra`, `ModalAlgebra.isDunn_toHeytingModalAlgebra`,
  `ModalAlgebra.isFischerServi_toHeytingModalAlgebra`,
  `KripkeFrame.ComplexAlgebra.instHeytingModalAlgebra`,
  `KripkeFrame.ComplexAlgebra.instIsDunn`, `KripkeFrame.ComplexAlgebra.instIsFischerServi`:
  classical modal algebras and Kripke complex algebras as Dunn and Fischer Servi Heyting
  algebras with operators.
- `HeytingModalAlgebra.exists_nontrivial_heytingModalAlgebra_not_boolean`,
  `HeytingModalAlgebra.exists_nontrivial_not_isDunn`: positive and negative witnesses.

## References

* Jónsson, B. & Tarski, A. (1951–1952), Boolean Algebras with Operators I & II, Amer. J. Math.
* Blackburn, P., de Rijke, M., & Venema, Y. (2001), Modal Logic, Cambridge Univ. Press — missing
  textbook reference for Kripke complex algebras, ultrafilter frames, and T/K4/B/S5
  correspondence in ModalAlgebra.lean.
* Fischer Servi, G. (1977/1984) & Dunn, J. M. (1995), Positive Modal Logic, Studia Logica —
  missing classical references for HK-algebras, IsDunn, and IsFischerServi in
  HeytingModalAlgebra.lean.
* Horn, A. (1969), Logic with truth values in a linearly ordered Heyting algebra, J. Symbolic
  Logic; Esakia, L. (1974/2019), Heyting Algebras: Duality Theory — missing classical references
  for Gödel algebras and finite forest poset duality in GodelAlgebra.lean.
* Tommaso Flaminio, Lluis Godo, Paula Menchón, Ricardo O. Rodriguez, *Algebras and relational
  frames for G\"{o}del modal logic and some of its extensions*, arXiv:2110.02528 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Heyting algebras with operators -/

/-- A **Heyting algebra with operators** (HK-algebra) is a Heyting algebra `A` equipped with normal
necessity `box` ($\Box \top = \top$, $\Box(a \sqcap b) = \Box a \sqcap \Box b$) and normal
possibility `diamond` ($\Diamond \bot = \bot$, $\Diamond(a \sqcup b) = \Diamond a \sqcup
\Diamond b$). -/
class HeytingModalAlgebra (A : Type*) extends HeytingAlgebra A where
  /-- The unary necessity operator $\Box : A \to A$. -/
  box : A → A
  /-- The unary possibility operator $\Diamond : A \to A$. -/
  diamond : A → A
  /-- Normality of $\Box$ on top: $\Box \top = \top$. -/
  box_top : box ⊤ = ⊤
  /-- Distributivity of $\Box$ over meets: $\Box(a \sqcap b) = \Box a \sqcap \Box b$. -/
  box_inf (a b : A) : box (a ⊓ b) = box a ⊓ box b
  /-- Normality of $\Diamond$ on bottom: $\Diamond \bot = \bot$. -/
  diamond_bot : diamond ⊥ = ⊥
  /-- Distributivity of $\Diamond$ over joins:
  $\Diamond(a \sqcup b) = \Diamond a \sqcup \Diamond b$. -/
  diamond_sup (a b : A) : diamond (a ⊔ b) = diamond a ⊔ diamond b

namespace HeytingModalAlgebra

section Basic

variable {A : Type*} [HeytingModalAlgebra A]

attribute [simp, grind =] box_top box_inf diamond_bot diamond_sup

/-- Necessity `box` is monotone on any `HeytingModalAlgebra`. -/
theorem box_mono : Monotone (box : A → A) := fun a b hab ↦ by
  have h : box a = box a ⊓ box b := by rw [← box_inf, inf_eq_left.mpr hab]
  exact inf_eq_left.mp h.symm

/-- Congruence monotonicity lemma for `HeytingModalAlgebra.box`. -/
@[gcongr]
lemma box_le_box {a b : A} (h : a ≤ b) : box a ≤ box b := box_mono h

/-- Possibility `diamond` is monotone on any `HeytingModalAlgebra`. -/
theorem diamond_mono : Monotone (diamond : A → A) := fun a b hab ↦ by
  have h : diamond b = diamond a ⊔ diamond b := by rw [← diamond_sup, sup_eq_right.mpr hab]
  exact le_sup_left.trans_eq h.symm

/-- Congruence monotonicity lemma for `HeytingModalAlgebra.diamond`. -/
@[gcongr]
lemma diamond_le_diamond {a b : A} (h : a ≤ b) : diamond a ≤ diamond b := diamond_mono h

/-- Necessity is superadditive with respect to binary joins: `box a ⊔ box b ≤ box (a ⊔ b)`. -/
lemma le_box_sup (a b : A) : box a ⊔ box b ≤ box (a ⊔ b) :=
  sup_le (box_mono le_sup_left) (box_mono le_sup_right)

/-- Possibility is submultiplicative on meets: `diamond (a ⊓ b) ≤ diamond a ⊓ diamond b`. -/
lemma diamond_inf_le (a b : A) : diamond (a ⊓ b) ≤ diamond a ⊓ diamond b :=
  le_inf (diamond_mono inf_le_left) (diamond_mono inf_le_right)

/-- Internal normality in implicational form: `box (a ⇨ b) ≤ box a ⇨ box b`. -/
theorem box_himp_le (a b : A) : box (a ⇨ b) ≤ box a ⇨ box b := by
  rw [le_himp_iff, ← box_inf]
  exact box_mono (inf_comm (a ⇨ b) a ▸ inf_himp_le)

end Basic

end HeytingModalAlgebra

/-! ### Morphisms and isomorphisms of Heyting algebras with operators -/

/-- `HeytingModalHomClass F A B` asserts that `F` is a type of Heyting homomorphisms commuting
with `box` and `diamond`. -/
class HeytingModalHomClass (F A B : Type*) [HeytingModalAlgebra A] [HeytingModalAlgebra B]
    [FunLike F A B] : Prop extends HeytingHomClass F A B where
  /-- Commutation with $\Box$. -/
  map_box (f : F) (a : A) : f (HeytingModalAlgebra.box a) = HeytingModalAlgebra.box (f a)
  /-- Commutation with $\Diamond$. -/
  map_diamond (f : F) (a : A) :
    f (HeytingModalAlgebra.diamond a) = HeytingModalAlgebra.diamond (f a)

attribute [simp, grind =] HeytingModalHomClass.map_box HeytingModalHomClass.map_diamond

/-- Bundled homomorphism between Heyting algebras with operators. -/
structure HeytingModalHom (A B : Type*) [HeytingModalAlgebra A] [HeytingModalAlgebra B]
    extends HeytingHom A B where
  /-- Preservation of $\Box$. -/
  map_box' : ∀ a : A, toFun (HeytingModalAlgebra.box a) = HeytingModalAlgebra.box (toFun a)
  /-- Preservation of $\Diamond$. -/
  map_diamond' : ∀ a : A,
    toFun (HeytingModalAlgebra.diamond a) = HeytingModalAlgebra.diamond (toFun a)

namespace HeytingModalHom

section Operations

variable {A B C D : Type*} [HeytingModalAlgebra A] [HeytingModalAlgebra B]
  [HeytingModalAlgebra C] [HeytingModalAlgebra D]

/-- `DFunLike` instance for bundled `HeytingModalHom` morphisms. -/
instance instFunLike : FunLike (HeytingModalHom A B) A B where
  coe f := f.toHeytingHom
  coe_injective f g h := by
    cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `HeytingModalHomClass` instance for bundled `HeytingModalHom` morphisms. -/
instance instHeytingModalHomClass : HeytingModalHomClass (HeytingModalHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_bot f := f.map_bot'
  map_himp f := f.map_himp'
  map_box f := f.map_box'
  map_diamond f := f.map_diamond'

/-- The underlying function `f.toFun` agrees with coercion `⇑f`. -/
@[simp, grind =] lemma toFun_eq_coe (f : HeytingModalHom A B) : f.toFun = f := rfl

/-- Coercion of `f.toHeytingHom` agrees with `⇑f`. -/
@[simp, grind =] lemma coe_toHeytingHom (f : HeytingModalHom A B) : ⇑f.toHeytingHom = f := rfl

/-- Two `HeytingModalHom` morphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : HeytingModalHom A B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- Composition of `HeytingModalHom`s. -/
def comp (g : HeytingModalHom B C) (f : HeytingModalHom A B) : HeytingModalHom A C where
  toHeytingHom := g.toHeytingHom.comp f.toHeytingHom
  map_box' a := by
    change g (f (HeytingModalAlgebra.box a)) = HeytingModalAlgebra.box (g (f a))
    rw [HeytingModalHomClass.map_box, HeytingModalHomClass.map_box]
  map_diamond' a := by
    change g (f (HeytingModalAlgebra.diamond a)) = HeytingModalAlgebra.diamond (g (f a))
    rw [HeytingModalHomClass.map_diamond, HeytingModalHomClass.map_diamond]

/-- Coercion of composed `HeytingModalHom`s is function composition. -/
@[simp, grind =]
lemma coe_comp (g : HeytingModalHom B C) (f : HeytingModalHom A B) : ⇑(g.comp f) = g ∘ f := rfl

/-- Pointwise evaluation of composed `HeytingModalHom`s. -/
@[simp, grind =]
lemma comp_apply (g : HeytingModalHom B C) (f : HeytingModalHom A B) (a : A) :
    g.comp f a = g (f a) := rfl

/-- Composition of `HeytingModalHom`s is associative. -/
@[simp, grind =]
lemma comp_assoc (h : HeytingModalHom C D) (g : HeytingModalHom B C) (f : HeytingModalHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Operations

section Identity

variable (A : Type*) [HeytingModalAlgebra A]

/-- Identity morphism on a `HeytingModalAlgebra`. -/
protected def id : HeytingModalHom A A where
  toHeytingHom := HeytingHom.id A
  map_box' _ := rfl
  map_diamond' _ := rfl

/-- Coercion of `HeytingModalHom.id A` is the identity function. -/
@[simp, grind =]
lemma coe_id : ⇑(HeytingModalHom.id A) = _root_.id := rfl

/-- Evaluation of `HeytingModalHom.id A` returns its argument unchanged. -/
@[simp, grind =]
lemma id_apply (a : A) : HeytingModalHom.id A a = a := rfl

end Identity

section IdLaws

variable {A B : Type*} [HeytingModalAlgebra A] [HeytingModalAlgebra B]

/-- Composing on the right with `HeytingModalHom.id` is the identity. -/
@[simp, grind =]
lemma comp_id (f : HeytingModalHom A B) : f.comp (HeytingModalHom.id A) = f := by
  ext a; rfl

/-- Composing on the left with `HeytingModalHom.id` is the identity. -/
@[simp, grind =]
lemma id_comp (f : HeytingModalHom A B) : (HeytingModalHom.id B).comp f = f := by
  ext a; rfl

end IdLaws

end HeytingModalHom

/-- Bundled isomorphism between Heyting algebras with operators. -/
structure HeytingModalEquiv (A B : Type*) [HeytingModalAlgebra A] [HeytingModalAlgebra B]
    extends A ≃o B where
  /-- Preservation of $\Box$. -/
  map_box' : ∀ a : A, toFun (HeytingModalAlgebra.box a) = HeytingModalAlgebra.box (toFun a)
  /-- Preservation of $\Diamond$. -/
  map_diamond' : ∀ a : A,
    toFun (HeytingModalAlgebra.diamond a) = HeytingModalAlgebra.diamond (toFun a)

namespace HeytingModalEquiv

variable {A B C : Type*} [HeytingModalAlgebra A] [HeytingModalAlgebra B]
  [HeytingModalAlgebra C]

/-- `EquivLike` instance for `HeytingModalEquiv`. -/
instance instEquivLike : EquivLike (HeytingModalEquiv A B) A B where
  coe e := e.toRelIso
  inv e := e.toRelIso.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact RelIso.ext (congrFun h₁)

/-- `OrderIsoClass` instance for `HeytingModalEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (HeytingModalEquiv A B) A B where
  map_le_map_iff e _ _ := e.map_rel_iff'

/-- `HeytingModalHomClass` instance for `HeytingModalEquiv`. -/
instance instHeytingModalHomClass : HeytingModalHomClass (HeytingModalEquiv A B) A B where
  map_sup e := map_sup e.toRelIso
  map_inf e := map_inf e.toRelIso
  map_bot e := map_bot e.toRelIso
  map_himp e := map_himp e.toRelIso
  map_box e := e.map_box'
  map_diamond e := e.map_diamond'

/-- Two `HeytingModalEquiv`s are equal if they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : HeytingModalEquiv A B} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `HeytingModalHom` of a `HeytingModalEquiv`. -/
def toHeytingModalHom (e : HeytingModalEquiv A B) : HeytingModalHom A B where
  toHeytingHom := OrderIso.toHeytingHom e.toRelIso
  map_box' := e.map_box'
  map_diamond' := e.map_diamond'

/-- Coercion of `e.toHeytingModalHom` agrees with `⇑e`. -/
@[simp, grind =]
lemma coe_toHeytingModalHom (e : HeytingModalEquiv A B) : ⇑e.toHeytingModalHom = ⇑e := rfl

variable (A) in
/-- Reflexive identity isomorphism. -/
protected def refl : HeytingModalEquiv A A where
  toRelIso := OrderIso.refl A
  map_box' _ := rfl
  map_diamond' _ := rfl

/-- Evaluation of `HeytingModalEquiv.refl A`. -/
@[simp, grind =]
lemma refl_apply (a : A) : HeytingModalEquiv.refl A a = a := rfl

/-- Inverse isomorphism. -/
protected def symm (e : HeytingModalEquiv A B) : HeytingModalEquiv B A where
  toRelIso := e.toRelIso.symm
  map_box' b := e.toRelIso.injective <| by
    change e (e.toRelIso.symm (HeytingModalAlgebra.box b)) =
      e (HeytingModalAlgebra.box (e.toRelIso.symm b))
    have h1 : e (e.toRelIso.symm (HeytingModalAlgebra.box b)) = HeytingModalAlgebra.box b :=
      e.toRelIso.apply_symm_apply _
    have h2 : e (e.toRelIso.symm b) = b := e.toRelIso.apply_symm_apply _
    rw [h1, HeytingModalHomClass.map_box, h2]
  map_diamond' b := e.toRelIso.injective <| by
    change e (e.toRelIso.symm (HeytingModalAlgebra.diamond b)) =
      e (HeytingModalAlgebra.diamond (e.toRelIso.symm b))
    have h1 : e (e.toRelIso.symm (HeytingModalAlgebra.diamond b)) =
        HeytingModalAlgebra.diamond b :=
      e.toRelIso.apply_symm_apply _
    have h2 : e (e.toRelIso.symm b) = b := e.toRelIso.apply_symm_apply _
    rw [h1, HeytingModalHomClass.map_diamond, h2]

/-- Left inverse law for `HeytingModalEquiv`. -/
@[simp, grind =]
lemma symm_apply_apply (e : HeytingModalEquiv A B) (a : A) : e.symm (e a) = a := e.left_inv a

/-- Right inverse law for `HeytingModalEquiv`. -/
@[simp, grind =]
lemma apply_symm_apply (e : HeytingModalEquiv A B) (b : B) : e (e.symm b) = b := e.right_inv b

/-- Involution law for `HeytingModalEquiv.symm`. -/
@[simp, grind =]
lemma symm_symm (e : HeytingModalEquiv A B) : e.symm.symm = e := rfl

/-- Transitive composition of `HeytingModalEquiv`s. -/
protected def trans (e₁ : HeytingModalEquiv A B) (e₂ : HeytingModalEquiv B C) :
    HeytingModalEquiv A C where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_box' a := by
    change e₂ (e₁ (HeytingModalAlgebra.box a)) = HeytingModalAlgebra.box (e₂ (e₁ a))
    rw [HeytingModalHomClass.map_box, HeytingModalHomClass.map_box]
  map_diamond' a := by
    change e₂ (e₁ (HeytingModalAlgebra.diamond a)) = HeytingModalAlgebra.diamond (e₂ (e₁ a))
    rw [HeytingModalHomClass.map_diamond, HeytingModalHomClass.map_diamond]

/-- Pointwise evaluation of `e₁.trans e₂`. -/
@[simp, grind =]
lemma trans_apply (e₁ : HeytingModalEquiv A B) (e₂ : HeytingModalEquiv B C) (a : A) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- Upgrade any bijective `HeytingModalHom` to a `HeytingModalEquiv`. -/
noncomputable def ofBijective (f : HeytingModalHom A B) (hf : Function.Bijective f) :
    HeytingModalEquiv A B where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {a b} := by
    change f a ≤ f b ↔ a ≤ b
    rw [← inf_eq_left, ← inf_eq_left (a := a), ← map_inf, hf.injective.eq_iff]
  map_box' := HeytingModalHomClass.map_box f
  map_diamond' := HeytingModalHomClass.map_diamond f

/-- Coercion of `HeytingModalEquiv.ofBijective f hf` equals `⇑f`. -/
@[simp, grind =]
lemma coe_ofBijective (f : HeytingModalHom A B) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

/-- Evaluation of `HeytingModalEquiv.ofBijective f hf` equals `f`. -/
lemma ofBijective_apply (f : HeytingModalHom A B) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a := rfl

end HeytingModalEquiv

/-! ### Dunn and Fischer Servi extensions -/

namespace HeytingModalAlgebra

/-- A `HeytingModalAlgebra` satisfies **Dunn's axioms** (`IsDunn`) if
`(D1) : box (a ⊔ b) ≤ box a ⊔ diamond b` and `(D2) : box a ⊓ diamond b ≤ diamond (a ⊓ b)`. -/
class IsDunn (A : Type*) [HeytingModalAlgebra A] : Prop where
  /-- First Dunn axiom: $\Box(a \sqcup b) \le \Box a \sqcup \Diamond b$. -/
  dunn1 (a b : A) : box (a ⊔ b) ≤ box a ⊔ diamond b
  /-- Second Dunn axiom: $\Box a \sqcap \Diamond b \le \Diamond(a \sqcap b)$. -/
  dunn2 (a b : A) : box a ⊓ diamond b ≤ diamond (a ⊓ b)

/-- Definitional unfolding of `HeytingModalAlgebra.IsDunn`. -/
theorem isDunn_def (A : Type*) [HeytingModalAlgebra A] :
    IsDunn A = ((∀ a b : A, box (a ⊔ b) ≤ box a ⊔ diamond b) ∧
      (∀ a b : A, box a ⊓ diamond b ≤ diamond (a ⊓ b))) := by
  ext
  exact ⟨fun h ↦ ⟨h.dunn1, h.dunn2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Characterization of `HeytingModalAlgebra.IsDunn`. -/
@[simp, grind =]
theorem isDunn_iff {A : Type*} [HeytingModalAlgebra A] :
    IsDunn A ↔ (∀ a b : A, box (a ⊔ b) ≤ box a ⊔ diamond b) ∧
      (∀ a b : A, box a ⊓ diamond b ≤ diamond (a ⊓ b)) :=
  ⟨fun h ↦ ⟨h.dunn1, h.dunn2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A `HeytingModalAlgebra` satisfies **Fischer Servi's axioms** (`IsFischerServi`) if
`(FS1) : diamond (a ⇨ b) ≤ box a ⇨ diamond b` and `(FS2) : diamond a ⇨ box b ≤ box (a ⇨ b)`. -/
class IsFischerServi (A : Type*) [HeytingModalAlgebra A] : Prop where
  /-- First Fischer Servi axiom: $\Diamond(a \Rightarrow b) \le \Box a \Rightarrow \Diamond b$. -/
  fs1 (a b : A) : diamond (a ⇨ b) ≤ box a ⇨ diamond b
  /-- Second Fischer Servi axiom: $(\Diamond a \Rightarrow \Box b) \le \Box(a \Rightarrow b)$. -/
  fs2 (a b : A) : diamond a ⇨ box b ≤ box (a ⇨ b)

/-- Definitional unfolding of `HeytingModalAlgebra.IsFischerServi`. -/
theorem isFischerServi_def (A : Type*) [HeytingModalAlgebra A] :
    IsFischerServi A = ((∀ a b : A, diamond (a ⇨ b) ≤ box a ⇨ diamond b) ∧
      (∀ a b : A, diamond a ⇨ box b ≤ box (a ⇨ b))) := by
  ext
  exact ⟨fun h ↦ ⟨h.fs1, h.fs2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Characterization of `HeytingModalAlgebra.IsFischerServi`. -/
@[simp, grind =]
theorem isFischerServi_iff {A : Type*} [HeytingModalAlgebra A] :
    IsFischerServi A ↔ (∀ a b : A, diamond (a ⇨ b) ≤ box a ⇨ diamond b) ∧
      (∀ a b : A, diamond a ⇨ box b ≤ box (a ⇨ b)) :=
  ⟨fun h ↦ ⟨h.fs1, h.fs2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

end HeytingModalAlgebra

namespace HeytingModalEquiv

open HeytingModalAlgebra

/-- Every `HeytingModalEquiv` preserves and reflects `IsDunn`. -/
theorem isDunn_iff {A B : Type*} [HeytingModalAlgebra A] [HeytingModalAlgebra B]
    (e : HeytingModalEquiv A B) : IsDunn A ↔ IsDunn B := by
  rw [@HeytingModalAlgebra.isDunn_iff A, @HeytingModalAlgebra.isDunn_iff B]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩⟩
  · have h := (map_le_map_iff e).mpr (h₁ (e.symm a) (e.symm b))
    simpa only [HeytingModalHomClass.map_box, HeytingModalHomClass.map_diamond, map_sup,
      e.apply_symm_apply] using h
  · have h := (map_le_map_iff e).mpr (h₂ (e.symm a) (e.symm b))
    simpa only [HeytingModalHomClass.map_box, HeytingModalHomClass.map_diamond, map_inf,
      e.apply_symm_apply] using h
  · have h := (map_le_map_iff e.symm).mpr (h₁ (e a) (e b))
    simpa only [HeytingModalHomClass.map_box, HeytingModalHomClass.map_diamond, map_sup,
      e.symm_apply_apply] using h
  · have h := (map_le_map_iff e.symm).mpr (h₂ (e a) (e b))
    simpa only [HeytingModalHomClass.map_box, HeytingModalHomClass.map_diamond, map_inf,
      e.symm_apply_apply] using h

/-- Every `HeytingModalEquiv` preserves and reflects `IsFischerServi`. -/
theorem isFischerServi_iff {A B : Type*} [HeytingModalAlgebra A] [HeytingModalAlgebra B]
    (e : HeytingModalEquiv A B) : IsFischerServi A ↔ IsFischerServi B := by
  rw [@HeytingModalAlgebra.isFischerServi_iff A, @HeytingModalAlgebra.isFischerServi_iff B]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩⟩
  · have h := (map_le_map_iff e).mpr (h₁ (e.symm a) (e.symm b))
    simpa only [HeytingModalHomClass.map_box, HeytingModalHomClass.map_diamond, map_himp,
      e.apply_symm_apply] using h
  · have h := (map_le_map_iff e).mpr (h₂ (e.symm a) (e.symm b))
    simpa only [HeytingModalHomClass.map_box, HeytingModalHomClass.map_diamond, map_himp,
      e.apply_symm_apply] using h
  · have h := (map_le_map_iff e.symm).mpr (h₁ (e a) (e b))
    simpa only [HeytingModalHomClass.map_box, HeytingModalHomClass.map_diamond, map_himp,
      e.symm_apply_apply] using h
  · have h := (map_le_map_iff e.symm).mpr (h₂ (e a) (e b))
    simpa only [HeytingModalHomClass.map_box, HeytingModalHomClass.map_diamond, map_himp,
      e.symm_apply_apply] using h

end HeytingModalEquiv

/-! ### Classical normal modal algebras as Heyting modal algebras -/

namespace ModalAlgebra

/-- Every classical normal `ModalAlgebra` is a `HeytingModalAlgebra` with `box := ModalAlgebra.box`
and `diamond := ModalAlgebra.diamond`. -/
@[instance_reducible]
def toHeytingModalAlgebra (A : Type*) [ModalAlgebra A] : HeytingModalAlgebra A where
  box := ModalAlgebra.box
  diamond := ModalAlgebra.diamond
  box_top := ModalAlgebra.box_top
  box_inf := ModalAlgebra.box_inf
  diamond_bot := ModalAlgebra.diamond_bot
  diamond_sup := ModalAlgebra.diamond_sup

/-- Every classical normal `ModalAlgebra` satisfies Dunn's axioms `(D1)` and `(D2)`. -/
theorem isDunn_toHeytingModalAlgebra (A : Type*) [ModalAlgebra A] :
    @HeytingModalAlgebra.IsDunn A (toHeytingModalAlgebra A) :=
  let _ : HeytingModalAlgebra A := toHeytingModalAlgebra A
  { dunn1 := fun a b ↦ by
      change ModalAlgebra.box (a ⊔ b) ≤ ModalAlgebra.box a ⊔ ModalAlgebra.diamond b
      rw [← ModalAlgebra.compl_box_compl, ← himp_eq, le_himp_iff]
      calc
        ModalAlgebra.box (a ⊔ b) ⊓ ModalAlgebra.box bᶜ
            = ModalAlgebra.box ((a ⊔ b) ⊓ bᶜ) := (ModalAlgebra.box_inf _ _).symm
        _ ≤ ModalAlgebra.box a := ModalAlgebra.box_mono (by
            rw [inf_sup_right, inf_compl_eq_bot, sup_bot_eq]
            exact inf_le_left)
    dunn2 := fun a b ↦ by
      change ModalAlgebra.box a ⊓ ModalAlgebra.diamond b ≤ ModalAlgebra.diamond (a ⊓ b)
      rw [ModalAlgebra.diamond_def, ModalAlgebra.diamond_def, ← compl_le_compl_iff_le,
        compl_compl]
      have hrhs : (ModalAlgebra.box a ⊓ (ModalAlgebra.box bᶜ)ᶜ)ᶜ =
          ModalAlgebra.box bᶜ ⊔ (ModalAlgebra.box a)ᶜ := by
        rw [compl_inf, compl_compl, sup_comm]
      rw [hrhs, ← himp_eq, le_himp_iff]
      calc
        ModalAlgebra.box (a ⊓ b)ᶜ ⊓ ModalAlgebra.box a
            = ModalAlgebra.box ((a ⊓ b)ᶜ ⊓ a) := (ModalAlgebra.box_inf _ _).symm
        _ ≤ ModalAlgebra.box bᶜ := ModalAlgebra.box_mono (by
            rw [compl_inf, inf_sup_right, compl_inf_eq_bot, bot_sup_eq]
            exact inf_le_left) }

/-- Every classical normal `ModalAlgebra` satisfies Fischer Servi's axioms `(FS1)` and `(FS2)`. -/
theorem isFischerServi_toHeytingModalAlgebra (A : Type*) [ModalAlgebra A] :
    @HeytingModalAlgebra.IsFischerServi A (toHeytingModalAlgebra A) :=
  let _ : HeytingModalAlgebra A := toHeytingModalAlgebra A
  have hd := isDunn_toHeytingModalAlgebra A
  { fs1 := fun a b ↦ by
      rw [le_himp_iff]
      calc
        HeytingModalAlgebra.diamond (a ⇨ b) ⊓ HeytingModalAlgebra.box a
            = HeytingModalAlgebra.box a ⊓ HeytingModalAlgebra.diamond (a ⇨ b) := inf_comm _ _
        _ ≤ HeytingModalAlgebra.diamond (a ⊓ (a ⇨ b)) := hd.dunn2 a (a ⇨ b)
        _ = HeytingModalAlgebra.diamond (a ⊓ b) := by rw [inf_himp_self]
        _ ≤ HeytingModalAlgebra.diamond b := HeytingModalAlgebra.diamond_mono inf_le_right
    fs2 := fun a b ↦ by
      change (ModalAlgebra.diamond a ⇨ ModalAlgebra.box b) ≤ ModalAlgebra.box (a ⇨ b)
      rw [himp_eq, himp_eq, ModalAlgebra.compl_diamond]
      exact sup_le (ModalAlgebra.box_mono le_sup_left) (ModalAlgebra.box_mono le_sup_right) }

end ModalAlgebra

namespace KripkeFrame.ComplexAlgebra

/-- Every full Kripke complex algebra `ComplexAlgebra R` is canonically a `HeytingModalAlgebra`
via `ModalAlgebra.toHeytingModalAlgebra`. -/
instance instHeytingModalAlgebra {W : Type*} (R : W → W → Prop) :
    HeytingModalAlgebra (ComplexAlgebra R) :=
  ModalAlgebra.toHeytingModalAlgebra (ComplexAlgebra R)

/-- Every full Kripke complex algebra `ComplexAlgebra R` satisfies Dunn's axioms `(D1)` and
`(D2)`. -/
instance instIsDunn {W : Type*} (R : W → W → Prop) :
    HeytingModalAlgebra.IsDunn (ComplexAlgebra R) :=
  ModalAlgebra.isDunn_toHeytingModalAlgebra (ComplexAlgebra R)

/-- Every full Kripke complex algebra `ComplexAlgebra R` satisfies Fischer Servi's axioms `(FS1)`
and `(FS2)`. -/
instance instIsFischerServi {W : Type*} (R : W → W → Prop) :
    HeytingModalAlgebra.IsFischerServi (ComplexAlgebra R) :=
  ModalAlgebra.isFischerServi_toHeytingModalAlgebra (ComplexAlgebra R)

end KripkeFrame.ComplexAlgebra

/-! ### Nontrivial witnesses -/

namespace HeytingModalAlgebra

/-- Positive witness: `Fin 3` admits a non-Boolean `HeytingModalAlgebra` structure. -/
theorem exists_nontrivial_heytingModalAlgebra_not_boolean :
    ∃ (A : Type) (_ : HeytingModalAlgebra A) (_ : Nontrivial A), ∃ a : A, a ⊔ aᶜ ≠ ⊤ :=
  let inst : HeytingModalAlgebra (Fin 3) :=
    { toHeytingAlgebra := inferInstance
      box := id, diamond := id, box_top := rfl, box_inf := fun _ _ ↦ rfl,
      diamond_bot := rfl, diamond_sup := fun _ _ ↦ rfl }
  ⟨Fin 3, inst, inferInstance, 1, by decide⟩

/-- Negative witness: there exists a nontrivial `HeytingModalAlgebra` (even on `Fin 3`) that fails
Dunn's axiom `(D2)` and hence fails `IsDunn`. -/
theorem exists_nontrivial_not_isDunn :
    ∃ (A : Type) (inst : HeytingModalAlgebra A) (_ : Nontrivial A), ¬ @IsDunn A inst := by
  let inst : HeytingModalAlgebra (Fin 3) :=
    { toHeytingAlgebra := inferInstance
      box := fun _ ↦ 2
      diamond := fun x ↦ if x = 0 then 0 else 2
      box_top := rfl
      box_inf := fun _ _ ↦ rfl
      diamond_bot := rfl
      diamond_sup := fun a b ↦ by
        revert a b
        decide }
  refine ⟨Fin 3, inst, inferInstance, fun h ↦ ?_⟩
  have hd := @IsDunn.dunn2 (Fin 3) inst h 0 1
  exact absurd hd (by decide)

end HeytingModalAlgebra
