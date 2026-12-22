module

public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.PrimeIdeal

import Mathlib.Order.PrimeSeparator

/-!
# Normal Modal Algebras, Complex Algebras, and Jónsson–Tarski Representation

This module develops normal unimodal algebras over Boolean algebras, relational Kripke frame
operators and full complex algebras, prime-filter separation on distributive lattices and Boolean
ultrafilter frames, the Jónsson–Tarski representation theorem, canonical frame correspondence, and
nontrivial modal algebra separation witnesses.

## Main declarations

- `ModalAlgebra`, `ModalAlgebra.box`, `ModalAlgebra.diamond`: normal modal algebras and dual
  modalities.
- `ModalHomClass`, `ModalHom`, `ModalEquiv`: bundled modal homomorphisms and modal isomorphisms.
- `KripkeFrame.boxRel`, `KripkeFrame.diamondRel`, `KripkeFrame.ComplexAlgebra`,
  `KripkeFrame.ComplexAlgebra.ofSet`: relational modal operators and full complex algebras.
- `DistribLattice.prime_filter_of_disjoint_filter_ideal`, `ModalAlgebra.PrimeFilter`,
  `ModalAlgebra.ultrafilterRel`: prime-filter separation and canonical ultrafilter frames.
- `ModalAlgebra.stoneModalHom`, `ModalAlgebra.stoneModalHom_injective`: Jónsson–Tarski Stone
  representation.
- `ModalAlgebra.exists_nontrivial_k4_not_t`, `ModalAlgebra.exists_nontrivial_s5`: nontrivial
  $\mathbf{K4} \setminus \mathbf{T}$ and $\mathbf{S5}$ modal algebra witnesses.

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

/-! ### Normal modal algebras and De Morgan duality -/

/-- A normal modal algebra is a Boolean algebra equipped with a unary necessity operator
`box : α → α` preserving the top element and binary meets (`box ⊤ = ⊤` and
`box (a ⊓ b) = box a ⊓ box b`). -/
class ModalAlgebra (α : Type*) extends BooleanAlgebra α where
  /-- The unary necessity operator $\Box : \alpha \to \alpha$. -/
  box : α → α
  /-- Necessity preserves the top element: $\Box \top = \top$. -/
  box_top : box ⊤ = ⊤
  /-- Necessity distributes over binary meets: $\Box(a \sqcap b) = \Box a \sqcap \Box b$. -/
  box_inf (a b : α) : box (a ⊓ b) = box a ⊓ box b

namespace ModalAlgebra

section Basic

variable {α : Type*} [ModalAlgebra α]

attribute [simp, grind =] box_top box_inf

/-- Dual possibility operator $\Diamond a \coloneqq (\Box a^{\mathrm{c}})^{\mathrm{c}}$ on a modal
algebra. -/
def diamond (a : α) : α := (box aᶜ)ᶜ

/-- Definitional unfolding of `ModalAlgebra.diamond`. -/
lemma diamond_def (a : α) : diamond a = (box aᶜ)ᶜ := rfl

/-- De Morgan duality pushing complementation inward past necessity: `(box a)ᶜ = diamond aᶜ`. -/
@[simp, grind =]
lemma compl_box (a : α) : (box a)ᶜ = diamond aᶜ := by rw [diamond_def, compl_compl]

/-- De Morgan duality pushing complementation inward past possibility: `(diamond a)ᶜ = box aᶜ`. -/
@[simp, grind =]
lemma compl_diamond (a : α) : (diamond a)ᶜ = box aᶜ := by rw [diamond_def, compl_compl]

/-- De Morgan recovery of possibility as $\Diamond a = (\Box a^{\mathrm{c}})^{\mathrm{c}}$. -/
@[grind =]
lemma compl_box_compl (a : α) : (box aᶜ)ᶜ = diamond a := rfl

/-- De Morgan recovery of necessity as $\Box a = (\Diamond a^{\mathrm{c}})^{\mathrm{c}}$. -/
@[grind =]
lemma compl_diamond_compl (a : α) : (diamond aᶜ)ᶜ = box a := by simp

/-- Possibility preserves the bottom element: $\Diamond \bot = \bot$. -/
@[simp, grind =]
theorem diamond_bot : diamond (⊥ : α) = ⊥ := by rw [diamond_def, compl_bot, box_top, compl_top]

/-- Possibility distributes over binary joins: $\Diamond(a \sqcup b) = \Diamond a \sqcup
\Diamond b$. -/
@[simp, grind =]
theorem diamond_sup (a b : α) : diamond (a ⊔ b) = diamond a ⊔ diamond b := by
  rw [diamond_def, compl_sup, box_inf, compl_inf, diamond_def, diamond_def]

/-- Necessity $\Box : \alpha \to \alpha$ is monotone on any modal algebra. -/
theorem box_mono : Monotone (box : α → α) := by
  intro a b hab
  have h : box a = box a ⊓ box b := by rw [← box_inf, inf_eq_left.mpr hab]
  exact inf_eq_left.mp h.symm

/-- Congruence monotonicity lemma for `ModalAlgebra.box`. -/
@[gcongr]
lemma box_le_box {a b : α} (h : a ≤ b) : box a ≤ box b := box_mono h

/-- Possibility $\Diamond : \alpha \to \alpha$ is monotone on any modal algebra. -/
theorem diamond_mono : Monotone (diamond : α → α) := by
  intro a b hab
  rw [diamond_def, diamond_def, compl_le_compl_iff_le]
  exact box_mono (compl_le_compl hab)

/-- Congruence monotonicity lemma for `ModalAlgebra.diamond`. -/
@[gcongr]
lemma diamond_le_diamond {a b : α} (h : a ≤ b) : diamond a ≤ diamond b := diamond_mono h

/-- Necessity is superadditive with respect to binary joins: `box a ⊔ box b ≤ box (a ⊔ b)`. -/
lemma le_box_sup (a b : α) : box a ⊔ box b ≤ box (a ⊔ b) :=
  sup_le (box_mono le_sup_left) (box_mono le_sup_right)

/-- Possibility is submultiplicative on meets: `diamond (a ⊓ b) ≤ diamond a ⊓ diamond b`. -/
lemma diamond_inf_le (a b : α) : diamond (a ⊓ b) ≤ diamond a ⊓ diamond b :=
  le_inf (diamond_mono inf_le_left) (diamond_mono inf_le_right)

/-- Internal normality in conjunctive form:
$\Box(a^{\mathrm{c}} \sqcup b) \sqcap \Box a \le \Box b$. -/
theorem box_compl_sup_le (a b : α) : box (aᶜ ⊔ b) ⊓ box a ≤ box b := by
  rw [← box_inf]
  exact box_mono (by simp [inf_sup_right])

/-- Internal normality in implicational form:
$\Box(a \Rightarrow b) \le \Box a \Rightarrow \Box b$. -/
theorem box_himp_le (a b : α) : box (a ⇨ b) ≤ box a ⇨ box b := by
  rw [le_himp_iff, himp_eq, sup_comm]
  exact box_compl_sup_le a b

/-- Contrapositive characterization of `box a ≤ b` in terms of `diamond`. -/
lemma box_le_iff_compl_le_diamond_compl {a b : α} : box a ≤ b ↔ bᶜ ≤ diamond aᶜ := by
  rw [← compl_le_compl_iff_le, compl_box]

/-- Contrapositive characterization of `a ≤ diamond b` in terms of `box`. -/
lemma le_diamond_iff_box_compl_le_compl {a b : α} : a ≤ diamond b ↔ box bᶜ ≤ aᶜ := by
  rw [← compl_le_compl_iff_le, compl_diamond]

/-- Every iterate of `ModalAlgebra.box` fixes `⊤`. -/
@[simp, grind =]
lemma iterate_box_top (n : ℕ) : (box : α → α)^[n] ⊤ = ⊤ := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', ih, box_top]

/-- Every iterate of `ModalAlgebra.diamond` fixes `⊥`. -/
@[simp, grind =]
lemma iterate_diamond_bot (n : ℕ) : (diamond : α → α)^[n] ⊥ = ⊥ := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', ih, diamond_bot]

/-- Every iterate of `ModalAlgebra.box` is monotone. -/
lemma iterate_box_mono (n : ℕ) : Monotone ((box : α → α)^[n]) := box_mono.iterate n

/-- Every iterate of `ModalAlgebra.diamond` is monotone. -/
lemma iterate_diamond_mono (n : ℕ) : Monotone ((diamond : α → α)^[n]) := diamond_mono.iterate n

end Basic

end ModalAlgebra

/-! ### Bundled modal homomorphisms and modal isomorphisms -/

section Morphisms

/-- `ModalHomClass F α β` asserts that `F` is a type of bounded lattice (hence Boolean algebra)
homomorphisms preserving `ModalAlgebra.box`. -/
class ModalHomClass (F α β : Type*) [ModalAlgebra α] [ModalAlgebra β] [FunLike F α β] : Prop
    extends BoundedLatticeHomClass F α β where
  /-- A modal algebra homomorphism commutes with necessity $\Box$. -/
  map_box (f : F) (a : α) : f (ModalAlgebra.box a) = ModalAlgebra.box (f a)

export ModalHomClass (map_box)

attribute [simp, grind =] map_box

/-- Any `ModalHomClass` morphism preserves the dual possibility operator $\Diamond$. -/
@[simp, grind =]
theorem map_diamond {F α β : Type*} [ModalAlgebra α] [ModalAlgebra β] [FunLike F α β]
    [ModalHomClass F α β] (f : F) (a : α) :
    f (ModalAlgebra.diamond a) = ModalAlgebra.diamond (f a) := by
  rw [ModalAlgebra.diamond_def, ModalAlgebra.diamond_def, map_compl, map_box, map_compl]

/-- Bundled modal algebra homomorphisms from `α` to `β`, i.e., bounded lattice (Boolean)
homomorphisms commuting with `ModalAlgebra.box`. -/
structure ModalHom (α β : Type*) [ModalAlgebra α] [ModalAlgebra β]
    extends BoundedLatticeHom α β where
  /-- A modal homomorphism preserves `ModalAlgebra.box`. -/
  map_box' : ∀ a : α, toFun (ModalAlgebra.box a) = ModalAlgebra.box (toFun a)

namespace ModalHom

variable {α β γ δ : Type*} [ModalAlgebra α] [ModalAlgebra β] [ModalAlgebra γ] [ModalAlgebra δ]

/-- `DFunLike` instance for bundled modal homomorphisms. -/
instance instFunLike : FunLike (ModalHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ := g
    congr

/-- `ModalHomClass` instance for bundled modal homomorphisms. -/
instance instModalHomClass : ModalHomClass (ModalHom α β) α β where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'
  map_box f := f.map_box'

/-- The underlying function `f.toFun` of a modal homomorphism equals its coercion `⇑f`. -/
@[simp, grind =] lemma toFun_eq_coe (f : ModalHom α β) : f.toFun = f := rfl

/-- Coercing the underlying bounded lattice homomorphism of `f` agrees with `⇑f`. -/
@[simp, grind =] lemma coe_toBoundedLatticeHom (f : ModalHom α β) : ⇑f.toBoundedLatticeHom = f :=
  rfl

/-- Coercion of `ModalHom.mk f hf` equals `⇑f`. -/
@[simp, grind =] lemma coe_mk (f : BoundedLatticeHom α β) (hf) : ⇑(ModalHom.mk f hf) = f := rfl

/-- Two modal homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : ModalHom α β} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- A bundled modal homomorphism preserves `ModalAlgebra.box`. -/
@[grind =] protected lemma map_box (f : ModalHom α β) (a : α) :
    f (ModalAlgebra.box a) = ModalAlgebra.box (f a) := ModalHomClass.map_box f a

/-- A bundled modal homomorphism preserves `ModalAlgebra.diamond`. -/
@[grind =] protected lemma map_diamond (f : ModalHom α β) (a : α) :
    f (ModalAlgebra.diamond a) = ModalAlgebra.diamond (f a) := _root_.map_diamond f a

/-- A bundled modal homomorphism preserves Boolean complements. -/
@[grind =] protected lemma map_compl (f : ModalHom α β) (a : α) : f aᶜ = (f a)ᶜ :=
  _root_.map_compl f a

/-- A bundled modal homomorphism preserves Heyting implication. -/
@[grind =] protected lemma map_himp (f : ModalHom α β) (a b : α) : f (a ⇨ b) = f a ⇨ f b :=
  HeytingHomClass.map_himp f a b

/-- A bundled modal homomorphism preserves set difference. -/
@[grind =] protected lemma map_sdiff (f : ModalHom α β) (a b : α) : f (a \ b) = f a \ f b :=
  CoheytingHomClass.map_sdiff f a b

variable (α) in
/-- The identity modal homomorphism on a modal algebra `α`. -/
protected def id : ModalHom α α where
  toBoundedLatticeHom := BoundedLatticeHom.id α
  map_box' _ := rfl

/-- Default `Inhabited` instance on endomorphisms `ModalHom α α` via `ModalHom.id α`. -/
instance instInhabited : Inhabited (ModalHom α α) := ⟨ModalHom.id α⟩

/-- Coercion of `ModalHom.id α` is the identity function. -/
@[simp, grind =] lemma coe_id : ⇑(ModalHom.id α) = _root_.id := rfl

/-- Evaluation of `ModalHom.id α` returns its argument unchanged. -/
@[simp, grind =] lemma id_apply (a : α) : ModalHom.id α a = a := rfl

/-- Composition of modal homomorphisms. -/
def comp (g : ModalHom β γ) (f : ModalHom α β) : ModalHom α γ where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_box' a := by simp

/-- Coercion of composed modal homomorphisms is function composition. -/
@[simp, grind =] lemma coe_comp (g : ModalHom β γ) (f : ModalHom α β) : ⇑(g.comp f) = g ∘ f := rfl

/-- Pointwise evaluation of composed modal homomorphisms. -/
@[simp, grind =] lemma comp_apply (g : ModalHom β γ) (f : ModalHom α β) (a : α) :
    g.comp f a = g (f a) := rfl

/-- Composition of modal homomorphisms is associative. -/
@[simp, grind =] lemma comp_assoc (h : ModalHom γ δ) (g : ModalHom β γ) (f : ModalHom α β) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Composing a modal homomorphism on the right with `ModalHom.id` is the identity. -/
@[simp, grind =] lemma comp_id (f : ModalHom α β) : f.comp (ModalHom.id α) = f := rfl

/-- Composing a modal homomorphism on the left with `ModalHom.id` is the identity. -/
@[simp, grind =] lemma id_comp (f : ModalHom α β) : (ModalHom.id β).comp f = f := rfl

end ModalHom

/-- Bundled modal algebra isomorphisms from `α` to `β`, extending order isomorphisms `α ≃o β`
with preservation of `ModalAlgebra.box`. -/
structure ModalEquiv (α β : Type*) [ModalAlgebra α] [ModalAlgebra β] extends α ≃o β where
  /-- A modal isomorphism preserves `ModalAlgebra.box`. -/
  map_box' : ∀ a : α, toFun (ModalAlgebra.box a) = ModalAlgebra.box (toFun a)

namespace ModalEquiv

variable {α β γ : Type*} [ModalAlgebra α] [ModalAlgebra β] [ModalAlgebra γ]

/-- Forgetting `map_box'` from `ModalEquiv α β` to `α ≃o β` is injective. -/
lemma toRelIso_injective : Function.Injective (toRelIso : ModalEquiv α β → (α ≃o β))
  | ⟨e₁, _⟩, ⟨e₂, _⟩, h => by congr

/-- `DFunLike` instance for modal isomorphisms. -/
instance instFunLike : FunLike (ModalEquiv α β) α β where
  coe e := e.toFun
  coe_injective := DFunLike.coe_injective.comp toRelIso_injective

/-- `EquivLike` instance for modal isomorphisms. -/
instance instEquivLike : EquivLike (ModalEquiv α β) α β where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := DFunLike.ext' h

/-- `OrderIsoClass` instance for modal isomorphisms. -/
instance instOrderIsoClass : OrderIsoClass (ModalEquiv α β) α β where
  map_le_map_iff e := e.map_rel_iff'

/-- `ModalHomClass` instance for modal isomorphisms. -/
instance instModalHomClass : ModalHomClass (ModalEquiv α β) α β where
  map_sup := map_sup
  map_inf := map_inf
  map_top := map_top
  map_bot := map_bot
  map_box e := e.map_box'

/-- Coercing the underlying order isomorphism of `e : ModalEquiv α β` agrees with `⇑e`. -/
@[simp, grind =] lemma coe_toRelIso (e : ModalEquiv α β) : ⇑e.toRelIso = e := rfl

/-- Coercion of `ModalEquiv.mk e he` equals `⇑e`. -/
@[simp, grind =] lemma coe_mk (e : α ≃o β) (he) : ⇑(ModalEquiv.mk e he) = e := rfl

/-- Two modal isomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : ModalEquiv α β} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Reinterpret a modal isomorphism as a bundled `ModalHom`. -/
def toModalHom (e : ModalEquiv α β) : ModalHom α β where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_box' := map_box e

/-- Coercion of `e.toModalHom` agrees with `⇑e`. -/
@[simp, grind =] lemma coe_toModalHom (e : ModalEquiv α β) : ⇑e.toModalHom = e := rfl

/-- Pointwise evaluation of `e.toModalHom` agrees with `e`. -/
@[simp, grind =] lemma toModalHom_apply (e : ModalEquiv α β) (a : α) : e.toModalHom a = e a := rfl

variable (α) in
/-- The identity modal isomorphism on a modal algebra `α`. -/
protected def refl : ModalEquiv α α where
  toRelIso := OrderIso.refl α
  map_box' _ := rfl

/-- Coercion of `ModalEquiv.refl α` is the identity function. -/
@[simp, grind =] lemma coe_refl : ⇑(ModalEquiv.refl α) = _root_.id := rfl

/-- Evaluation of `ModalEquiv.refl α` returns its argument unchanged. -/
@[simp, grind =] lemma refl_apply (a : α) : ModalEquiv.refl α a = a := rfl

/-- Inverse of a modal isomorphism. -/
protected def symm (e : ModalEquiv α β) : ModalEquiv β α where
  toRelIso := e.toRelIso.symm
  map_box' b := e.toRelIso.injective <| by
    change e.toFun (e.invFun (ModalAlgebra.box b)) = e.toFun (ModalAlgebra.box (e.invFun b))
    rw [e.map_box', e.right_inv, e.right_inv]

/-- Coercion of `e.toRelIso.symm` equals `⇑e.symm`. -/
@[simp, grind =] lemma coe_toRelIso_symm (e : ModalEquiv α β) : ⇑e.toRelIso.symm = e.symm := rfl

/-- Left inverse law `e.symm (e a) = a` for a modal isomorphism. -/
@[simp, grind =] lemma symm_apply_apply (e : ModalEquiv α β) (a : α) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a

/-- Right inverse law `e (e.symm b) = b` for a modal isomorphism. -/
@[simp, grind =] lemma apply_symm_apply (e : ModalEquiv α β) (b : β) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b

/-- Involution law `e.symm.symm = e` for modal isomorphism inversion. -/
@[simp, grind =] lemma symm_symm (e : ModalEquiv α β) : e.symm.symm = e := rfl

/-- The inverse of `ModalEquiv.refl α` is itself. -/
@[simp, grind =] lemma symm_refl : (ModalEquiv.refl α).symm = ModalEquiv.refl α := rfl

/-- Composition of modal isomorphisms. -/
protected def trans (e₁ : ModalEquiv α β) (e₂ : ModalEquiv β γ) : ModalEquiv α γ where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_box' a := by
    change e₂ (e₁ (ModalAlgebra.box a)) = ModalAlgebra.box (e₂ (e₁ a))
    rw [map_box, map_box]

/-- Coercion of composed modal isomorphisms is function composition. -/
@[simp, grind =] lemma coe_trans (e₁ : ModalEquiv α β) (e₂ : ModalEquiv β γ) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Pointwise evaluation of composed modal isomorphisms. -/
@[simp, grind =] lemma trans_apply (e₁ : ModalEquiv α β) (e₂ : ModalEquiv β γ) (a : α) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- Left identity law for modal isomorphism composition. -/
@[simp, grind =] lemma refl_trans (e : ModalEquiv α β) : (ModalEquiv.refl α).trans e = e := rfl

/-- Right identity law for modal isomorphism composition. -/
@[simp, grind =] lemma trans_refl (e : ModalEquiv α β) : e.trans (ModalEquiv.refl β) = e := rfl

/-- Pointwise evaluation of the inverse of a composed modal isomorphism. -/
@[simp, grind =] lemma symm_trans_apply (e₁ : ModalEquiv α β) (e₂ : ModalEquiv β γ) (c : γ) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

/-- Any bijective modal homomorphism upgrades to a modal isomorphism. -/
noncomputable def ofBijective (f : ModalHom α β) (hf : Function.Bijective f) : ModalEquiv α β where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {a b} := by
    change f a ≤ f b ↔ a ≤ b
    rw [← inf_eq_left, ← inf_eq_left (a := a), ← map_inf, hf.injective.eq_iff]
  map_box' := f.map_box

/-- Coercion of `ModalEquiv.ofBijective f hf` equals `⇑f`. -/
@[simp, grind =] lemma coe_ofBijective (f : ModalHom α β) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

/-- Pointwise evaluation of `ModalEquiv.ofBijective f hf` equals `f`. -/
lemma ofBijective_apply (f : ModalHom α β) (hf : Function.Bijective f) (a : α) :
    ofBijective f hf a = f a := rfl

end ModalEquiv

end Morphisms

/-! ### Kripke frame modalities and full complex algebras -/

namespace KripkeFrame

section Operators

variable {W : Type*}

/-- Relational necessity operator $\Box_R(X) = \{w \in W \mid \forall v,\, R\, w\, v \to v \in X\}$
associated with an accessibility relation $R$ on $W$. -/
def boxRel (R : W → W → Prop) (X : Set W) : Set W := {w | ∀ v, R w v → v ∈ X}

/-- Definitional unfolding of `KripkeFrame.boxRel`. -/
lemma boxRel_def (R : W → W → Prop) (X : Set W) : boxRel R X = {w | ∀ v, R w v → v ∈ X} := rfl

/-- Relational possibility operator $\Diamond_R(X) = \{w \in W \mid \exists v \in X,\, R\, w\, v\}$
associated with an accessibility relation $R$ on $W$. -/
def diamondRel (R : W → W → Prop) (X : Set W) : Set W := {w | ∃ v ∈ X, R w v}

/-- Definitional unfolding of `KripkeFrame.diamondRel`. -/
lemma diamondRel_def (R : W → W → Prop) (X : Set W) : diamondRel R X = {w | ∃ v ∈ X, R w v} := rfl

/-- Membership characterization for `KripkeFrame.boxRel R X`. -/
@[simp, grind =] lemma mem_boxRel_iff {R : W → W → Prop} {X : Set W} {w : W} :
    w ∈ boxRel R X ↔ ∀ v, R w v → v ∈ X := Iff.rfl

/-- Membership characterization for `KripkeFrame.diamondRel R X`. -/
@[simp, grind =] lemma mem_diamondRel_iff {R : W → W → Prop} {X : Set W} {w : W} :
    w ∈ diamondRel R X ↔ ∃ v ∈ X, R w v := Iff.rfl

/-- Relational necessity fixes `Set.univ`. -/
@[simp, grind =] lemma boxRel_univ (R : W → W → Prop) : boxRel R Set.univ = Set.univ := by
  ext w; simp

/-- Relational necessity distributes over binary intersections. -/
@[simp, grind =] lemma boxRel_inter (R : W → W → Prop) (X Y : Set W) :
    boxRel R (X ∩ Y) = boxRel R X ∩ boxRel R Y := by
  ext w; simp [forall_and]

/-- Relational necessity distributes over arbitrary indexed intersections. -/
@[simp, grind =] lemma boxRel_iInter {ι : Sort*} (R : W → W → Prop) (f : ι → Set W) :
    boxRel R (⋂ i, f i) = ⋂ i, boxRel R (f i) := by
  ext w; simp only [mem_boxRel_iff, Set.mem_iInter]
  exact ⟨fun h i v hwv ↦ h v hwv i, fun h v hwv i ↦ h i v hwv⟩

/-- De Morgan duality recovering `diamondRel R` from `boxRel R`. -/
@[simp, grind =] lemma compl_boxRel_compl (R : W → W → Prop) (X : Set W) :
    (boxRel R Xᶜ)ᶜ = diamondRel R X := by
  ext w; simp [and_comm]

/-- De Morgan duality recovering `boxRel R` from `diamondRel R`. -/
@[simp, grind =] lemma compl_diamondRel_compl (R : W → W → Prop) (X : Set W) :
    (diamondRel R Xᶜ)ᶜ = boxRel R X := by
  ext w
  simp only [Set.mem_compl_iff, mem_diamondRel_iff, not_exists, not_and, mem_boxRel_iff]
  exact ⟨fun h v hwv ↦ Classical.not_not.mp (fun hv ↦ h v hv hwv), fun h v hv hwv ↦ hv (h v hwv)⟩

/-- Complement of `boxRel R X` equals `diamondRel R Xᶜ`. -/
lemma compl_boxRel (R : W → W → Prop) (X : Set W) : (boxRel R X)ᶜ = diamondRel R Xᶜ := by
  rw [← compl_boxRel_compl, compl_compl]

/-- Complement of `diamondRel R X` equals `boxRel R Xᶜ`. -/
lemma compl_diamondRel (R : W → W → Prop) (X : Set W) : (diamondRel R X)ᶜ = boxRel R Xᶜ := by
  rw [← compl_diamondRel_compl, compl_compl]

/-- Relational possibility fixes the empty set. -/
@[simp, grind =] lemma diamondRel_empty (R : W → W → Prop) : diamondRel R ∅ = ∅ := by
  ext w; simp

/-- Relational possibility distributes over binary unions. -/
@[simp, grind =] lemma diamondRel_union (R : W → W → Prop) (X Y : Set W) :
    diamondRel R (X ∪ Y) = diamondRel R X ∪ diamondRel R Y := by
  ext w; simp only [mem_diamondRel_iff, Set.mem_union]; aesop

/-- Relational possibility distributes over arbitrary indexed unions. -/
@[simp, grind =] lemma diamondRel_iUnion {ι : Sort*} (R : W → W → Prop) (f : ι → Set W) :
    diamondRel R (⋃ i, f i) = ⋃ i, diamondRel R (f i) := by
  ext w; simp only [mem_diamondRel_iff, Set.mem_iUnion]; aesop

/-- `KripkeFrame.boxRel R` is monotone with respect to set inclusion. -/
theorem boxRel_mono {R : W → W → Prop} : Monotone (boxRel R) :=
  fun _ _ hXY _ hw v hwv ↦ hXY (hw v hwv)

/-- Congruence monotonicity lemma for `KripkeFrame.boxRel`. -/
@[gcongr] lemma boxRel_subset_boxRel {R : W → W → Prop} {X Y : Set W} (h : X ⊆ Y) :
    boxRel R X ⊆ boxRel R Y := boxRel_mono h

/-- `KripkeFrame.diamondRel R` is monotone with respect to set inclusion. -/
theorem diamondRel_mono {R : W → W → Prop} : Monotone (diamondRel R) :=
  fun _ _ hXY _ ⟨v, hv, hwv⟩ ↦ ⟨v, hXY hv, hwv⟩

/-- Congruence monotonicity lemma for `KripkeFrame.diamondRel`. -/
@[gcongr] lemma diamondRel_subset_diamondRel {R : W → W → Prop} {X Y : Set W} (h : X ⊆ Y) :
    diamondRel R X ⊆ diamondRel R Y := diamondRel_mono h

end Operators

/-! ### Full complex algebra of a Kripke frame -/

/-- The full complex algebra $(\mathcal{P}(W), \Box_R)$ of a Kripke frame $(W, R)$, defined as a
type synonym of `Set W` carrying the Boolean algebra of subsets and necessity `boxRel R`. -/
def ComplexAlgebra {W : Type*} : (W → W → Prop) → Type _ := fun _ ↦ Set W

namespace ComplexAlgebra

variable {W : Type*}

/-- Canonical equivalence identifying `Set W` with `ComplexAlgebra R`. -/
def ofSet {R : W → W → Prop} : Set W ≃ ComplexAlgebra R := Equiv.refl (Set W)

/-- Power-set `BooleanAlgebra` structure on `ComplexAlgebra R`. -/
instance instBooleanAlgebra (R : W → W → Prop) : BooleanAlgebra (ComplexAlgebra R) :=
  inferInstanceAs (BooleanAlgebra (Set W))

/-- World membership on `ComplexAlgebra R` inherited from `Set W`. -/
instance instMembership (R : W → W → Prop) : Membership W (ComplexAlgebra R) :=
  inferInstanceAs (Membership W (Set W))

/-- `ComplexAlgebra R` is nontrivial whenever the set of worlds `W` is nonempty. -/
instance instNontrivial [Nonempty W] (R : W → W → Prop) : Nontrivial (ComplexAlgebra R) :=
  inferInstanceAs (Nontrivial (Set W))

/-- Normal modal algebra structure on `ComplexAlgebra R` with $\Box = \Box_R$. -/
instance instModalAlgebra (R : W → W → Prop) : ModalAlgebra (ComplexAlgebra R) where
  box X := ofSet (boxRel R (ofSet.symm X))
  box_top := boxRel_univ R
  box_inf X Y := boxRel_inter R X Y

section API

variable {R : W → W → Prop}

/-- Two elements of `ComplexAlgebra R` coincide iff they contain the same worlds. -/
@[ext] theorem ext {X Y : ComplexAlgebra R} (h : ∀ w, w ∈ X ↔ w ∈ Y) : X = Y := Set.ext h

/-- Membership in `ofSet X` coincides with membership in `X`. -/
@[simp, grind =] lemma mem_ofSet_iff {X : Set W} {w : W} : w ∈ ofSet (R := R) X ↔ w ∈ X := Iff.rfl

/-- Membership in `ofSet.symm X` coincides with membership in `X`. -/
@[simp, grind =] lemma mem_ofSet_symm_iff {X : ComplexAlgebra R} {w : W} :
    w ∈ ofSet.symm X ↔ w ∈ X := Iff.rfl

/-- Every world belongs to the top element of `ComplexAlgebra R`. -/
@[simp] lemma mem_top_iff {w : W} : w ∈ (⊤ : ComplexAlgebra R) ↔ True := Iff.rfl

/-- No world belongs to the bottom element of `ComplexAlgebra R`. -/
@[simp] lemma mem_bot_iff {w : W} : w ∈ (⊥ : ComplexAlgebra R) ↔ False := Iff.rfl

/-- Membership in a complement in `ComplexAlgebra R` is non-membership. -/
@[simp, grind =] lemma mem_compl_iff {X : ComplexAlgebra R} {w : W} : w ∈ Xᶜ ↔ w ∉ X := Iff.rfl

/-- Membership in a binary join in `ComplexAlgebra R` is disjunction of memberships. -/
@[simp, grind =] lemma mem_sup_iff {X Y : ComplexAlgebra R} {w : W} :
    w ∈ X ⊔ Y ↔ w ∈ X ∨ w ∈ Y := Iff.rfl

/-- Membership in a binary meet in `ComplexAlgebra R` is conjunction of memberships. -/
@[simp, grind =] lemma mem_inf_iff {X Y : ComplexAlgebra R} {w : W} :
    w ∈ X ⊓ Y ↔ w ∈ X ∧ w ∈ Y := Iff.rfl

/-- Membership in a Heyting implication in `ComplexAlgebra R` is material implication. -/
@[simp, grind =] lemma mem_himp_iff {X Y : ComplexAlgebra R} {w : W} :
    w ∈ X ⇨ Y ↔ (w ∈ X → w ∈ Y) := Set.mem_himp_iff

/-- Membership in a set difference in `ComplexAlgebra R`. -/
@[simp, grind =] lemma mem_sdiff_iff {X Y : ComplexAlgebra R} {w : W} :
    w ∈ X \ Y ↔ w ∈ X ∧ w ∉ Y := Iff.rfl

/-- Order characterization on `ComplexAlgebra R` as pointwise membership inclusion. -/
lemma le_iff_subset {X Y : ComplexAlgebra R} : X ≤ Y ↔ ∀ w, w ∈ X → w ∈ Y := Iff.rfl

/-- `ofSet` sends `Set.univ` to `⊤`. -/
@[simp, grind =] lemma ofSet_top : ofSet (R := R) Set.univ = ⊤ := rfl

/-- `ofSet` sends `∅` to `⊥`. -/
@[simp, grind =] lemma ofSet_bot : ofSet (R := R) ∅ = ⊥ := rfl

/-- `ofSet` commutes with complementation. -/
@[simp, grind =] lemma ofSet_compl (X : Set W) : ofSet (R := R) Xᶜ = (ofSet X)ᶜ := rfl

/-- `ofSet` maps set union to lattice join. -/
@[simp, grind =] lemma ofSet_union (X Y : Set W) :
    ofSet (R := R) (X ∪ Y) = ofSet X ⊔ ofSet Y := rfl

/-- `ofSet` maps set intersection to lattice meet. -/
@[simp, grind =] lemma ofSet_inter (X Y : Set W) :
    ofSet (R := R) (X ∩ Y) = ofSet X ⊓ ofSet Y := rfl

/-- `ofSet` preserves and reflects the inclusion order. -/
@[simp, grind =] lemma ofSet_le_ofSet {X Y : Set W} : ofSet (R := R) X ≤ ofSet Y ↔ X ⊆ Y := Iff.rfl

/-- `ofSet.symm` sends `⊤` to `Set.univ`. -/
@[simp] lemma ofSet_symm_top : ofSet.symm (⊤ : ComplexAlgebra R) = Set.univ := rfl

/-- `ofSet.symm` sends `⊥` to `∅`. -/
@[simp] lemma ofSet_symm_bot : ofSet.symm (⊥ : ComplexAlgebra R) = ∅ := rfl

/-- `ofSet.symm` commutes with complementation. -/
@[simp, grind =] lemma ofSet_symm_compl (X : ComplexAlgebra R) :
    ofSet.symm Xᶜ = (ofSet.symm X)ᶜ := rfl

/-- `ofSet.symm` maps lattice join to set union. -/
@[simp, grind =] lemma ofSet_symm_sup (X Y : ComplexAlgebra R) :
    ofSet.symm (X ⊔ Y) = ofSet.symm X ∪ ofSet.symm Y := rfl

/-- `ofSet.symm` maps lattice meet to set intersection. -/
@[simp, grind =] lemma ofSet_symm_inf (X Y : ComplexAlgebra R) :
    ofSet.symm (X ⊓ Y) = ofSet.symm X ∩ ofSet.symm Y := rfl

/-- `ofSet.symm` preserves and reflects the inclusion order. -/
@[simp, grind =] lemma ofSet_symm_le_ofSet_symm {X Y : ComplexAlgebra R} :
    ofSet.symm X ⊆ ofSet.symm Y ↔ X ≤ Y := Iff.rfl

/-- Necessity on `ComplexAlgebra R` acts on sets as `boxRel R`. -/
@[simp, grind =] lemma box_ofSet (X : Set W) :
    ModalAlgebra.box (ofSet (R := R) X) = ofSet (boxRel R X) := rfl

/-- Applying `ofSet.symm` to `ModalAlgebra.box X` yields `boxRel R (ofSet.symm X)`. -/
@[simp, grind =] lemma ofSet_symm_box (X : ComplexAlgebra R) :
    ofSet.symm (ModalAlgebra.box X) = boxRel R (ofSet.symm X) := rfl

/-- Dual possibility on `ComplexAlgebra R` coincides with the relational operator `diamondRel R`. -/
@[simp, grind =] theorem diamond_ofSet (X : Set W) :
    ModalAlgebra.diamond (ofSet (R := R) X) = ofSet (diamondRel R X) := by
  rw [ModalAlgebra.diamond_def, ← ofSet_compl, box_ofSet, ← ofSet_compl, compl_boxRel_compl]

/-- Applying `ofSet.symm` to `ModalAlgebra.diamond X` yields `diamondRel R (ofSet.symm X)`. -/
@[simp, grind =] theorem ofSet_symm_diamond (X : ComplexAlgebra R) :
    ofSet.symm (ModalAlgebra.diamond X) = diamondRel R (ofSet.symm X) := by
  simpa using congrArg ofSet.symm (diamond_ofSet (R := R) (ofSet.symm X))

/-- Membership characterization for `ModalAlgebra.box` in `ComplexAlgebra R`. -/
@[simp, grind =] lemma mem_box_iff {X : ComplexAlgebra R} {w : W} :
    w ∈ ModalAlgebra.box X ↔ ∀ v, R w v → v ∈ X := Iff.rfl

/-- Membership characterization for `ModalAlgebra.diamond` in `ComplexAlgebra R`. -/
@[simp, grind =] lemma mem_diamond_iff {X : ComplexAlgebra R} {w : W} :
    w ∈ ModalAlgebra.diamond X ↔ ∃ v ∈ X, R w v := by
  rw [← mem_ofSet_symm_iff, ofSet_symm_diamond, mem_diamondRel_iff]; rfl

end API

end ComplexAlgebra

/-! ### Complex-algebra frame correspondence -/

section Correspondence

variable {W : Type*} {R : W → W → Prop}

/-- A relation $R$ on $W$ is reflexive iff $\Box_R(X) \subseteq X$ for all $X \subseteq W$. -/
theorem refl_iff_forall_boxRel_subset :
    (∀ w, R w w) ↔ ∀ X : Set W, boxRel R X ⊆ X :=
  ⟨fun hrefl _ w hw ↦ hw w (hrefl w), fun h w ↦ h {v | R w v} (fun _ hwv ↦ hwv)⟩

/-- Typeclass `Std.Refl R` characterization via $\Box_R(X) \subseteq X$. -/
theorem stdRefl_iff_forall_boxRel_subset :
    Std.Refl R ↔ ∀ X : Set W, boxRel R X ⊆ X :=
  ⟨fun h ↦ refl_iff_forall_boxRel_subset.mp h.refl, fun h ↦ ⟨refl_iff_forall_boxRel_subset.mpr h⟩⟩

/-- A relation $R$ on $W$ is transitive iff $\Box_R(X) \subseteq \Box_R(\Box_R(X))$ for all
$X \subseteq W$. -/
theorem trans_iff_forall_boxRel_subset_boxRel :
    (∀ w u v, R w u → R u v → R w v) ↔ ∀ X : Set W, boxRel R X ⊆ boxRel R (boxRel R X) :=
  ⟨fun htrans _ w hw u hwu v huv ↦ hw v (htrans w u v hwu huv),
    fun h w u v hwu huv ↦ h {z | R w z} (fun _ hwz ↦ hwz) u hwu v huv⟩

/-- Typeclass `IsTrans W R` characterization via $\Box_R(X) \subseteq \Box_R(\Box_R(X))$. -/
theorem isTrans_iff_forall_boxRel_subset_boxRel :
    IsTrans W R ↔ ∀ X : Set W, boxRel R X ⊆ boxRel R (boxRel R X) :=
  ⟨fun h ↦ trans_iff_forall_boxRel_subset_boxRel.mp h.trans,
    fun h ↦ ⟨trans_iff_forall_boxRel_subset_boxRel.mpr h⟩⟩

/-- A relation $R$ on $W$ is symmetric iff $X \subseteq \Box_R(\Diamond_R(X))$ for all
$X \subseteq W$. -/
theorem symm_iff_forall_subset_boxRel_diamondRel :
    (∀ w v, R w v → R v w) ↔ ∀ X : Set W, X ⊆ boxRel R (diamondRel R X) :=
  ⟨fun hsymm _ w hw v hwv ↦ ⟨w, hw, hsymm w v hwv⟩,
    fun h w v hwv ↦ by
      obtain ⟨u, rfl, hvw⟩ := h {w} rfl v hwv
      exact hvw⟩

/-- Typeclass `Std.Symm R` characterization via $X \subseteq \Box_R(\Diamond_R(X))$. -/
theorem stdSymm_iff_forall_subset_boxRel_diamondRel :
    Std.Symm R ↔ ∀ X : Set W, X ⊆ boxRel R (diamondRel R X) :=
  ⟨fun h ↦ symm_iff_forall_subset_boxRel_diamondRel.mp (fun _ _ ↦ h.symm _ _),
    fun h ↦ ⟨symm_iff_forall_subset_boxRel_diamondRel.mpr h⟩⟩

/-- A relation $R$ on $W$ is serial ($\forall w,\, \exists v,\, R\, w\, v$) iff
$\Box_R(X) \subseteq \Diamond_R(X)$ for all $X \subseteq W$. -/
theorem serial_iff_forall_boxRel_subset_diamondRel :
    (∀ w, ∃ v, R w v) ↔ ∀ X : Set W, boxRel R X ⊆ diamondRel R X :=
  ⟨fun hser _ w hw ↦ by
      obtain ⟨v, hwv⟩ := hser w
      exact ⟨v, hw v hwv, hwv⟩,
    fun h w ↦ by
      obtain ⟨v, -, hwv⟩ := h Set.univ (fun _ _ ↦ trivial)
      exact ⟨v, hwv⟩⟩

end Correspondence

end KripkeFrame

/-! ### Prime-filter separation and Boolean ultrafilter properties -/

/-- Prime filter separation in a distributive lattice: if an order filter `F` and an order ideal `I`
are disjoint, there exists a prime order filter `P` containing `F` and disjoint from `I`. -/
theorem DistribLattice.prime_filter_of_disjoint_filter_ideal {L : Type*} [DistribLattice L]
    {F : Order.PFilter L} {I : Order.Ideal L} (hFI : Disjoint (F : Set L) (I : Set L)) :
    ∃ P : Order.PFilter L, P.IsPrime ∧ F ≤ P ∧ Disjoint (P : Set L) (I : Set L) := by
  obtain ⟨J, hJprime, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hFI
  let pair := hJprime.toPrimePair
  refine ⟨pair.F, pair.F_isPrime, ?_, ?_⟩
  · intro x hx
    rw [← SetLike.mem_coe, ← pair.compl_I_eq_F, Set.mem_compl_iff]
    exact Set.disjoint_left.mp hFJ hx
  · exact pair.disjoint.symm.mono_right hIJ

namespace Order.PFilter

/-- No prime order filter on a preordered type with bottom contains `⊥`. -/
@[simp]
theorem bot_notMem {α : Type*} [Preorder α] [OrderBot α] (P : Order.PFilter α) [hP : P.IsPrime] :
    ⊥ ∉ P := by
  let pair := hP.toPrimePair
  have hbot : (⊥ : α) ∈ pair.I := Order.Ideal.bot_mem pair.I
  rw [← SetLike.mem_coe, ← pair.compl_F_eq_I, Set.mem_compl_iff] at hbot
  exact hbot

/-- In a join-semilattice, a prime filter contains `a ⊔ b` iff it contains `a` or `b`. -/
@[simp, grind =]
theorem sup_mem_iff {α : Type*} [SemilatticeSup α] {P : Order.PFilter α} [hP : P.IsPrime]
    {a b : α} : a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P := by
  refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (P.mem_of_le le_sup_left) (P.mem_of_le le_sup_right)⟩
  by_contra hcon
  push Not at hcon
  let pair := hP.toPrimePair
  have haI : a ∈ pair.I := by rw [← SetLike.mem_coe, ← pair.compl_F_eq_I]; exact hcon.1
  have hbI : b ∈ pair.I := by rw [← SetLike.mem_coe, ← pair.compl_F_eq_I]; exact hcon.2
  have habI : a ⊔ b ∈ pair.I := pair.I.sup_mem haI hbI
  rw [← SetLike.mem_coe, ← pair.compl_F_eq_I, Set.mem_compl_iff, SetLike.mem_coe] at habI
  exact habI hab

/-- Prime filter separation of distinct order elements in a distributive lattice: whenever
`¬ a ≤ b`, some prime filter contains `a` and omits `b`. -/
theorem exists_isPrime_mem_notMem_of_not_le {α : Type*} [DistribLattice α] {a b : α}
    (hab : ¬ a ≤ b) : ∃ P : Order.PFilter α, P.IsPrime ∧ a ∈ P ∧ b ∉ P := by
  have hdisj : Disjoint (principal a : Set α) (Order.Ideal.principal b : Set α) := by
    rw [Set.disjoint_left]
    exact fun _ hxa hxb ↦ hab ((mem_principal.mp hxa).trans (Order.Ideal.mem_principal.mp hxb))
  obtain ⟨P, hP, haP, hPb⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  exact ⟨P, hP, principal_le_iff.mp haP, Set.disjoint_right.mp hPb Order.Ideal.mem_principal_self⟩

/-- Every prime filter on a Boolean algebra is an ultrafilter: for each `a`, either `a ∈ P` or
`aᶜ ∈ P`. -/
theorem mem_or_compl_mem {α : Type*} [BooleanAlgebra α] (P : Order.PFilter α) [P.IsPrime]
    (a : α) : a ∈ P ∨ aᶜ ∈ P := by
  rw [← sup_mem_iff, sup_compl_eq_top]
  exact P.top_mem

/-- Boolean ultrafilter negation law: `aᶜ ∈ P ↔ a ∉ P`. -/
@[simp, grind =]
theorem compl_mem_iff_notMem {α : Type*} [BooleanAlgebra α] {P : Order.PFilter α} [P.IsPrime]
    {a : α} : aᶜ ∈ P ↔ a ∉ P := by
  refine ⟨fun hac ha ↦ ?_, (mem_or_compl_mem P a).resolve_left⟩
  have hbot : a ⊓ aᶜ ∈ P := P.inf_mem ha hac
  rw [inf_compl_eq_bot] at hbot
  exact P.bot_notMem hbot

/-- Boolean ultrafilter implication law: `a ⇨ b ∈ P ↔ (a ∈ P → b ∈ P)`. -/
@[simp, grind =]
theorem himp_mem_iff {α : Type*} [BooleanAlgebra α] {P : Order.PFilter α} [P.IsPrime]
    {a b : α} : a ⇨ b ∈ P ↔ (a ∈ P → b ∈ P) := by
  classical
  rw [himp_eq, sup_mem_iff, compl_mem_iff_notMem, or_comm, ← imp_iff_not_or]

end Order.PFilter

/-! ### Canonical ultrafilter frame and Jónsson–Tarski representation -/

namespace ModalAlgebra

/-- The type of prime order filters on a preorder `α` (Boolean ultrafilters when `α` is a Boolean
algebra). -/
abbrev PrimeFilter (α : Type*) [Preorder α] := {P : Order.PFilter α // P.IsPrime}

/-- Automatic `Order.PFilter.IsPrime` instance for the underlying filter of `P : PrimeFilter α`. -/
instance instIsPrimeCoe {α : Type*} [Preorder α] (P : PrimeFilter α) : P.val.IsPrime := P.property

section Representation

variable {α : Type*} [ModalAlgebra α]

/-- Canonical accessibility relation on `PrimeFilter α`: `ultrafilterRel P Q` holds iff
`box a ∈ P.1 → a ∈ Q.1` for every `a : α`. -/
def ultrafilterRel (P Q : PrimeFilter α) : Prop := ∀ a : α, box a ∈ P.val → a ∈ Q.val

/-- Definitional unfolding of `ModalAlgebra.ultrafilterRel`. -/
lemma ultrafilterRel_def (P Q : PrimeFilter α) :
    ultrafilterRel P Q = ∀ a : α, box a ∈ P.val → a ∈ Q.val := rfl

/-- Characterization of the canonical accessibility relation `ultrafilterRel P Q`. -/
@[simp, grind =]
lemma ultrafilterRel_iff {P Q : PrimeFilter α} :
    ultrafilterRel P Q ↔ ∀ a : α, box a ∈ P.val → a ∈ Q.val := Iff.rfl

/-- Upward-closed filter generated by `{b : α | box b ∈ P}` in a modal algebra. -/
private def boxPreimageFilter (P : Order.PFilter α) : Order.PFilter α :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {c : α | ∃ b : α, box b ∈ P ∧ b ≤ c})
      ⟨⊤, ⊤, by rw [box_top]; exact P.top_mem, le_rfl⟩
      (fun x ⟨b₁, hb₁, hbx⟩ y ⟨b₂, hb₂, hby⟩ ↦
        ⟨x ⊓ y, ⟨b₁ ⊓ b₂, by rw [box_inf]; exact P.inf_mem hb₁ hb₂, inf_le_inf hbx hby⟩,
          inf_le_left, inf_le_right⟩)
      (fun hxy ⟨b, hb, hbx⟩ ↦ ⟨b, hb, hbx.trans hxy⟩)

private lemma mem_boxPreimageFilter_iff {P : Order.PFilter α} {c : α} :
    c ∈ boxPreimageFilter P ↔ ∃ b : α, box b ∈ P ∧ b ≤ c := Iff.rfl

/-- Jónsson–Tarski successor existence: if `box a ∉ P.1`, there exists an accessible prime filter
`Q` with `ultrafilterRel P Q` and `a ∉ Q.1`. -/
theorem exists_ultrafilterRel_notMem_of_box_notMem {P : PrimeFilter α} {a : α}
    (ha : box a ∉ P.val) : ∃ Q : PrimeFilter α, ultrafilterRel P Q ∧ a ∉ Q.val := by
  have hdisj :
      Disjoint (boxPreimageFilter P.val : Set α) (Order.Ideal.principal a : Set α) := by
    rw [Set.disjoint_left]
    intro c hc hca
    obtain ⟨b, hbP, hbc⟩ := mem_boxPreimageFilter_iff.mp hc
    exact ha (P.val.mem_of_le (box_mono (hbc.trans (Order.Ideal.mem_principal.mp hca))) hbP)
  obtain ⟨Q₀, hQ₀, hle, hQdisj⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  refine ⟨⟨Q₀, hQ₀⟩, fun b hbP ↦ hle (mem_boxPreimageFilter_iff.mpr ⟨b, hbP, le_rfl⟩), ?_⟩
  exact Set.disjoint_right.mp hQdisj Order.Ideal.mem_principal_self

/-- Fundamental Jónsson–Tarski characterization of `box a ∈ P.1` over accessible ultrafilters. -/
theorem box_mem_iff_forall_ultrafilterRel {P : PrimeFilter α} {a : α} :
    box a ∈ P.val ↔ ∀ Q : PrimeFilter α, ultrafilterRel P Q → a ∈ Q.val := by
  refine ⟨fun ha Q hPQ ↦ hPQ a ha, fun h ↦ ?_⟩
  by_contra ha
  obtain ⟨Q, hPQ, haQ⟩ := exists_ultrafilterRel_notMem_of_box_notMem ha
  exact haQ (h Q hPQ)

/-- Dual Jónsson–Tarski characterization of `diamond a ∈ P.1` over accessible ultrafilters. -/
theorem diamond_mem_iff_exists_ultrafilterRel {P : PrimeFilter α} {a : α} :
    diamond a ∈ P.val ↔ ∃ Q : PrimeFilter α, ultrafilterRel P Q ∧ a ∈ Q.val := by
  rw [diamond_def, Order.PFilter.compl_mem_iff_notMem, box_mem_iff_forall_ultrafilterRel]
  push Not
  simp only [Order.PFilter.compl_mem_iff_notMem, Classical.not_not]

variable (α) in
/-- The Jónsson–Tarski Stone modal homomorphism $\eta_\alpha : \alpha \to
\mathcal{P}(\mathrm{Ult}(\alpha))$ sending $a \mapsto \{P \mid a \in P\}$. -/
def stoneModalHom :
    ModalHom α (KripkeFrame.ComplexAlgebra (ultrafilterRel (α := α))) where
  toFun a := KripkeFrame.ComplexAlgebra.ofSet {P : PrimeFilter α | a ∈ P.val}
  map_sup' a b := by ext P; simp
  map_inf' a b := by ext P; simp
  map_top' := by ext P; simp
  map_bot' := by ext P; simp
  map_box' a := by ext P; exact box_mem_iff_forall_ultrafilterRel

/-- Explicit evaluation of `ModalAlgebra.stoneModalHom`. -/
lemma stoneModalHom_apply (a : α) :
    stoneModalHom α a = KripkeFrame.ComplexAlgebra.ofSet {P : PrimeFilter α | a ∈ P.val} := rfl

/-- Underlying set of prime filters for `stoneModalHom α a`. -/
@[simp, grind =] lemma ofSet_symm_stoneModalHom (a : α) :
    KripkeFrame.ComplexAlgebra.ofSet.symm (stoneModalHom α a) = {P : PrimeFilter α | a ∈ P.val} :=
  rfl

/-- Membership characterization for `ModalAlgebra.stoneModalHom α a`. -/
@[simp, grind =] lemma mem_stoneModalHom_iff {a : α} {P : PrimeFilter α} :
    P ∈ stoneModalHom α a ↔ a ∈ P.val := Iff.rfl

/-- `ModalAlgebra.stoneModalHom α` reflects and preserves the partial order. -/
@[simp, grind =]
theorem stoneModalHom_le_iff {a b : α} :
    stoneModalHom α a ≤ stoneModalHom α b ↔ a ≤ b := by
  refine ⟨fun hab ↦ ?_, fun hab P haP ↦ P.val.mem_of_le hab haP⟩
  by_contra hnot
  obtain ⟨P₀, hP₀, haP, hbP⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
  exact hbP (@hab ⟨P₀, hP₀⟩ haP)

/-- Jónsson–Tarski representation theorem: the Stone modal homomorphism `stoneModalHom α` is
injective for every modal algebra `α`. -/
theorem stoneModalHom_injective : Function.Injective (stoneModalHom α) :=
  fun _ _ h ↦ le_antisymm (stoneModalHom_le_iff.mp h.le) (stoneModalHom_le_iff.mp h.ge)

/-- `ModalAlgebra.stoneModalHom α` maps `box a` to `KripkeFrame.boxRel ultrafilterRel` of the
Stone image of `a`. -/
theorem stoneModalHom_box (a : α) :
    stoneModalHom α (box a) =
      KripkeFrame.ComplexAlgebra.ofSet
        (KripkeFrame.boxRel ultrafilterRel {P : PrimeFilter α | a ∈ P.val}) := by
  rw [map_box, stoneModalHom_apply, KripkeFrame.ComplexAlgebra.box_ofSet]

/-- `ModalAlgebra.stoneModalHom α` maps `diamond a` to `KripkeFrame.diamondRel ultrafilterRel` of
the Stone image of `a`. -/
theorem stoneModalHom_diamond (a : α) :
    stoneModalHom α (diamond a) =
      KripkeFrame.ComplexAlgebra.ofSet
        (KripkeFrame.diamondRel ultrafilterRel {P : PrimeFilter α | a ∈ P.val}) := by
  rw [map_diamond, stoneModalHom_apply, KripkeFrame.ComplexAlgebra.diamond_ofSet]

end Representation

/-! ### Canonical ultrafilter persistence -/

section CanonicalPersistence

variable {α : Type*} [ModalAlgebra α]

/-- Canonical $\mathbf{T}$-persistence: if $\Box a \le a$ for all $a \in \alpha$, then
`ultrafilterRel` is reflexive. -/
theorem ultrafilterRel_refl_of_box_le (h : ∀ a : α, box a ≤ a) (P : PrimeFilter α) :
    ultrafilterRel P P :=
  fun a ha ↦ P.val.mem_of_le (h a) ha

/-- Canonical $\mathbf{4}$-persistence: if $\Box a \le \Box(\Box a)$ for all $a \in \alpha$, then
`ultrafilterRel` is transitive. -/
theorem ultrafilterRel_trans_of_box_le_box_box (h : ∀ a : α, box a ≤ box (box a))
    (P Q S : PrimeFilter α) (hPQ : ultrafilterRel P Q) (hQS : ultrafilterRel Q S) :
    ultrafilterRel P S :=
  fun a ha ↦ hQS a (hPQ (box a) (P.val.mem_of_le (h a) ha))

/-- Canonical $\mathbf{B}$-persistence: if $a \le \Box(\Diamond a)$ for all $a \in \alpha$, then
`ultrafilterRel` is symmetric. -/
theorem ultrafilterRel_symm_of_le_box_diamond (h : ∀ a : α, a ≤ box (diamond a))
    {P Q : PrimeFilter α} (hPQ : ultrafilterRel P Q) : ultrafilterRel Q P := by
  intro a haQ
  by_contra haP
  have hacP : aᶜ ∈ P.val := Order.PFilter.compl_mem_iff_notMem.mpr haP
  have hdQ : diamond aᶜ ∈ Q.val := hPQ (diamond aᶜ) (P.val.mem_of_le (h aᶜ) hacP)
  rw [← compl_box, Order.PFilter.compl_mem_iff_notMem] at hdQ
  exact hdQ haQ

/-- Typeclass `Std.Symm` form of canonical $\mathbf{B}$-persistence. -/
theorem stdSymm_ultrafilterRel_of_le_box_diamond (h : ∀ a : α, a ≤ box (diamond a)) :
    Std.Symm (ultrafilterRel (α := α)) :=
  ⟨fun _ _ hPQ ↦ ultrafilterRel_symm_of_le_box_diamond h hPQ⟩

/-- Canonical $\mathbf{D}$-persistence: if $\Box a \le \Diamond a$ for all $a \in \alpha$, then
`ultrafilterRel` is serial. -/
theorem exists_ultrafilterRel_of_box_le_diamond (h : ∀ a : α, box a ≤ diamond a)
    (P : PrimeFilter α) : ∃ Q : PrimeFilter α, ultrafilterRel P Q := by
  have hdtop : diamond (⊤ : α) ∈ P.val := by
    refine P.val.mem_of_le (h ⊤) ?_
    rw [box_top]
    exact P.val.top_mem
  obtain ⟨Q, hPQ, -⟩ := diamond_mem_iff_exists_ultrafilterRel.mp hdtop
  exact ⟨Q, hPQ⟩

/-- Canonical $\mathbf{S5}$-persistence: if $\Box a \le a$, $\Box a \le \Box(\Box a)$, and
$\Diamond a \le \Box(\Diamond a)$ hold for all $a \in \alpha$, then `ultrafilterRel` is an
equivalence relation on `PrimeFilter α`. -/
theorem ultrafilterRel_equivalence_of_s5 (hT : ∀ a : α, box a ≤ a)
    (h4 : ∀ a : α, box a ≤ box (box a)) (h5 : ∀ a : α, diamond a ≤ box (diamond a)) :
    Equivalence (ultrafilterRel (α := α)) where
  refl := ultrafilterRel_refl_of_box_le hT
  symm := ultrafilterRel_symm_of_le_box_diamond fun a ↦ by
    have had : a ≤ diamond a := by rw [diamond_def, le_compl_iff_le_compl]; exact hT aᶜ
    exact had.trans (h5 a)
  trans hPQ hQS := ultrafilterRel_trans_of_box_le_box_box h4 _ _ _ hPQ hQS

end CanonicalPersistence

/-! ### Nontrivial separation witnesses -/

section Witnesses

/-- On the strict two-element Kripke frame $(\mathrm{Fin}\, 2, (<))$, necessity is transitive
($\Box a \le \Box\Box a$) while reflexivity ($\Box a \le a$) fails. -/
theorem k4_and_not_t_complexAlgebra_fin2_lt :
    (∀ a : KripkeFrame.ComplexAlgebra ((· < ·) : Fin 2 → Fin 2 → Prop),
        box a ≤ box (box a)) ∧
      ¬ ∀ a : KripkeFrame.ComplexAlgebra ((· < ·) : Fin 2 → Fin 2 → Prop), box a ≤ a := by
  refine ⟨fun a ↦ ?_, fun h ↦ ?_⟩
  · exact (KripkeFrame.trans_iff_forall_boxRel_subset_boxRel
      (R := ((· < ·) : Fin 2 → Fin 2 → Prop))).mp
      (fun _ _ _ h₁ h₂ ↦ Nat.lt_trans h₁ h₂) (KripkeFrame.ComplexAlgebra.ofSet.symm a)
  · have hrefl : ∀ w : Fin 2, w < w :=
      KripkeFrame.refl_iff_forall_boxRel_subset.mpr fun X ↦ h (KripkeFrame.ComplexAlgebra.ofSet X)
    exact Nat.lt_irrefl 0 (hrefl ⟨0, by decide⟩)

/-- Nontrivial modal algebra witness separating $\mathbf{K4}$ from $\mathbf{T}$. -/
theorem exists_nontrivial_k4_not_t :
    ∃ (α : Type) (_ : ModalAlgebra α) (_ : Nontrivial α),
      (∀ a : α, box a ≤ box (box a)) ∧ ¬ ∀ a : α, box a ≤ a :=
  ⟨KripkeFrame.ComplexAlgebra ((· < ·) : Fin 2 → Fin 2 → Prop), inferInstance, inferInstance,
    k4_and_not_t_complexAlgebra_fin2_lt⟩

/-- On the two-world universal cluster $(\mathrm{Fin}\, 2, \top)$, all $\mathbf{S5}$ axioms hold
while $\Box$ is strictly non-identity ($\Box \{0\} = \emptyset \ne \{0\}$). -/
theorem s5_and_box_ne_id_complexAlgebra_fin2_top :
    (∀ a : KripkeFrame.ComplexAlgebra (fun _ _ : Fin 2 ↦ True),
        box a ≤ a ∧ box a ≤ box (box a) ∧ diamond a ≤ box (diamond a)) ∧
      ∃ a : KripkeFrame.ComplexAlgebra (fun _ _ : Fin 2 ↦ True), box a ≠ a := by
  refine ⟨fun a ↦ ⟨fun w hw ↦ hw w trivial, fun w hw _ _ v _ ↦ hw v trivial,
      fun _ hw _ _ ↦ hw⟩, ?_⟩
  refine ⟨KripkeFrame.ComplexAlgebra.ofSet {⟨0, by decide⟩}, fun h ↦ ?_⟩
  have hmem : (⟨0, by decide⟩ : Fin 2) ∈
      box (KripkeFrame.ComplexAlgebra.ofSet (R := fun _ _ : Fin 2 ↦ True) {⟨0, by decide⟩}) := by
    rw [h]; exact rfl
  have h10 : (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ := hmem ⟨1, by decide⟩ trivial
  exact absurd h10 (by decide)

/-- Nontrivial $\mathbf{S5}$ modal algebra witness satisfying $\Box a \le a$,
$\Box a \le \Box\Box a$, and $\Diamond a \le \Box\Diamond a$. -/
theorem exists_nontrivial_s5 :
    ∃ (α : Type) (_ : ModalAlgebra α) (_ : Nontrivial α),
      ∀ a : α, box a ≤ a ∧ box a ≤ box (box a) ∧ diamond a ≤ box (diamond a) :=
  ⟨KripkeFrame.ComplexAlgebra (fun _ _ : Fin 2 ↦ True), inferInstance, inferInstance,
    s5_and_box_ne_id_complexAlgebra_fin2_top.1⟩

end Witnesses

end ModalAlgebra
