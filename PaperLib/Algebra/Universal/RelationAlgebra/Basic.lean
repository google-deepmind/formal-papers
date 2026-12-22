module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Basic.Rel
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Atoms
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.CompleteBooleanAlgebra

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Tarski Relation Algebras and Full Set Relation Algebras

This module develops Tarski's equational theory of abstract relation algebras and the concrete
models of full set relation algebras `FullRelAlgebra X` and generalized proper set relation
algebras `EquivRelAlgebra s`, proved in Lean with standard Lean axioms.

A relation algebra is a Boolean algebra equipped with an associative unital composition operation
and an involutive converse operation satisfying binary join distributivity, converse
antimultiplicativity, and Peirce's triangle law relating meet, composition, and converse. From
these axioms we derive the order and residuation calculus of relation algebras, the commutative
idempotent calculus of subidentity elements `e ≤ 1`, domain and codomain projections `dom` and
`cod` together with preservation of atoms, simplicity and integrality typeclasses, and canonical
models on `PUnit`, `Bool`, binary products `α × β`, full set relation algebras `FullRelAlgebra X`,
and generalized equivalence-relation algebras `EquivRelAlgebra s`.

## Main declarations

- `PaperLib.RelationAlgebra`, `PaperLib.instStarMulOfRelationAlgebra`: Tarski's relation algebra
  typeclass and its canonical `StarMul` structure.
- Algebraic, order, and residuation calculus in `PaperLib.RelationAlgebra`: `bot_mul`, `mul_bot`,
  `mul_sup`, `mul_mono_left`, `mul_mono_right`, `mul_mono`, `star_mono`, `star_le_star_iff`,
  `starOrderIso`, `star_bot`, `star_top`, `star_compl`, `star_inf`, `star_sdiff`, `star_one`,
  `inf_mul_eq_bot_iff_left`, `star_mul_compl_mul_inf_eq_bot`, `compl_mul_star_inf_eq_bot`,
  `mul_le_iff_le_compl_star_mul_compl`, `mul_le_iff_le_compl_mul_compl_star`, `finset_sup_mul`,
  `mul_finset_sup`, `star_finset_sup`.
- Subidentity calculus, domain/codomain, atoms, simplicity, and integrality in
  `PaperLib.RelationAlgebra`: `star_eq_self_of_le_one`, `mul_eq_inf_of_le_one`,
  `mul_self_of_le_one`, `disjoint_mul_left_of_le_one`, `disjoint_mul_right_of_le_one`, `dom`,
  `cod`, `le_dom_mul_self`, `dom_mul_self`, `dom_eq_bot_iff`, `isAtom_dom`, `isAtom_cod`,
  `IsSimple`, `IsIntegral`, `IsIntegral.mul_top_eq_top`, `IsIntegral.instIsSimple`.
- Canonical models: `PaperLib.PUnit.instRelationAlgebra`, `PaperLib.Bool.instRelationAlgebra`,
  `PaperLib.Bool.instIsIntegral`, `PaperLib.Prod.instRelationAlgebra`, `PaperLib.FullRelAlgebra`,
  `PaperLib.FullRelAlgebra.ofSetRelOrderIso`, `PaperLib.FullRelAlgebra.isSimple_fullRelAlgebra`,
  `PaperLib.FullRelAlgebra.isIntegral_fullRelAlgebra_iff`,
  `PaperLib.FullRelAlgebra.exists_mem_fullRelAlgebra_fin2_mul_top_ne_top`,
  `PaperLib.RelationAlgebra.univSetoid`, `PaperLib.RelationAlgebra.discreteSetoid`,
  `PaperLib.RelationAlgebra.comapSetoid`, `PaperLib.RelationAlgebra.sumSetoid`,
  `PaperLib.EquivRelAlgebra`, `PaperLib.EquivRelAlgebra.instRelationAlgebra`,
  `PaperLib.EquivRelAlgebra.instFinite`, `PaperLib.EquivRelAlgebra.ofFullRelAlgebra`.

## References

- Alfred Tarski, *On the calculus of relations*, Journal of Symbolic Logic 6(3) (1941), 73–89,
  doi:10.2307/2268577.
- Bjarni Jónsson and Alfred Tarski, *Boolean algebras with operators, Part II*, American Journal
  of Mathematics 74(1) (1952), 127–162, doi:10.2307/2372074.
- Robin Hirsch and Ian Hodkinson, *Relation Algebras by Games*, Studies in Logic and the
  Foundations of Mathematics 147, Elsevier, 2002, ISBN:978-0-444-50932-1.
* Jaš Šemrl, *Finite Representation Property for Relation Algebra Reducts*, arXiv:2111.01213
  (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace PaperLib

/-! ### Section 1: Tarski Relation Algebras -/

/-- A *Tarski relation algebra* is a Boolean algebra equipped with a monoid structure `(1, *)`
modeling identity and relational composition, together with an operation `star` modeling relational
converse, satisfying involutivity, converse antimultiplicativity, left join-distributivity of
composition, join-distributivity of converse, and Peirce's triangle law. -/
class RelationAlgebra (α : Type u) where
  /-- Underlying Boolean algebra structure. -/
  toBooleanAlgebra : BooleanAlgebra α := by exact inferInstance
  /-- Underlying monoid structure. -/
  toMonoid : Monoid α := by exact inferInstance
  /-- Underlying converse (`Star`) operation. -/
  toStar : Star α := by exact inferInstance
  /-- Converse is involutive. -/
  star_involutive : @Function.Involutive α toStar.star
  /-- Converse reverses composition. -/
  star_mul : ∀ x y : α,
    @Star.star α toStar (@HMul.hMul α α α (@instHMul α toMonoid.toMul) x y) =
      @HMul.hMul α α α (@instHMul α toMonoid.toMul)
        (@Star.star α toStar y) (@Star.star α toStar x)
  /-- Composition distributes over binary join on the left. -/
  sup_mul : ∀ x y z : α,
    @HMul.hMul α α α (@instHMul α toMonoid.toMul)
        (@Max.max α toBooleanAlgebra.toMax x y) z =
      @Max.max α toBooleanAlgebra.toMax
        (@HMul.hMul α α α (@instHMul α toMonoid.toMul) x z)
        (@HMul.hMul α α α (@instHMul α toMonoid.toMul) y z)
  /-- Converse distributes over binary join. -/
  star_sup : ∀ x y : α,
    @Star.star α toStar (@Max.max α toBooleanAlgebra.toMax x y) =
      @Max.max α toBooleanAlgebra.toMax (@Star.star α toStar x) (@Star.star α toStar y)
  /-- Peirce's triangle law relating meet, composition, and converse. -/
  inf_mul_eq_bot_iff : ∀ x y z : α,
    @Min.min α toBooleanAlgebra.toMin x
        (@HMul.hMul α α α (@instHMul α toMonoid.toMul) y z) =
      @Bot.bot α toBooleanAlgebra.toBot ↔
      @Min.min α toBooleanAlgebra.toMin y
        (@HMul.hMul α α α (@instHMul α toMonoid.toMul) x (@Star.star α toStar z)) =
      @Bot.bot α toBooleanAlgebra.toBot

/-- Scoped Boolean algebra instance induced by `RelationAlgebra`. -/
scoped instance (priority := 10) instBooleanAlgebraOfRelationAlgebra
    {α : Type u} [self : RelationAlgebra α] : BooleanAlgebra α :=
  self.toBooleanAlgebra

/-- Scoped monoid instance induced by `RelationAlgebra`. -/
scoped instance (priority := 10) instMonoidOfRelationAlgebra
    {α : Type u} [self : RelationAlgebra α] : Monoid α :=
  self.toMonoid

/-- Scoped star (converse) instance induced by `RelationAlgebra`. -/
scoped instance (priority := 10) instStarOfRelationAlgebra
    {α : Type u} [self : RelationAlgebra α] : Star α :=
  self.toStar

/-- Every relation algebra is a star-monoid (`StarMul`), enabling `star_star`, `star_mul`,
`star_injective`, `star_inj`, and `_root_.star_one` automatically. -/
scoped instance (priority := 10) instStarMulOfRelationAlgebra
    {α : Type u} [RelationAlgebra α] : StarMul α where
  star_involutive := RelationAlgebra.star_involutive
  star_mul := RelationAlgebra.star_mul

/-! ### Section 2: Algebraic, Order, and Residuation Calculus -/

namespace RelationAlgebra

section Calculus

variable {α : Type u} [RelationAlgebra α]

attribute [simp] star_sup

/-- Left annihilation of `⊥` under relational composition. -/
@[simp]
theorem bot_mul (x : α) : ⊥ * x = ⊥ := by
  have h : (⊥ * x) ⊓ (⊥ * x) = ⊥ := (inf_mul_eq_bot_iff (⊥ * x) ⊥ x).mpr (bot_inf_eq _)
  rwa [inf_idem] at h

/-- Converse is monotone with respect to the Boolean lattice order. -/
theorem star_mono : Monotone (star : α → α) := by
  intro x y hxy
  have h : star x ⊔ star y = star y := by rw [← star_sup, sup_eq_right.mpr hxy]
  exact sup_eq_right.mp h

/-- Converse reflects and preserves the lattice order. -/
@[simp]
theorem star_le_star_iff {x y : α} : star x ≤ star y ↔ x ≤ y :=
  ⟨fun h ↦ by simpa only [star_star] using star_mono h, fun h ↦ star_mono h⟩

/-- Converse preserves the bottom element `⊥`. -/
@[simp]
theorem star_bot : star (⊥ : α) = ⊥ :=
  le_bot_iff.mp <| by simpa only [star_star] using star_mono (bot_le : (⊥ : α) ≤ star ⊥)

/-- Converse equals `⊥` if and only if the element equals `⊥`. -/
@[simp]
theorem star_eq_bot_iff {x : α} : star x = ⊥ ↔ x = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, star_bot]⟩
  simpa only [star_star, star_bot] using congrArg star h

/-- Right annihilation of `⊥` under relational composition. -/
@[simp]
theorem mul_bot (x : α) : x * ⊥ = ⊥ := by
  apply star_injective
  rw [star_mul, star_bot, bot_mul]

/-- Composition distributes over binary join on the right. -/
theorem mul_sup (x y z : α) : x * (y ⊔ z) = x * y ⊔ x * z := by
  apply star_injective
  rw [star_mul, star_sup, star_sup, sup_mul, star_mul, star_mul]

/-- Left monotonicity of relational composition. -/
@[gcongr]
theorem mul_mono_left {x₁ x₂ y : α} (h : x₁ ≤ x₂) : x₁ * y ≤ x₂ * y := by
  have hsup : x₁ * y ⊔ x₂ * y = x₂ * y := by rw [← sup_mul, sup_eq_right.mpr h]
  exact sup_eq_right.mp hsup

/-- Right monotonicity of relational composition. -/
@[gcongr]
theorem mul_mono_right {x y₁ y₂ : α} (h : y₁ ≤ y₂) : x * y₁ ≤ x * y₂ := by
  have hsup : x * y₁ ⊔ x * y₂ = x * y₂ := by rw [← mul_sup, sup_eq_right.mpr h]
  exact sup_eq_right.mp hsup

/-- Joint monotonicity of relational composition in both arguments. -/
@[gcongr]
theorem mul_mono {x₁ x₂ y₁ y₂ : α} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : x₁ * y₁ ≤ x₂ * y₂ :=
  (mul_mono_left hx).trans (mul_mono_right hy)

/-- Converse packaged as an order-automorphism of a relation algebra. -/
@[expose]
def starOrderIso : α ≃o α where
  toEquiv := Equiv.Perm.star
  map_rel_iff' := star_le_star_iff

/-- Applying `starOrderIso` computes relational converse. -/
@[simp] theorem starOrderIso_apply (x : α) : starOrderIso x = star x := rfl

/-- Applying the inverse of `starOrderIso` also computes relational converse. -/
@[simp] theorem starOrderIso_symm_apply (x : α) : (starOrderIso : α ≃o α).symm x = star x := rfl

/-- `starOrderIso` is self-inverse as an order isomorphism. -/
theorem starOrderIso_symm : (starOrderIso : α ≃o α).symm = starOrderIso := rfl

/-- Converse preserves the top element `⊤`. -/
@[simp] theorem star_top : star (⊤ : α) = ⊤ := (starOrderIso : α ≃o α).map_top

/-- Converse distributes over binary meet. -/
@[simp] theorem star_inf (x y : α) : star (x ⊓ y) = star x ⊓ star y :=
  (starOrderIso : α ≃o α).map_inf x y

/-- Converse commutes with Boolean complementation. -/
@[simp] theorem star_compl (x : α) : star xᶜ = (star x)ᶜ := by
  refine (IsCompl.compl_eq ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩).symm
  · rw [← star_inf, inf_compl_eq_bot, star_bot]
  · rw [← star_sup, sup_compl_eq_top, star_top]

/-- Converse distributes over Boolean relative complement `sdiff`. -/
theorem star_sdiff (x y : α) : star (x \ y) = star x \ star y := by
  rw [sdiff_eq, star_inf, star_compl, ← sdiff_eq]

/-- Converse fixes the multiplicative identity `1`. -/
theorem star_one : star (1 : α) = 1 := _root_.star_one α

/-- Converse preserves and reflects atoms of the Boolean lattice. -/
@[simp] theorem isAtom_star_iff {a : α} : IsAtom (star a) ↔ IsAtom a :=
  (starOrderIso : α ≃o α).isAtom_iff a

/-- Left Peirce triangle law relating meet, composition, and left converse multiplication. -/
theorem inf_mul_eq_bot_iff_left (x y z : α) : x ⊓ (y * z) = ⊥ ↔ z ⊓ (star y * x) = ⊥ := by
  calc
    x ⊓ (y * z) = ⊥ ↔ star (x ⊓ (y * z)) = ⊥ := star_eq_bot_iff.symm
    _ ↔ star x ⊓ (star z * star y) = ⊥ := by rw [star_inf, star_mul]
    _ ↔ star z ⊓ (star x * y) = ⊥ := by rw [inf_mul_eq_bot_iff, star_star]
    _ ↔ star (star z ⊓ (star x * y)) = ⊥ := star_eq_bot_iff.symm
    _ ↔ z ⊓ (star y * x) = ⊥ := by rw [star_inf, star_star, star_mul, star_star]

/-- Tarski's left residuation identity `star x * (x * y)ᶜ ⊓ y = ⊥`. -/
theorem star_mul_compl_mul_inf_eq_bot (x y : α) : star x * (x * y)ᶜ ⊓ y = ⊥ := by
  rw [inf_comm, ← inf_mul_eq_bot_iff_left, compl_inf_eq_bot]

/-- Tarski's right residuation identity `(y * x)ᶜ * star x ⊓ y = ⊥`. -/
theorem compl_mul_star_inf_eq_bot (x y : α) : (y * x)ᶜ * star x ⊓ y = ⊥ := by
  rw [inf_comm, ← inf_mul_eq_bot_iff, compl_inf_eq_bot]

/-- De Morgan–Schröder left residuation law characterizing `x * y ≤ z`. -/
theorem mul_le_iff_le_compl_star_mul_compl (x y z : α) :
    x * y ≤ z ↔ y ≤ (star x * zᶜ)ᶜ := by
  rw [← disjoint_compl_right_iff, ← disjoint_compl_right_iff, compl_compl, disjoint_iff,
    disjoint_iff, inf_comm (x * y) zᶜ, inf_mul_eq_bot_iff_left]

/-- De Morgan–Schröder right residuation law characterizing `x * y ≤ z`. -/
theorem mul_le_iff_le_compl_mul_compl_star (x y z : α) :
    x * y ≤ z ↔ x ≤ (zᶜ * star y)ᶜ := by
  rw [← disjoint_compl_right_iff, ← disjoint_compl_right_iff, compl_compl, disjoint_iff,
    disjoint_iff, inf_comm (x * y) zᶜ, inf_mul_eq_bot_iff]

/-- Composition distributes on the right over finite `Finset.sup` joins. -/
theorem finset_sup_mul {ι : Type*} (s : Finset ι) (f : ι → α) (z : α) :
    s.sup f * z = s.sup fun i ↦ f i * z := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s _ ih => rw [Finset.sup_cons, Finset.sup_cons, sup_mul, ih]

/-- Composition distributes on the left over finite `Finset.sup` joins. -/
theorem mul_finset_sup {ι : Type*} (s : Finset ι) (f : ι → α) (z : α) :
    z * s.sup f = s.sup fun i ↦ z * f i := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s _ ih => rw [Finset.sup_cons, Finset.sup_cons, mul_sup, ih]

/-- Converse distributes over finite `Finset.sup` joins. -/
theorem star_finset_sup {ι : Type*} (s : Finset ι) (f : ι → α) :
    star (s.sup f) = s.sup fun i ↦ star (f i) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s _ ih => rw [Finset.sup_cons, Finset.sup_cons, star_sup, ih]

/-! ### Section 3: Subidentity Elements, Domain, Codomain, Atoms, Simplicity, and Integrality -/

/-- Every subidentity element `e ≤ 1` in a relation algebra is symmetric (`star e = e`). -/
theorem star_eq_self_of_le_one {e : α} (he : e ≤ 1) : star e = e := by
  have ha_le_one : star e ⊓ eᶜ ≤ 1 :=
    inf_le_left.trans <| (star_mono he).trans (by rw [star_one])
  have hae : (star e ⊓ eᶜ) * e = ⊥ := by
    have h₁ : (star e ⊓ eᶜ) * e ≤ e := (mul_mono_left ha_le_one).trans (one_mul e).le
    have h₂ : (star e ⊓ eᶜ) * e ≤ eᶜ :=
      (mul_mono_right he).trans <| (mul_one _).le.trans inf_le_right
    exact le_bot_iff.mp <| (le_inf h₁ h₂).trans inf_compl_eq_bot.le
  have hpeirce : (star e ⊓ eᶜ) ⊓ (1 * star e) = ⊥ := by
    refine (inf_mul_eq_bot_iff 1 (star e ⊓ eᶜ) e).mp ?_
    rw [hae, inf_bot_eq]
  have ha_bot : star e ⊓ eᶜ = ⊥ := by
    rwa [one_mul, inf_eq_left.mpr inf_le_left] at hpeirce
  have hle : star e ≤ e := disjoint_compl_right_iff.mp (disjoint_iff.mpr ha_bot)
  exact le_antisymm hle (by simpa only [star_star] using star_mono hle)

/-- For subidentity elements `e, f ≤ 1`, relational composition coincides with Boolean meet. -/
theorem mul_eq_inf_of_le_one {e f : α} (he : e ≤ 1) (hf : f ≤ 1) : e * f = e ⊓ f := by
  refine le_antisymm ?_ ?_
  · exact le_inf ((mul_mono_right hf).trans (mul_one e).le)
      ((mul_mono_left he).trans (one_mul f).le)
  · let c := e ⊓ f
    have hc : c ≤ 1 := inf_le_left.trans he
    have hcc_compl : c ⊓ (c * cᶜ) = ⊥ := by
      rw [inf_mul_eq_bot_iff_left, star_eq_self_of_le_one hc]
      have hcc : c * c ≤ c := (mul_mono_left hc).trans (one_mul c).le
      exact le_bot_iff.mp <| (inf_le_inf_left cᶜ hcc).trans compl_inf_eq_bot.le
    have hc_le : c ≤ c * c ⊔ c * cᶜ := by
      calc
        c = c * 1 := (mul_one c).symm
        _ ≤ c * ⊤ := mul_mono_right le_top
        _ = c * (c ⊔ cᶜ) := by rw [sup_compl_eq_top]
        _ = c * c ⊔ c * cᶜ := mul_sup c c cᶜ
    have hc_le_sq : c ≤ c * c := by
      calc
        c = c ⊓ (c * c ⊔ c * cᶜ) := (inf_eq_left.mpr hc_le).symm
        _ = c ⊓ (c * c) ⊔ c ⊓ (c * cᶜ) := inf_sup_left c (c * c) (c * cᶜ)
        _ = c ⊓ (c * c) := by rw [hcc_compl, sup_bot_eq]
        _ ≤ c * c := inf_le_right
    exact hc_le_sq.trans (mul_mono inf_le_left inf_le_right)

/-- Every subidentity element `e ≤ 1` is idempotent under composition. -/
theorem mul_self_of_le_one {e : α} (he : e ≤ 1) : e * e = e := by
  rw [mul_eq_inf_of_le_one he he, inf_idem]

/-- Left multiplication by disjoint subidentities yields disjoint elements. -/
theorem disjoint_mul_left_of_le_one {e f : α} (he : e ≤ 1) (hf : f ≤ 1) (hd : Disjoint e f)
    (x y : α) : Disjoint (e * x) (f * y) := by
  rw [disjoint_iff] at hd ⊢
  rw [inf_mul_eq_bot_iff_left, star_eq_self_of_le_one hf, ← mul_assoc,
    mul_eq_inf_of_le_one hf he, inf_comm f e, hd, bot_mul, inf_bot_eq]

/-- Right multiplication by disjoint subidentities yields disjoint elements. -/
theorem disjoint_mul_right_of_le_one {e f : α} (he : e ≤ 1) (hf : f ≤ 1) (hd : Disjoint e f)
    (x y : α) : Disjoint (x * e) (y * f) := by
  rw [disjoint_iff] at hd ⊢
  rw [inf_mul_eq_bot_iff, star_eq_self_of_le_one hf, mul_assoc,
    mul_eq_inf_of_le_one he hf, hd, mul_bot, inf_bot_eq]

/-- Subidentity domain operator `dom a = 1 ⊓ (a * star a)` of an element in a relation algebra. -/
@[expose]
def dom (a : α) : α := 1 ⊓ (a * star a)

/-- Subidentity codomain operator `cod a = 1 ⊓ (star a * a)` of an element in a relation algebra. -/
@[expose]
def cod (a : α) : α := 1 ⊓ (star a * a)

/-- Unfolding identity for `dom`. -/
theorem dom_def (a : α) : dom a = 1 ⊓ (a * star a) := rfl

/-- Unfolding identity for `cod`. -/
theorem cod_def (a : α) : cod a = 1 ⊓ (star a * a) := rfl

/-- The domain of any element is a subidentity (`dom a ≤ 1`). -/
theorem dom_le_one (a : α) : dom a ≤ 1 := inf_le_left

/-- The codomain of any element is a subidentity (`cod a ≤ 1`). -/
theorem cod_le_one (a : α) : cod a ≤ 1 := inf_le_left

/-- The domain element is fixed by converse. -/
@[simp] theorem star_dom (a : α) : star (dom a) = dom a := star_eq_self_of_le_one (dom_le_one a)

/-- The codomain element is fixed by converse. -/
@[simp] theorem star_cod (a : α) : star (cod a) = cod a := star_eq_self_of_le_one (cod_le_one a)

/-- The codomain of `a` equals the domain of `star a`. -/
theorem cod_eq_dom_star (a : α) : cod a = dom (star a) := by rw [cod_def, dom_def, star_star]

/-- The domain of `a` equals the codomain of `star a`. -/
theorem dom_eq_cod_star (a : α) : dom a = cod (star a) := by rw [dom_def, cod_def, star_star]

/-- The domain of `⊥` is `⊥`. -/
@[simp] theorem dom_bot : dom (⊥ : α) = ⊥ := by simp [dom_def]

/-- The codomain of `⊥` is `⊥`. -/
@[simp] theorem cod_bot : cod (⊥ : α) = ⊥ := by simp [cod_def]

/-- The domain of `1` is `1`. -/
@[simp] theorem dom_one : dom (1 : α) = 1 := by simp [dom_def]

/-- The codomain of `1` is `1`. -/
@[simp] theorem cod_one : cod (1 : α) = 1 := by simp [cod_def]

/-- For a subidentity `e ≤ 1`, its domain equals `e`. -/
theorem dom_eq_self_of_le_one {e : α} (he : e ≤ 1) : dom e = e := by
  rw [dom_def, star_eq_self_of_le_one he, mul_self_of_le_one he, inf_eq_right.mpr he]

/-- For a subidentity `e ≤ 1`, its codomain equals `e`. -/
theorem cod_eq_self_of_le_one {e : α} (he : e ≤ 1) : cod e = e := by
  rw [cod_eq_dom_star, star_eq_self_of_le_one he, dom_eq_self_of_le_one he]

/-- Monotonicity of the domain operator `dom`. -/
theorem dom_mono : Monotone (dom : α → α) :=
  fun _ _ h ↦ inf_le_inf_left 1 (mul_mono h (star_mono h))

/-- Monotonicity of the codomain operator `cod`. -/
theorem cod_mono : Monotone (cod : α → α) :=
  fun _ _ h ↦ inf_le_inf_left 1 (mul_mono (star_mono h) h)

/-- Every element is bounded above by left multiplication by its domain (`a ≤ dom a * a`). -/
theorem le_dom_mul_self (a : α) : a ≤ dom a * a := by
  let r := 1 ⊓ (a * star a)ᶜ
  have hone : (1 : α) = dom a ⊔ r := by
    calc
      (1 : α) = 1 ⊓ ⊤ := (inf_top_eq 1).symm
      _ = 1 ⊓ (a * star a ⊔ (a * star a)ᶜ) := by rw [sup_compl_eq_top]
      _ = dom a ⊔ r := inf_sup_left 1 (a * star a) (a * star a)ᶜ
  have ha_decomp : a = dom a * a ⊔ r * a := by
    calc
      a = 1 * a := (one_mul a).symm
      _ = (dom a ⊔ r) * a := by rw [← hone]
      _ = dom a * a ⊔ r * a := sup_mul (dom a) r a
  have hra : a ⊓ (r * a) = ⊥ := by
    rw [inf_mul_eq_bot_iff]
    change (1 ⊓ (a * star a)ᶜ) ⊓ (a * star a) = ⊥
    rw [inf_assoc, compl_inf_eq_bot, inf_bot_eq]
  calc
    a = a ⊓ (dom a * a ⊔ r * a) := by rw [← ha_decomp, inf_idem]
    _ = a ⊓ (dom a * a) ⊔ a ⊓ (r * a) := inf_sup_left a (dom a * a) (r * a)
    _ = a ⊓ (dom a * a) := by rw [hra, sup_bot_eq]
    _ ≤ dom a * a := inf_le_right

/-- Left multiplication by `dom a` fixes `a`. -/
@[simp]
theorem dom_mul_self (a : α) : dom a * a = a :=
  le_antisymm ((mul_mono_left (dom_le_one a)).trans (one_mul a).le) (le_dom_mul_self a)

/-- Every element is bounded above by right multiplication by its codomain (`a ≤ a * cod a`). -/
theorem le_self_mul_cod (a : α) : a ≤ a * cod a := by
  have h := star_mono (le_dom_mul_self (star a))
  rwa [star_star, star_mul, star_dom, ← cod_eq_dom_star, star_star] at h

/-- Right multiplication by `cod a` fixes `a`. -/
@[simp]
theorem self_mul_cod (a : α) : a * cod a = a :=
  le_antisymm ((mul_mono_right (cod_le_one a)).trans (mul_one a).le) (le_self_mul_cod a)

/-- `dom a = ⊥` if and only if `a = ⊥`. -/
@[simp]
theorem dom_eq_bot_iff {a : α} : dom a = ⊥ ↔ a = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp <| (le_dom_mul_self a).trans (by rw [h, bot_mul]),
    fun h ↦ by rw [h, dom_bot]⟩

/-- `cod a = ⊥` if and only if `a = ⊥`. -/
@[simp]
theorem cod_eq_bot_iff {a : α} : cod a = ⊥ ↔ a = ⊥ := by
  rw [cod_eq_dom_star, dom_eq_bot_iff, star_eq_bot_iff]

private theorem eq_bot_of_le_dom_of_mul_eq_bot {a b : α} (hb : b ≤ dom a) (hba : b * a = ⊥) :
    b = ⊥ := by
  have hle : b ≤ a * star a := hb.trans inf_le_right
  have hpeirce : b ⊓ (a * star a) = ⊥ := by
    rw [inf_mul_eq_bot_iff, star_star, hba, inf_bot_eq]
  rwa [inf_eq_left.mpr hle] at hpeirce

/-- The domain of an atom in a relation algebra is itself an atom. -/
theorem isAtom_dom {a : α} (ha : IsAtom a) : IsAtom (dom a) := by
  refine isAtom_iff_le_of_ge.mpr ⟨mt dom_eq_bot_iff.mp ha.ne_bot, fun b hb_ne hb ↦ ?_⟩
  have hba_ne : b * a ≠ ⊥ := fun h ↦ hb_ne (eq_bot_of_le_dom_of_mul_eq_bot hb h)
  have hba_le : b * a ≤ a := (mul_mono_left hb).trans (dom_mul_self a).le
  have hba_eq : b * a = a := (ha.le_iff_eq hba_ne).mp hba_le
  let c := dom a ⊓ bᶜ
  have hc_dom : c ≤ dom a := inf_le_left
  have hc1 : c ≤ 1 := hc_dom.trans (dom_le_one a)
  have hb1 : b ≤ 1 := hb.trans (dom_le_one a)
  have hcb : Disjoint c b :=
    disjoint_iff.mpr <| by
      change dom a ⊓ bᶜ ⊓ b = ⊥
      rw [inf_assoc, compl_inf_eq_bot, inf_bot_eq]
  have hdisj : Disjoint (c * a) a := by
    simpa only [hba_eq] using disjoint_mul_left_of_le_one hc1 hb1 hcb a a
  have hca_le : c * a ≤ a := (mul_mono_left hc1).trans (one_mul a).le
  have hca_bot : c * a = ⊥ := by
    have h := disjoint_iff.mp hdisj
    rwa [inf_eq_left.mpr hca_le] at h
  have hc_bot : dom a ⊓ bᶜ = ⊥ := eq_bot_of_le_dom_of_mul_eq_bot hc_dom hca_bot
  exact disjoint_compl_right_iff.mp (disjoint_iff.mpr hc_bot)

/-- The codomain of an atom in a relation algebra is itself an atom. -/
theorem isAtom_cod {a : α} (ha : IsAtom a) : IsAtom (cod a) := by
  rw [cod_eq_dom_star]
  exact isAtom_dom (isAtom_star_iff.mpr ha)

end Calculus

/-- A *simple relation algebra* is a nontrivial relation algebra satisfying Tarski's
ideal-simplicity law `⊤ * a * ⊤ = ⊤` for every nonzero element `a ≠ ⊥`. -/
class IsSimple (α : Type u) [RelationAlgebra α] : Prop where
  /-- A simple relation algebra has at least two distinct elements. -/
  toNontrivial : Nontrivial α
  /-- Tarski's simplicity criterion: every nonzero element generates the improper ideal `⊤`. -/
  top_mul_mul_top : ∀ {a : α}, a ≠ ⊥ → ⊤ * a * ⊤ = ⊤

/-- Scoped `Nontrivial` instance induced by `IsSimple`. -/
scoped instance instNontrivialOfIsSimple {α : Type u} [RelationAlgebra α] [h : IsSimple α] :
    Nontrivial α :=
  h.toNontrivial

/-- Explicit characterization of `IsSimple α`. -/
theorem isSimple_iff (α : Type u) [RelationAlgebra α] :
    IsSimple α ↔ Nontrivial α ∧ ∀ a : α, a ≠ ⊥ → ⊤ * a * ⊤ = ⊤ :=
  ⟨fun h ↦ ⟨h.toNontrivial, fun _ ha ↦ h.top_mul_mul_top ha⟩,
    fun ⟨hnt, htop⟩ ↦ { toNontrivial := hnt, top_mul_mul_top := fun ha ↦ htop _ ha }⟩

/-- An *integral relation algebra* is a relation algebra in which the multiplicative identity `1` is
an atom of the underlying Boolean algebra. -/
class IsIntegral (α : Type u) [RelationAlgebra α] : Prop where
  /-- The identity element `1` is an atom. -/
  isAtom_one : IsAtom (1 : α)

/-- Explicit characterization of `IsIntegral α`. -/
theorem isIntegral_iff (α : Type u) [RelationAlgebra α] :
    IsIntegral α ↔ IsAtom (1 : α) :=
  ⟨fun h ↦ h.isAtom_one, fun h ↦ ⟨h⟩⟩

namespace IsIntegral

variable {α : Type u} [RelationAlgebra α] [IsIntegral α]

/-- Every integral relation algebra is nontrivial because its atom `1` is distinct from `⊥`. -/
theorem nontrivial : Nontrivial α :=
  ⟨⟨1, ⊥, IsIntegral.isAtom_one.ne_bot⟩⟩

/-- In an integral relation algebra, every nonzero element has domain equal to `1`. -/
theorem dom_eq_one {a : α} (ha : a ≠ ⊥) : dom a = 1 :=
  (IsIntegral.isAtom_one.le_iff_eq (mt dom_eq_bot_iff.mp ha)).mp (dom_le_one a)

/-- In an integral relation algebra, every nonzero element has codomain equal to `1`. -/
theorem cod_eq_one {a : α} (ha : a ≠ ⊥) : cod a = 1 := by
  rw [cod_eq_dom_star]
  exact dom_eq_one (mt star_eq_bot_iff.mp ha)

/-- In an integral relation algebra, right-multiplying any nonzero element by `⊤` yields `⊤`. -/
theorem mul_top_eq_top {a : α} (ha : a ≠ ⊥) : a * ⊤ = ⊤ := by
  have h1 : (1 : α) ≤ a * star a := by
    rw [← dom_eq_one ha]
    exact inf_le_right
  refine top_unique ?_
  calc
    (⊤ : α) = 1 * ⊤ := (one_mul ⊤).symm
    _ ≤ a * star a * ⊤ := mul_mono_left h1
    _ = a * (star a * ⊤) := mul_assoc a (star a) ⊤
    _ ≤ a * ⊤ := mul_mono_right le_top

/-- In an integral relation algebra, left-multiplying any nonzero element by `⊤` yields `⊤`. -/
theorem top_mul_eq_top {a : α} (ha : a ≠ ⊥) : ⊤ * a = ⊤ := by
  apply star_injective
  rw [star_mul, star_top, mul_top_eq_top (mt star_eq_bot_iff.mp ha)]

/-- In an integral relation algebra, for every element `a`, either `a * ⊤ = ⊤` or `aᶜ * ⊤ = ⊤`. -/
theorem mul_top_eq_top_or_compl_mul_top_eq_top (a : α) :
    a * ⊤ = ⊤ ∨ aᶜ * ⊤ = ⊤ := by
  by_cases ha : a = ⊥
  · right
    have hnt : Nontrivial α := nontrivial
    rw [ha, compl_bot]
    exact mul_top_eq_top top_ne_bot
  · exact Or.inl (mul_top_eq_top ha)

/-- An integral relation algebra has no zero divisors (`a * b = ⊥ ↔ a = ⊥ ∨ b = ⊥`). -/
theorem mul_eq_bot_iff {a b : α} : a * b = ⊥ ↔ a = ⊥ ∨ b = ⊥ := by
  refine ⟨fun hab ↦ ?_, ?_⟩
  · by_cases ha : a = ⊥
    · exact Or.inl ha
    · right
      have h1 : (1 : α) ≤ star a * a := by
        rw [← cod_eq_one ha]
        exact inf_le_right
      refine le_bot_iff.mp ?_
      calc
        b = 1 * b := (one_mul b).symm
        _ ≤ star a * a * b := mul_mono_left h1
        _ = star a * (a * b) := mul_assoc (star a) a b
        _ = ⊥ := by rw [hab, mul_bot]
  · rintro (rfl | rfl)
    · simp
    · simp

/-- Every integral relation algebra is simple. -/
instance instIsSimple : IsSimple α where
  toNontrivial := nontrivial
  top_mul_mul_top ha := by
    have hnt : Nontrivial α := nontrivial
    rw [mul_assoc, mul_top_eq_top ha, mul_top_eq_top top_ne_bot]

end IsIntegral

end RelationAlgebra

/-! ### Section 4: Canonical Relation Algebra Models (`PUnit`, `Bool`, `Prod`, `FullRelAlgebra`) -/

/-- The trivial one-element converse operation on `PUnit`. -/
scoped instance instStarPUnit : Star PUnit.{u + 1} where
  star _ := PUnit.unit

/-- `PUnit` carries the unique degenerate relation algebra structure. -/
instance PUnit.instRelationAlgebra : RelationAlgebra PUnit.{u + 1} where
  star_involutive _ := Subsingleton.elim _ _
  star_mul _ _ := Subsingleton.elim _ _
  sup_mul _ _ _ := Subsingleton.elim _ _
  star_sup _ _ := Subsingleton.elim _ _
  inf_mul_eq_bot_iff _ _ _ := ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩

/-- The identity converse operation on the two-element Boolean algebra `Bool`. -/
scoped instance instStarBool : Star Bool where
  star := id

/-- Converse on `Bool` is the identity map. -/
@[simp]
theorem Bool.star_eq (b : Bool) : star b = b :=
  rfl

/-- The two-element Boolean algebra `Bool` forms a relation algebra with `1 = true`,
`b * c = (b && c)`, and `star = id`. -/
instance Bool.instRelationAlgebra : RelationAlgebra Bool where
  star_involutive _ := rfl
  star_mul := by decide
  sup_mul := by decide
  star_sup := by decide
  inf_mul_eq_bot_iff := by decide

/-- The two-element relation algebra `Bool` is integral (`1 = true` is the unique atom). -/
instance Bool.instIsIntegral : RelationAlgebra.IsIntegral Bool where
  isAtom_one :=
    ⟨by decide, fun b hb ↦ by
      cases b
      · rfl
      · exact False.elim (lt_irrefl true hb)⟩

/-- Direct product of two relation algebras equipped with coordinatewise operations. -/
instance Prod.instRelationAlgebra {α : Type u} {β : Type v} [RelationAlgebra α]
    [RelationAlgebra β] : RelationAlgebra (α × β) where
  star_involutive x := Prod.ext (star_star x.1) (star_star x.2)
  star_mul x y := Prod.ext (star_mul x.1 y.1) (star_mul x.2 y.2)
  sup_mul x y z :=
    Prod.ext (RelationAlgebra.sup_mul x.1 y.1 z.1) (RelationAlgebra.sup_mul x.2 y.2 z.2)
  star_sup x y := Prod.ext (RelationAlgebra.star_sup x.1 y.1) (RelationAlgebra.star_sup x.2 y.2)
  inf_mul_eq_bot_iff x y z := by
    rw [Prod.ext_iff, Prod.ext_iff]
    exact and_congr (RelationAlgebra.inf_mul_eq_bot_iff x.1 y.1 z.1)
      (RelationAlgebra.inf_mul_eq_bot_iff x.2 y.2 z.2)

/-- The *full set relation algebra* on a base type `X`, whose elements wrap binary relations
`SetRel X X = Set (X × X)` equipped with set-theoretic Boolean operations, relational identity
`SetRel.id`, relational composition `SetRel.comp`, and relational converse `SetRel.inv`. -/
@[ext]
structure FullRelAlgebra (X : Type u) : Type u where
  /-- Wrap a binary relation `R : SetRel X X` as an element of `FullRelAlgebra X`. -/
  ofSetRel ::
  /-- The underlying binary set relation `SetRel X X`. -/
  toSetRel : SetRel X X

namespace FullRelAlgebra

variable {X : Type u}

/-- `FullRelAlgebra X` is a `SetLike` container of ordered pairs in `X × X`. -/
instance instSetLike : SetLike (FullRelAlgebra X) (X × X) where
  coe := toSetRel
  coe_injective _ _ := FullRelAlgebra.ext

/-- Coercing `ofSetRel R` to `Set (X × X)` recovers `R`. -/
@[simp]
theorem coe_ofSetRel (R : SetRel X X) : ((ofSetRel R : FullRelAlgebra X) : Set (X × X)) = R :=
  rfl

/-- Unfolding membership in `FullRelAlgebra X` to membership in `toSetRel`. -/
theorem mem_def {R : FullRelAlgebra X} {p : X × X} : p ∈ R ↔ p ∈ R.toSetRel :=
  Iff.rfl

/-- Membership in `ofSetRel R` coincides with membership in `R`. -/
@[simp, grind =]
theorem mem_ofSetRel {R : SetRel X X} {p : X × X} : p ∈ ofSetRel R ↔ p ∈ R :=
  Iff.rfl

/-- Extensionality of elements in `FullRelAlgebra X` by pair membership. -/
theorem ext_mem {R S : FullRelAlgebra X} (h : ∀ p, p ∈ R ↔ p ∈ S) : R = S :=
  SetLike.ext h

/-- Partial order on `FullRelAlgebra X` given by pair-membership inclusion. -/
instance instPartialOrder : PartialOrder (FullRelAlgebra X) :=
  PartialOrder.ofSetLike (FullRelAlgebra X)

/-- Complete Boolean algebra structure on `FullRelAlgebra X` induced from `Set (X × X)`. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (FullRelAlgebra X) where
  __ := instPartialOrder
  bot := ⟨∅⟩
  top := ⟨Set.univ⟩
  sup R S := ⟨R.toSetRel ∪ S.toSetRel⟩
  inf R S := ⟨R.toSetRel ∩ S.toSetRel⟩
  compl R := ⟨R.toSetRelᶜ⟩
  sdiff R S := ⟨R.toSetRel \ S.toSetRel⟩
  himp R S := ⟨R.toSetRel ⇨ S.toSetRel⟩
  sSup 𝒮 := ⟨⋃ R ∈ 𝒮, R.toSetRel⟩
  sInf 𝒮 := ⟨⋂ R ∈ 𝒮, R.toSetRel⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  isLUB_sSup _ :=
    ⟨fun R hR _ hp ↦ Set.mem_iUnion₂.mpr ⟨R, hR, hp⟩,
      fun _ hT _ hp ↦ by
        rcases Set.mem_iUnion₂.mp hp with ⟨R, hR, hpR⟩
        exact hT hR hpR⟩
  isGLB_sInf _ :=
    ⟨fun _ hR _ hp ↦ Set.mem_iInter₂.mp hp _ hR,
      fun _ hT _ hp ↦ Set.mem_iInter₂.mpr fun _ hR ↦ hT hR hp⟩
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _
  le_sup_inf R S T :=
    (le_sup_inf : (R.toSetRel ∪ S.toSetRel) ∩ (R.toSetRel ∪ T.toSetRel) ⊆
      R.toSetRel ∪ S.toSetRel ∩ T.toSetRel)
  inf_compl_le_bot R := (inf_compl_eq_bot (a := R.toSetRel)).le
  top_le_sup_compl R := (sup_compl_eq_top (x := R.toSetRel)).ge
  sdiff_eq R S := FullRelAlgebra.ext (sdiff_eq (x := R.toSetRel) (y := S.toSetRel))
  himp_eq R S := FullRelAlgebra.ext (himp_eq (x := R.toSetRel) (y := S.toSetRel))

/-- Complete atomic Boolean algebra instance on `FullRelAlgebra X`. -/
instance instCompleteAtomicBooleanAlgebra : CompleteAtomicBooleanAlgebra (FullRelAlgebra X) where
  __ := instCompleteBooleanAlgebra
  iInf_iSup_eq f := by
    refine ext_mem fun p ↦ ?_
    have hmem_sInf (𝒮 : Set (FullRelAlgebra X)) : p ∈ sInf 𝒮 ↔ ∀ R ∈ 𝒮, p ∈ R := by
      change p ∈ ⋂ R ∈ 𝒮, R.toSetRel ↔ ∀ R ∈ 𝒮, p ∈ R
      exact Set.mem_iInter₂
    have hmem_sSup (𝒮 : Set (FullRelAlgebra X)) : p ∈ sSup 𝒮 ↔ ∃ R ∈ 𝒮, p ∈ R :=
      ⟨fun hp ↦
          let ⟨R, hR, hp⟩ := Set.mem_iUnion₂.mp hp
          ⟨R, hR, hp⟩,
        fun ⟨R, hR, hp⟩ ↦ Set.mem_iUnion₂.mpr ⟨R, hR, hp⟩⟩
    simp only [iInf, iSup, hmem_sInf, hmem_sSup, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, exists_exists_eq_and]
    exact Classical.skolem

/-- Identity binary relation `SetRel.id` as `1` in `FullRelAlgebra X`. -/
instance instOne : One (FullRelAlgebra X) where
  one := ⟨SetRel.id⟩

/-- Relational composition `SetRel.comp` as `*` in `FullRelAlgebra X`. -/
instance instMul : Mul (FullRelAlgebra X) where
  mul R S := ⟨SetRel.comp R.toSetRel S.toSetRel⟩

/-- Relational converse `SetRel.inv` as `star` in `FullRelAlgebra X`. -/
instance instStar : Star (FullRelAlgebra X) where
  star R := ⟨R.toSetRel.inv⟩

/-- Underlying set relation of `⊥` is `∅`. -/
@[simp, grind =] theorem toSetRel_bot : (⊥ : FullRelAlgebra X).toSetRel = ∅ := rfl

/-- Underlying set relation of `⊤` is `Set.univ`. -/
@[simp, grind =] theorem toSetRel_top : (⊤ : FullRelAlgebra X).toSetRel = Set.univ := rfl

/-- Underlying set relation of `R ⊔ S` is `R.toSetRel ∪ S.toSetRel`. -/
@[simp, grind =] theorem toSetRel_sup (R S : FullRelAlgebra X) :
    (R ⊔ S).toSetRel = R.toSetRel ∪ S.toSetRel := rfl

/-- Underlying set relation of `R ⊓ S` is `R.toSetRel ∩ S.toSetRel`. -/
@[simp, grind =] theorem toSetRel_inf (R S : FullRelAlgebra X) :
    (R ⊓ S).toSetRel = R.toSetRel ∩ S.toSetRel := rfl

/-- Underlying set relation of `Rᶜ` is `R.toSetRelᶜ`. -/
@[simp, grind =] theorem toSetRel_compl (R : FullRelAlgebra X) : Rᶜ.toSetRel = R.toSetRelᶜ := rfl

/-- Underlying set relation of `R \ S` is `R.toSetRel \ S.toSetRel`. -/
@[simp, grind =] theorem toSetRel_sdiff (R S : FullRelAlgebra X) :
    (R \ S).toSetRel = R.toSetRel \ S.toSetRel := rfl

/-- Underlying set relation of `1` is `SetRel.id`. -/
@[simp, grind =] theorem toSetRel_one : (1 : FullRelAlgebra X).toSetRel = SetRel.id := rfl

/-- Underlying set relation of `R * S` is `SetRel.comp R.toSetRel S.toSetRel`. -/
@[simp, grind =] theorem toSetRel_mul (R S : FullRelAlgebra X) :
    (R * S).toSetRel = SetRel.comp R.toSetRel S.toSetRel := rfl

/-- Underlying set relation of `star R` is `R.toSetRel.inv`. -/
@[simp, grind =] theorem toSetRel_star (R : FullRelAlgebra X) :
    (star R).toSetRel = R.toSetRel.inv := rfl

/-- No pair belongs to `⊥` in `FullRelAlgebra X`. -/
@[simp, grind =] theorem mem_bot {p : X × X} : p ∈ (⊥ : FullRelAlgebra X) ↔ False := Iff.rfl

/-- Every pair belongs to `⊤` in `FullRelAlgebra X`. -/
@[simp, grind =] theorem mem_top {p : X × X} : p ∈ (⊤ : FullRelAlgebra X) ↔ True := Iff.rfl

/-- Membership in a binary join `R ⊔ S` in `FullRelAlgebra X`. -/
@[simp, grind =] theorem mem_sup {R S : FullRelAlgebra X} {p : X × X} :
    p ∈ R ⊔ S ↔ p ∈ R ∨ p ∈ S := Iff.rfl

/-- Membership in a binary meet `R ⊓ S` in `FullRelAlgebra X`. -/
@[simp, grind =] theorem mem_inf {R S : FullRelAlgebra X} {p : X × X} :
    p ∈ R ⊓ S ↔ p ∈ R ∧ p ∈ S := Iff.rfl

/-- Membership in a Boolean complement `Rᶜ` in `FullRelAlgebra X`. -/
@[simp, grind =] theorem mem_compl {R : FullRelAlgebra X} {p : X × X} :
    p ∈ Rᶜ ↔ p ∉ R := Iff.rfl

/-- Membership in a relative complement `R \ S` in `FullRelAlgebra X`. -/
@[simp, grind =] theorem mem_sdiff {R S : FullRelAlgebra X} {p : X × X} :
    p ∈ R \ S ↔ p ∈ R ∧ p ∉ S := Iff.rfl

/-- Membership in the identity element `1` of `FullRelAlgebra X`. -/
@[simp, grind =] theorem mem_one {p : X × X} : p ∈ (1 : FullRelAlgebra X) ↔ p.1 = p.2 := by
  rcases p with ⟨_, _⟩
  rfl

/-- Membership in a relational product `R * S` in `FullRelAlgebra X`. -/
@[simp, grind =] theorem mem_mul {R S : FullRelAlgebra X} {p : X × X} :
    p ∈ R * S ↔ ∃ z : X, (p.1, z) ∈ R ∧ (z, p.2) ∈ S := by
  rcases p with ⟨_, _⟩
  rfl

/-- Membership in a relational converse `star R` in `FullRelAlgebra X`. -/
@[simp, grind =] theorem mem_star {R : FullRelAlgebra X} {p : X × X} :
    p ∈ star R ↔ (p.2, p.1) ∈ R := by
  rcases p with ⟨_, _⟩
  rfl

/-- Monoid structure on `FullRelAlgebra X` given by relational identity and composition. -/
instance instMonoid : Monoid (FullRelAlgebra X) where
  mul_assoc R S T := FullRelAlgebra.ext (SetRel.comp_assoc R.toSetRel S.toSetRel T.toSetRel)
  one_mul R := FullRelAlgebra.ext (SetRel.id_comp R.toSetRel)
  mul_one R := FullRelAlgebra.ext (SetRel.comp_id R.toSetRel)

/-- Full set relation algebra instance on `FullRelAlgebra X`. -/
instance instRelationAlgebra : RelationAlgebra (FullRelAlgebra X) where
  star_involutive _ := rfl
  star_mul R S := FullRelAlgebra.ext (SetRel.inv_comp R.toSetRel S.toSetRel)
  sup_mul R S T := by
    refine ext_mem fun ⟨x, z⟩ ↦ ?_
    simp [or_and_right, exists_or]
  star_sup _ _ := rfl
  inf_mul_eq_bot_iff R S T := by
    simp only [SetLike.ext_iff, Prod.forall, mem_inf, mem_mul, mem_star, mem_bot, iff_false,
      not_and, not_exists]
    exact ⟨fun h x y hs z hr ht ↦ h x z hr y hs ht,
      fun h x z hr y hs ht ↦ h x y hs z hr ht⟩

/-- Membership in the abstract domain `RelationAlgebra.dom R` recovers diagonal elements of
`R.toSetRel.dom`. -/
@[simp, grind =]
theorem mem_dom {R : FullRelAlgebra X} {p : X × X} :
    p ∈ RelationAlgebra.dom R ↔ p.1 = p.2 ∧ p.1 ∈ R.toSetRel.dom := by
  rcases p with ⟨x, y⟩
  rw [RelationAlgebra.dom_def, mem_inf, mem_one, mem_mul]
  simp only [mem_star, SetRel.mem_dom, ← mem_def]
  exact ⟨fun ⟨hxy, z, hxz, _⟩ ↦ ⟨hxy, z, hxz⟩,
    fun ⟨hxy, z, hxz⟩ ↦ ⟨hxy, z, hxz, hxy ▸ hxz⟩⟩

/-- Membership in the abstract codomain `RelationAlgebra.cod R` recovers diagonal elements of
`R.toSetRel.cod`. -/
@[simp, grind =]
theorem mem_cod {R : FullRelAlgebra X} {p : X × X} :
    p ∈ RelationAlgebra.cod R ↔ p.1 = p.2 ∧ p.1 ∈ R.toSetRel.cod := by
  rcases p with ⟨x, y⟩
  rw [RelationAlgebra.cod_def, mem_inf, mem_one, mem_mul]
  simp only [mem_star, SetRel.mem_cod, ← mem_def]
  exact ⟨fun ⟨hxy, z, hzx, _⟩ ↦ ⟨hxy, z, hzx⟩,
    fun ⟨hxy, z, hzx⟩ ↦ ⟨hxy, z, hzx, hxy ▸ hzx⟩⟩

/-- Order isomorphism between `SetRel X X` and `FullRelAlgebra X`. -/
@[expose]
def ofSetRelOrderIso : SetRel X X ≃o FullRelAlgebra X where
  toFun := ofSetRel
  invFun := toSetRel
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by exact Iff.rfl

/-- Applying `ofSetRelOrderIso` wraps `R` via `ofSetRel`. -/
@[simp]
theorem ofSetRelOrderIso_apply (R : SetRel X X) : ofSetRelOrderIso R = ofSetRel R :=
  rfl

/-- Applying `ofSetRelOrderIso.symm` extracts `toSetRel`. -/
@[simp]
theorem ofSetRelOrderIso_symm_apply (R : FullRelAlgebra X) :
    ofSetRelOrderIso.symm R = R.toSetRel :=
  rfl

/-- `FullRelAlgebra X` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (FullRelAlgebra X) :=
  Finite.of_equiv (Set (X × X)) ofSetRelOrderIso.toEquiv

/-- Computable `Fintype` structure on `FullRelAlgebra X` induced from `Set (X × X)` when `X` is a
`Fintype`. -/
instance instFintype [Fintype X] : Fintype (FullRelAlgebra X) :=
  Fintype.ofEquiv (Set (X × X)) ofSetRelOrderIso.toEquiv

/-- A finite base set `X` of cardinality `n` yields `2 ^ (n * n)` elements in `FullRelAlgebra X`. -/
@[simp]
theorem card_fullRelAlgebra [Fintype X] :
    Fintype.card (FullRelAlgebra X) = 2 ^ (Fintype.card X * Fintype.card X) := by
  rw [Fintype.ofEquiv_card ofSetRelOrderIso.toEquiv, Fintype.card_set, Fintype.card_prod]

/-- Every singleton pair relation `ofSetRel {p}` is an atom of `FullRelAlgebra X`. -/
theorem isAtom_singleton (p : X × X) : IsAtom (ofSetRel {p} : FullRelAlgebra X) := by
  refine ⟨fun h ↦ ?_, fun R hR ↦ ?_⟩
  · have hp : p ∈ (⊥ : FullRelAlgebra X) := h ▸ Set.mem_singleton p
    exact mem_bot.mp hp
  · rcases lt_iff_le_and_ne.mp hR with ⟨hle, hne⟩
    refine ext_mem fun q ↦ ⟨fun hq ↦ False.elim ?_, fun hq ↦ False.elim (mem_bot.mp hq)⟩
    have hqp : q = p := Set.mem_singleton_iff.mp (le_iff_mem_imp_mem.mp hle hq)
    subst hqp
    exact hne <| ext_mem fun r ↦
      ⟨fun hr ↦ le_iff_mem_imp_mem.mp hle hr,
        fun hr ↦ by rwa [Set.mem_singleton_iff.mp hr]⟩

/-- `FullRelAlgebra X` is nontrivial if and only if the base type `X` is nonempty. -/
theorem nontrivial_fullRelAlgebra_iff : Nontrivial (FullRelAlgebra X) ↔ Nonempty X := by
  refine ⟨fun ⟨⟨R, S, hRS⟩⟩ ↦ ?_, fun ⟨x₀⟩ ↦ ⟨⟨⊤, ⊥, fun h ↦ ?_⟩⟩⟩
  · by_contra hne
    rw [not_nonempty_iff] at hne
    exact hRS <| ext_mem fun ⟨x, _⟩ ↦ IsEmpty.elim hne x
  · have hx : (x₀, x₀) ∈ (⊥ : FullRelAlgebra X) := h ▸ mem_top.mpr trivial
    exact mem_bot.mp hx

/-- Over any nonempty base set `X`, the full set relation algebra `FullRelAlgebra X` is simple. -/
instance isSimple_fullRelAlgebra [Nonempty X] : RelationAlgebra.IsSimple (FullRelAlgebra X) where
  toNontrivial := nontrivial_fullRelAlgebra_iff.mpr ‹Nonempty X›
  top_mul_mul_top {R} hR := by
    have hne : R.toSetRel.Nonempty :=
      Set.ne_empty_iff_nonempty.mp fun hemp ↦
        hR (FullRelAlgebra.ext (hemp.trans toSetRel_bot.symm))
    rcases hne with ⟨⟨u, v⟩, huv⟩
    refine ext_mem fun ⟨x, y⟩ ↦ ?_
    simp only [mem_top, iff_true, mem_mul]
    exact ⟨v, ⟨u, trivial, huv⟩, trivial⟩

/-- Over a nonempty subsingleton base type `X`, `FullRelAlgebra X` is integral. -/
instance instIsIntegralOfSubsingleton [Nonempty X] [Subsingleton X] :
    RelationAlgebra.IsIntegral (FullRelAlgebra X) where
  isAtom_one := by
    rcases ‹Nonempty X› with ⟨x₀⟩
    have hone_eq : (1 : FullRelAlgebra X) = ofSetRel {(x₀, x₀)} := by
      refine ext_mem fun ⟨a, b⟩ ↦ ?_
      simp [Subsingleton.elim a x₀, Subsingleton.elim b x₀]
    rw [hone_eq]
    exact isAtom_singleton (x₀, x₀)

/-- Over a nonempty base type `X`, `FullRelAlgebra X` is integral if and only if `X` is a
subsingleton. -/
theorem isIntegral_fullRelAlgebra_iff [Nonempty X] :
    RelationAlgebra.IsIntegral (FullRelAlgebra X) ↔ Subsingleton X := by
  refine ⟨fun hI ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ inferInstance⟩
  by_contra hxy
  let E : FullRelAlgebra X := ofSetRel {(x, x)}
  have hE_ne_bot : E ≠ ⊥ := fun h ↦ by
    have hx : (x, x) ∈ (⊥ : FullRelAlgebra X) := h ▸ Set.mem_singleton (x, x)
    exact mem_bot.mp hx
  have hE_le_one : E ≤ 1 := by
    refine le_iff_mem_imp_mem.mpr ?_
    rintro ⟨a, b⟩ hab
    rcases Set.mem_singleton_iff.mp hab with ⟨rfl, rfl⟩
    exact mem_one.mpr rfl
  have hE_ne_one : E ≠ 1 := fun h ↦ by
    have hy : (y, y) ∈ E := h.symm ▸ mem_one.mpr rfl
    have hyx : (y, y) = (x, x) := Set.mem_singleton_iff.mp hy
    exact hxy (Prod.mk.inj hyx).1.symm
  exact hE_ne_one ((hI.isAtom_one.le_iff_eq hE_ne_bot).mp hE_le_one)

/-- Sharpness witness in `FullRelAlgebra (Fin 2)` separating simplicity from integrality: there
exists a relation `a` such that neither `a * ⊤` nor `aᶜ * ⊤` equals `⊤`. -/
theorem exists_mem_fullRelAlgebra_fin2_mul_top_ne_top :
    ∃ a : FullRelAlgebra (Fin 2), a * ⊤ ≠ ⊤ ∧ aᶜ * ⊤ ≠ ⊤ := by
  let a : FullRelAlgebra (Fin 2) := ofSetRel {(0, 0), (0, 1)}
  refine ⟨a, ?_, ?_⟩
  · intro h
    have hmem : ((1 : Fin 2), (0 : Fin 2)) ∈ a * ⊤ := h.symm ▸ mem_top.mpr trivial
    rcases mem_mul.mp hmem with ⟨z, hz, _⟩
    simp [a] at hz
  · intro h
    have hmem : ((0 : Fin 2), (0 : Fin 2)) ∈ aᶜ * ⊤ := h.symm ▸ mem_top.mpr trivial
    rcases mem_mul.mp hmem with ⟨⟨z, hz_lt⟩, hz, _⟩
    have hz_not : ((0 : Fin 2), ⟨z, hz_lt⟩) ∉ a := mem_compl.mp hz
    match z, hz_lt with
    | 0, _ => exact hz_not (Set.mem_insert (0, 0) _)
    | 1, _ => exact hz_not (Set.mem_insert_of_mem _ (Set.mem_singleton (0, 1)))
    | n + 2, hz_lt => exact absurd hz_lt (by omega)

end FullRelAlgebra

/-! ### Section 5: Generalized Proper Set Relation Algebras on Equivalence Relations -/

namespace RelationAlgebra

/-- The universal `Setoid` on `X` relating every pair of elements (`E = X × X`). -/
@[expose]
def univSetoid (X : Type u) : Setoid X where
  r _ _ := True
  iseqv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Relation of `univSetoid X` is identically `True`. -/
@[simp]
theorem univSetoid_rel {X : Type u} (x y : X) : (univSetoid X).r x y ↔ True :=
  Iff.rfl

/-- The discrete `Setoid` on `X` relating only equal elements (`E = SetRel.id`). -/
@[expose]
def discreteSetoid (X : Type u) : Setoid X where
  r := Eq
  iseqv := eq_equivalence

/-- Relation of `discreteSetoid X` is equality. -/
@[simp]
theorem discreteSetoid_rel {X : Type u} (x y : X) : (discreteSetoid X).r x y ↔ x = y :=
  Iff.rfl

/-- Pull back a `Setoid Y` along `f : X → Y`. -/
@[expose]
def comapSetoid {X : Type u} {Y : Type v} (f : X → Y) (s : Setoid Y) : Setoid X where
  r x₁ x₂ := s.r (f x₁) (f x₂)
  iseqv := ⟨fun x ↦ s.refl (f x), fun h ↦ s.symm h, fun h₁ h₂ ↦ s.trans h₁ h₂⟩

/-- Relation of `comapSetoid f s`. -/
@[simp]
theorem comapSetoid_rel {X : Type u} {Y : Type v} (f : X → Y) (s : Setoid Y) (x₁ x₂ : X) :
    (comapSetoid f s).r x₁ x₂ ↔ s.r (f x₁) (f x₂) :=
  Iff.rfl

/-- Disjoint-sum equivalence relation on `X ⊕ Y` with no cross-component related pairs. -/
@[expose]
def sumSetoidRel {X : Type u} {Y : Type v} (s₁ : Setoid X) (s₂ : Setoid Y) :
    X ⊕ Y → X ⊕ Y → Prop
  | .inl x₁, .inl x₂ => s₁.r x₁ x₂
  | .inr y₁, .inr y₂ => s₂.r y₁ y₂
  | _, _ => False

/-- Disjoint sum `Setoid (X ⊕ Y)` of `s₁ : Setoid X` and `s₂ : Setoid Y`. -/
@[expose]
def sumSetoid {X : Type u} {Y : Type v} (s₁ : Setoid X) (s₂ : Setoid Y) : Setoid (X ⊕ Y) where
  r := sumSetoidRel s₁ s₂
  iseqv :=
    { refl := fun z ↦ by
        cases z with
        | inl x => exact s₁.refl x
        | inr y => exact s₂.refl y
      symm := fun {u w} h ↦ by
        cases u with
        | inl x₁ =>
          cases w with
          | inl x₂ => exact s₁.symm h
          | inr _ => exact False.elim h
        | inr y₁ =>
          cases w with
          | inl _ => exact False.elim h
          | inr y₂ => exact s₂.symm h
      trans := fun {u v w} h₁ h₂ ↦ by
        cases u with
        | inl x₁ =>
          cases v with
          | inl x₂ =>
            cases w with
            | inl x₃ => exact s₁.trans h₁ h₂
            | inr _ => exact False.elim h₂
          | inr _ => exact False.elim h₁
        | inr y₁ =>
          cases v with
          | inl _ => exact False.elim h₁
          | inr y₂ =>
            cases w with
            | inl _ => exact False.elim h₂
            | inr y₃ => exact s₂.trans h₁ h₂ }

@[simp]
theorem sumSetoid_inl_inl {X : Type u} {Y : Type v} (s₁ : Setoid X) (s₂ : Setoid Y) (x₁ x₂ : X) :
    (sumSetoid s₁ s₂).r (.inl x₁) (.inl x₂) ↔ s₁.r x₁ x₂ := Iff.rfl

@[simp]
theorem sumSetoid_inr_inr {X : Type u} {Y : Type v} (s₁ : Setoid X) (s₂ : Setoid Y) (y₁ y₂ : Y) :
    (sumSetoid s₁ s₂).r (.inr y₁) (.inr y₂) ↔ s₂.r y₁ y₂ := Iff.rfl

@[simp]
theorem sumSetoid_inl_inr {X : Type u} {Y : Type v} (s₁ : Setoid X) (s₂ : Setoid Y) (x : X)
    (y : Y) : (sumSetoid s₁ s₂).r (.inl x) (.inr y) ↔ False := Iff.rfl

@[simp]
theorem sumSetoid_inr_inl {X : Type u} {Y : Type v} (s₁ : Setoid X) (s₂ : Setoid Y) (y : Y)
    (x : X) : (sumSetoid s₁ s₂).r (.inr y) (.inl x) ↔ False := Iff.rfl

end RelationAlgebra

/-- The *generalized proper set relation algebra* `𝒫(E)` (Tarski 1941; Hirsch–Hodkinson 2002,
Def. 3.1) over a base type `X` equipped with an equivalence relation `s : Setoid X`, whose elements
are binary relations `R ⊆ E = {p : X × X | s.r p.1 p.2}` with top `E`, relative complement `E \ R`,
identity `SetRel.id`, converse `SetRel.inv`, and composition `SetRel.comp`. -/
@[ext]
structure EquivRelAlgebra {X : Type u} (s : Setoid X) : Type u where
  /-- Wrap a set of `s`-related pairs as an element of `EquivRelAlgebra s`. -/
  ofSubtypeSet ::
  /-- The underlying set of `s`-related pairs `{p : X × X // s.r p.1 p.2}`. -/
  toSubtypeSet : Set {p : X × X // s.r p.1 p.2}

namespace EquivRelAlgebra

variable {X : Type u} {s : Setoid X}

/-- Underlying binary relation in `SetRel X X` (`R ⊆ {p | s.r p.1 p.2}`). -/
@[expose]
def toSetRel (R : EquivRelAlgebra s) : SetRel X X :=
  {p : X × X | ∃ hp : s.r p.1 p.2, ⟨p, hp⟩ ∈ R.toSubtypeSet}

/-- Intersect an arbitrary binary relation `R : SetRel X X` with `s` to form an element of
`EquivRelAlgebra s`. -/
@[expose]
def ofSetRel (s : Setoid X) (R : SetRel X X) : EquivRelAlgebra s :=
  ⟨{q | q.val ∈ R}⟩

/-- `toSetRel` is injective on `EquivRelAlgebra s`. -/
theorem toSetRel_injective : Function.Injective (toSetRel (s := s)) := by
  intro R S h
  ext ⟨p, hp⟩
  have hp_eq := Set.ext_iff.mp h p
  exact ⟨fun hR ↦ let ⟨_, hS⟩ := hp_eq.mp ⟨hp, hR⟩
      hS,
    fun hS ↦ let ⟨_, hR⟩ := hp_eq.mpr ⟨hp, hS⟩
      hR⟩

/-- `EquivRelAlgebra s` is a `SetLike` container of ordered pairs in `X × X`. -/
instance instSetLike : SetLike (EquivRelAlgebra s) (X × X) where
  coe := toSetRel
  coe_injective := toSetRel_injective

/-- Unfolding membership in `EquivRelAlgebra s` to `toSetRel`. -/
theorem mem_def {R : EquivRelAlgebra s} {p : X × X} : p ∈ R ↔ p ∈ R.toSetRel :=
  Iff.rfl

/-- Every pair belonging to `R : EquivRelAlgebra s` is related by `s`. -/
theorem mem_imp_rel {R : EquivRelAlgebra s} {p : X × X} (hp : p ∈ R) : s.r p.1 p.2 :=
  hp.1

/-- Underlying set relation of any `R : EquivRelAlgebra s` is contained in `s`. -/
theorem toSetRel_subset (R : EquivRelAlgebra s) : R.toSetRel ⊆ {p : X × X | s.r p.1 p.2} :=
  fun _ hp ↦ hp.1

/-- Membership in `ofSetRel s R` holds iff the pair belongs to `R` and is related by `s`. -/
@[simp, grind =]
theorem mem_ofSetRel {R : SetRel X X} {p : X × X} :
    p ∈ ofSetRel s R ↔ p ∈ R ∧ s.r p.1 p.2 :=
  ⟨fun ⟨hp, hpR⟩ ↦ ⟨hpR, hp⟩, fun ⟨hpR, hp⟩ ↦ ⟨hp, hpR⟩⟩

/-- Underlying set relation of `ofSetRel s R` is `R ∩ {p | s.r p.1 p.2}`. -/
theorem toSetRel_ofSetRel (R : SetRel X X) :
    (ofSetRel s R).toSetRel = R ∩ {p : X × X | s.r p.1 p.2} :=
  Set.ext fun _ ↦ mem_ofSetRel

/-- When `R` is already contained in `s`, `toSetRel (ofSetRel s R) = R`. -/
theorem toSetRel_ofSetRel_of_subset {R : SetRel X X}
    (hR : R ⊆ {p : X × X | s.r p.1 p.2}) : (ofSetRel s R).toSetRel = R := by
  rw [toSetRel_ofSetRel, Set.inter_eq_left.mpr hR]

/-- Wrapping `R.toSetRel` via `ofSetRel s` recovers `R`. -/
@[simp]
theorem ofSetRel_toSetRel (R : EquivRelAlgebra s) : ofSetRel s R.toSetRel = R :=
  SetLike.ext fun _ ↦ ⟨fun h ↦ (mem_ofSetRel.mp h).1, fun h ↦ mem_ofSetRel.mpr ⟨h, h.1⟩⟩

/-- Extensionality of elements in `EquivRelAlgebra s` by pair membership. -/
theorem ext_mem {R S : EquivRelAlgebra s} (h : ∀ p, p ∈ R ↔ p ∈ S) : R = S :=
  SetLike.ext h

/-- Partial order on `EquivRelAlgebra s` given by pair-membership inclusion. -/
instance instPartialOrder : PartialOrder (EquivRelAlgebra s) :=
  PartialOrder.ofSetLike (EquivRelAlgebra s)

/-- Order isomorphism between `Set {p : X × X // s.r p.1 p.2}` and `EquivRelAlgebra s`. -/
@[expose]
def ofSubtypeSetOrderIso : Set {p : X × X // s.r p.1 p.2} ≃o EquivRelAlgebra s where
  toFun := ofSubtypeSet
  invFun := toSubtypeSet
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' :=
    ⟨fun h ⟨_, hp⟩ hpA ↦
        let ⟨_, hpB⟩ := h ⟨hp, hpA⟩
        hpB,
      fun h _ ⟨hp, hpA⟩ ↦ ⟨hp, h hpA⟩⟩

/-- Complete Boolean algebra structure on `EquivRelAlgebra s` induced from subsets of `s`. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (EquivRelAlgebra s) where
  __ := instPartialOrder
  bot := ⟨∅⟩
  top := ⟨Set.univ⟩
  sup R S := ⟨R.toSubtypeSet ∪ S.toSubtypeSet⟩
  inf R S := ⟨R.toSubtypeSet ∩ S.toSubtypeSet⟩
  compl R := ⟨R.toSubtypeSetᶜ⟩
  sdiff R S := ⟨R.toSubtypeSet \ S.toSubtypeSet⟩
  himp R S := ⟨R.toSubtypeSet ⇨ S.toSubtypeSet⟩
  sSup 𝒮 := ⟨⋃ R ∈ 𝒮, R.toSubtypeSet⟩
  sInf 𝒮 := ⟨⋂ R ∈ 𝒮, R.toSubtypeSet⟩
  le_sup_left _ _ := fun _ ⟨hp, hR⟩ ↦ ⟨hp, Or.inl hR⟩
  le_sup_right _ _ := fun _ ⟨hp, hS⟩ ↦ ⟨hp, Or.inr hS⟩
  sup_le _ _ _ hRT hST := fun _ ⟨hp, hRS⟩ ↦
    hRS.elim (fun hR ↦ hRT ⟨hp, hR⟩) (fun hS ↦ hST ⟨hp, hS⟩)
  inf_le_left _ _ := fun _ ⟨hp, hR, _⟩ ↦ ⟨hp, hR⟩
  inf_le_right _ _ := fun _ ⟨hp, _, hS⟩ ↦ ⟨hp, hS⟩
  le_inf _ _ _ hTR hTS := fun _ hp ↦
    let ⟨hp_s, hR⟩ := hTR hp
    let ⟨_, hS⟩ := hTS hp
    ⟨hp_s, hR, hS⟩
  isLUB_sSup _ :=
    ⟨fun R hR _ ⟨hp, hpR⟩ ↦ ⟨hp, Set.mem_iUnion₂.mpr ⟨R, hR, hpR⟩⟩,
      fun _ hT _ ⟨hp, hpU⟩ ↦ by
        rcases Set.mem_iUnion₂.mp hpU with ⟨R, hR, hpR⟩
        exact hT hR ⟨hp, hpR⟩⟩
  isGLB_sInf _ :=
    ⟨fun _ hR _ ⟨hp, hpI⟩ ↦ ⟨hp, Set.mem_iInter₂.mp hpI _ hR⟩,
      fun _ hT p hpT ↦ by
        by_cases hp : s.r p.1 p.2
        · refine ⟨hp, Set.mem_iInter₂.mpr fun R hR ↦ ?_⟩
          obtain ⟨_, hpR⟩ := hT hR hpT
          exact hpR
        · exact False.elim (hp hpT.1)⟩
  le_top _ := fun _ ⟨hp, _⟩ ↦ ⟨hp, trivial⟩
  bot_le _ := fun _ ⟨_, h⟩ ↦ False.elim h
  le_sup_inf R S T := fun _ ⟨hp, hRS, hRT⟩ ↦
    ⟨hp, (le_sup_inf :
      (R.toSubtypeSet ∪ S.toSubtypeSet) ∩ (R.toSubtypeSet ∪ T.toSubtypeSet) ⊆
        R.toSubtypeSet ∪ S.toSubtypeSet ∩ T.toSubtypeSet) ⟨hRS, hRT⟩⟩
  inf_compl_le_bot _ := fun _ ⟨_, hR, hnR⟩ ↦ False.elim (hnR hR)
  top_le_sup_compl R := fun p ⟨hp, _⟩ ↦
    ⟨hp, (sup_compl_eq_top (x := R.toSubtypeSet)).ge
      (Set.mem_univ (⟨p, hp⟩ : {q : X × X // s.r q.1 q.2}))⟩
  sdiff_eq R S := EquivRelAlgebra.ext (sdiff_eq (x := R.toSubtypeSet) (y := S.toSubtypeSet))
  himp_eq R S := EquivRelAlgebra.ext (himp_eq (x := R.toSubtypeSet) (y := S.toSubtypeSet))

/-- Complete atomic Boolean algebra instance on `EquivRelAlgebra s`. -/
instance instCompleteAtomicBooleanAlgebra :
    CompleteAtomicBooleanAlgebra (EquivRelAlgebra s) where
  __ := instCompleteBooleanAlgebra
  iInf_iSup_eq f := by
    refine EquivRelAlgebra.ext ?_
    ext q
    have hmem_sInf (𝒮 : Set (EquivRelAlgebra s)) :
        q ∈ (sInf 𝒮).toSubtypeSet ↔ ∀ R ∈ 𝒮, q ∈ R.toSubtypeSet := by
      change q ∈ ⋂ R ∈ 𝒮, R.toSubtypeSet ↔ ∀ R ∈ 𝒮, q ∈ R.toSubtypeSet
      exact Set.mem_iInter₂
    have hmem_sSup (𝒮 : Set (EquivRelAlgebra s)) :
        q ∈ (sSup 𝒮).toSubtypeSet ↔ ∃ R ∈ 𝒮, q ∈ R.toSubtypeSet :=
      ⟨fun hp ↦
          let ⟨R, hR, hp⟩ := Set.mem_iUnion₂.mp hp
          ⟨R, hR, hp⟩,
        fun ⟨R, hR, hp⟩ ↦ Set.mem_iUnion₂.mpr ⟨R, hR, hp⟩⟩
    simp only [iInf, iSup, hmem_sInf, hmem_sSup, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, exists_exists_eq_and]
    exact Classical.skolem

/-- Identity binary relation `SetRel.id` as `1` in `EquivRelAlgebra s`. -/
instance instOne : One (EquivRelAlgebra s) where
  one := ofSetRel s SetRel.id

/-- Relational composition `SetRel.comp` as `*` in `EquivRelAlgebra s`. -/
instance instMul : Mul (EquivRelAlgebra s) where
  mul R S := ofSetRel s (SetRel.comp R.toSetRel S.toSetRel)

/-- Relational converse `SetRel.inv` as `star` in `EquivRelAlgebra s`. -/
instance instStar : Star (EquivRelAlgebra s) where
  star R := ofSetRel s R.toSetRel.inv

@[simp, grind =]
theorem toSetRel_bot : (⊥ : EquivRelAlgebra s).toSetRel = ∅ :=
  Set.ext fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, False.elim⟩

@[simp, grind =]
theorem toSetRel_top : (⊤ : EquivRelAlgebra s).toSetRel = {p : X × X | s.r p.1 p.2} :=
  Set.ext fun _ ↦ ⟨fun ⟨hp, _⟩ ↦ hp, fun hp ↦ ⟨hp, trivial⟩⟩

@[simp, grind =]
theorem toSetRel_sup (R S : EquivRelAlgebra s) :
    (R ⊔ S).toSetRel = R.toSetRel ∪ S.toSetRel :=
  Set.ext fun _ ↦
    ⟨fun ⟨hp, h⟩ ↦ h.elim (fun hR ↦ Or.inl ⟨hp, hR⟩) (fun hS ↦ Or.inr ⟨hp, hS⟩),
      fun h ↦ h.elim (fun ⟨hp, hR⟩ ↦ ⟨hp, Or.inl hR⟩) (fun ⟨hp, hS⟩ ↦ ⟨hp, Or.inr hS⟩)⟩

@[simp, grind =]
theorem toSetRel_inf (R S : EquivRelAlgebra s) :
    (R ⊓ S).toSetRel = R.toSetRel ∩ S.toSetRel :=
  Set.ext fun _ ↦
    ⟨fun ⟨hp, hR, hS⟩ ↦ ⟨⟨hp, hR⟩, ⟨hp, hS⟩⟩,
      fun ⟨⟨hp, hR⟩, ⟨_, hS⟩⟩ ↦ ⟨hp, hR, hS⟩⟩

@[simp, grind =]
theorem toSetRel_compl (R : EquivRelAlgebra s) :
    Rᶜ.toSetRel = {p : X × X | s.r p.1 p.2} \ R.toSetRel :=
  Set.ext fun _ ↦
    ⟨fun ⟨hp, hnR⟩ ↦ ⟨hp, fun ⟨_, hR⟩ ↦ hnR hR⟩,
      fun ⟨hp, hn⟩ ↦ ⟨hp, fun hR ↦ hn ⟨hp, hR⟩⟩⟩

@[simp, grind =]
theorem toSetRel_sdiff (R S : EquivRelAlgebra s) :
    (R \ S).toSetRel = R.toSetRel \ S.toSetRel :=
  Set.ext fun _ ↦
    ⟨fun ⟨hp, hR, hnS⟩ ↦ ⟨⟨hp, hR⟩, fun ⟨_, hS⟩ ↦ hnS hS⟩,
      fun ⟨⟨hp, hR⟩, hnS⟩ ↦ ⟨hp, hR, fun hS ↦ hnS ⟨hp, hS⟩⟩⟩

@[simp, grind =]
theorem toSetRel_one : (1 : EquivRelAlgebra s).toSetRel = SetRel.id :=
  toSetRel_ofSetRel_of_subset fun ⟨x, y⟩ hp ↦ by
    change x = y at hp
    change s.r x y
    exact hp ▸ s.refl x

@[simp, grind =]
theorem toSetRel_mul (R S : EquivRelAlgebra s) :
    (R * S).toSetRel = SetRel.comp R.toSetRel S.toSetRel :=
  toSetRel_ofSetRel_of_subset fun ⟨_, _⟩ ⟨_, hxz, hzy⟩ ↦ s.trans hxz.1 hzy.1

@[simp, grind =]
theorem toSetRel_star (R : EquivRelAlgebra s) :
    (star R).toSetRel = R.toSetRel.inv :=
  toSetRel_ofSetRel_of_subset fun ⟨_, _⟩ h ↦ s.symm h.1

@[simp, grind =]
theorem mem_bot {p : X × X} : p ∈ (⊥ : EquivRelAlgebra s) ↔ False := by
  rw [mem_def, toSetRel_bot]
  rfl

@[simp, grind =]
theorem mem_top {p : X × X} : p ∈ (⊤ : EquivRelAlgebra s) ↔ s.r p.1 p.2 := by
  rw [mem_def, toSetRel_top]
  rfl

@[simp, grind =]
theorem mem_sup {R S : EquivRelAlgebra s} {p : X × X} :
    p ∈ R ⊔ S ↔ p ∈ R ∨ p ∈ S := by
  rw [mem_def, toSetRel_sup]
  rfl

@[simp, grind =]
theorem mem_inf {R S : EquivRelAlgebra s} {p : X × X} :
    p ∈ R ⊓ S ↔ p ∈ R ∧ p ∈ S := by
  rw [mem_def, toSetRel_inf]
  rfl

@[simp, grind =]
theorem mem_compl {R : EquivRelAlgebra s} {p : X × X} :
    p ∈ Rᶜ ↔ s.r p.1 p.2 ∧ p ∉ R := by
  rw [mem_def, toSetRel_compl]
  rfl

@[simp, grind =]
theorem mem_sdiff {R S : EquivRelAlgebra s} {p : X × X} :
    p ∈ R \ S ↔ p ∈ R ∧ p ∉ S := by
  rw [mem_def, toSetRel_sdiff]
  rfl

@[simp, grind =]
theorem mem_one {p : X × X} : p ∈ (1 : EquivRelAlgebra s) ↔ p.1 = p.2 := by
  rw [mem_def, toSetRel_one]
  rcases p with ⟨_, _⟩
  rfl

@[simp, grind =]
theorem mem_mul {R S : EquivRelAlgebra s} {p : X × X} :
    p ∈ R * S ↔ ∃ z : X, (p.1, z) ∈ R ∧ (z, p.2) ∈ S := by
  rw [mem_def, toSetRel_mul]
  rcases p with ⟨_, _⟩
  rfl

@[simp, grind =]
theorem mem_star {R : EquivRelAlgebra s} {p : X × X} :
    p ∈ star R ↔ (p.2, p.1) ∈ R := by
  rw [mem_def, toSetRel_star]
  rcases p with ⟨_, _⟩
  rfl

/-- Monoid structure on `EquivRelAlgebra s` given by relational identity and composition. -/
instance instMonoid : Monoid (EquivRelAlgebra s) where
  mul_assoc R S T := toSetRel_injective <| by
    rw [toSetRel_mul, toSetRel_mul, SetRel.comp_assoc, toSetRel_mul, toSetRel_mul]
  one_mul R := toSetRel_injective <| by rw [toSetRel_mul, toSetRel_one, SetRel.id_comp]
  mul_one R := toSetRel_injective <| by rw [toSetRel_mul, toSetRel_one, SetRel.comp_id]

/-- Generalized proper set relation algebra instance on `EquivRelAlgebra s`. -/
instance instRelationAlgebra : RelationAlgebra (EquivRelAlgebra s) where
  star_involutive R := toSetRel_injective <| by
    rw [toSetRel_star, toSetRel_star]
    rfl
  star_mul R S := toSetRel_injective <| by
    rw [toSetRel_star, toSetRel_mul, SetRel.inv_comp, toSetRel_mul, toSetRel_star, toSetRel_star]
  sup_mul R S T := ext_mem fun ⟨x, z⟩ ↦ by simp [or_and_right, exists_or]
  star_sup R S := ext_mem fun ⟨_, _⟩ ↦ by simp
  inf_mul_eq_bot_iff R S T := by
    simp only [SetLike.ext_iff, Prod.forall, mem_inf, mem_mul, mem_star, mem_bot, iff_false,
      not_and, not_exists]
    exact ⟨fun h x y hs z hr ht ↦ h x z hr y hs ht,
      fun h x z hr y hs ht ↦ h x y hs z hr ht⟩

/-- `EquivRelAlgebra s` is finite whenever the base type `X` is finite. -/
instance instFinite [Finite X] : Finite (EquivRelAlgebra s) :=
  Finite.of_equiv (Set {p : X × X // s.r p.1 p.2}) ofSubtypeSetOrderIso.toEquiv

/-- `EquivRelAlgebra s` is nontrivial if and only if `X` is nonempty. -/
theorem nontrivial_iff : Nontrivial (EquivRelAlgebra s) ↔ Nonempty X := by
  refine ⟨fun ⟨⟨R, S, hRS⟩⟩ ↦ ?_, fun ⟨x₀⟩ ↦ ⟨⟨⊤, ⊥, fun h ↦ ?_⟩⟩⟩
  · by_contra hne
    rw [not_nonempty_iff] at hne
    exact hRS <| ext_mem fun ⟨x, _⟩ ↦ IsEmpty.elim hne x
  · have hx : (x₀, x₀) ∈ (⊥ : EquivRelAlgebra s) := h ▸ mem_top.mpr (s.refl x₀)
    exact mem_bot.mp hx

/-- Canonical order isomorphism from `FullRelAlgebra X` onto
`EquivRelAlgebra (RelationAlgebra.univSetoid X)`. -/
@[expose]
def ofFullRelAlgebra (X : Type u) :
    FullRelAlgebra X ≃o EquivRelAlgebra (RelationAlgebra.univSetoid X) where
  toFun R := ofSetRel (RelationAlgebra.univSetoid X) R.toSetRel
  invFun S := ⟨S.toSetRel⟩
  left_inv R := FullRelAlgebra.ext_mem fun _ ↦
    ⟨fun h ↦ (mem_ofSetRel.mp h).1, fun h ↦ mem_ofSetRel.mpr ⟨h, trivial⟩⟩
  right_inv S := ofSetRel_toSetRel S
  map_rel_iff' := by
    intro R S
    refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
    · exact (mem_ofSetRel.mp (h (mem_ofSetRel.mpr ⟨hp, trivial⟩))).1
    · exact mem_ofSetRel.mpr ⟨h (mem_ofSetRel.mp hp).1, trivial⟩

@[simp]
theorem mem_ofFullRelAlgebra {R : FullRelAlgebra X} {p : X × X} :
    p ∈ ofFullRelAlgebra X R ↔ p ∈ R :=
  ⟨fun h ↦ (mem_ofSetRel.mp h).1, fun h ↦ mem_ofSetRel.mpr ⟨h, trivial⟩⟩

theorem ofFullRelAlgebra_bot : ofFullRelAlgebra X ⊥ = ⊥ :=
  ext_mem fun _ ↦ by simp

theorem ofFullRelAlgebra_top : ofFullRelAlgebra X ⊤ = ⊤ :=
  ext_mem fun _ ↦ by simp

theorem ofFullRelAlgebra_compl (R : FullRelAlgebra X) :
    ofFullRelAlgebra X Rᶜ = (ofFullRelAlgebra X R)ᶜ :=
  ext_mem fun _ ↦ by simp

theorem ofFullRelAlgebra_sup (R S : FullRelAlgebra X) :
    ofFullRelAlgebra X (R ⊔ S) = ofFullRelAlgebra X R ⊔ ofFullRelAlgebra X S :=
  ext_mem fun _ ↦ by simp

theorem ofFullRelAlgebra_inf (R S : FullRelAlgebra X) :
    ofFullRelAlgebra X (R ⊓ S) = ofFullRelAlgebra X R ⊓ ofFullRelAlgebra X S :=
  ext_mem fun _ ↦ by simp

@[simp]
theorem ofFullRelAlgebra_one : ofFullRelAlgebra X 1 = 1 :=
  ext_mem fun _ ↦ by simp

@[simp]
theorem ofFullRelAlgebra_mul (R S : FullRelAlgebra X) :
    ofFullRelAlgebra X (R * S) = ofFullRelAlgebra X R * ofFullRelAlgebra X S :=
  ext_mem fun _ ↦ by simp

@[simp]
theorem ofFullRelAlgebra_star (R : FullRelAlgebra X) :
    ofFullRelAlgebra X (star R) = star (ofFullRelAlgebra X R) :=
  ext_mem fun _ ↦ by simp

end EquivRelAlgebra

end PaperLib
