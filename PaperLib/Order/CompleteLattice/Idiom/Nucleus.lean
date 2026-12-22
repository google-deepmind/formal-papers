module

public import PaperLib.Order.CompleteLattice.Idiom.Defs
public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import Mathlib.Order.Interval.Basic
public import Mathlib.Order.Nucleus

/-!
# Nuclei, Prenuclei, Fixed-Point Idioms, and Simmons's Division-Set Frame

This module develops nuclei and prenuclei on complete lattices and idioms
(`PaperLib.Idiom.IsIdiom`), the fixed-point idiom `PaperLib.Idiom.FixedPoints j` and surjective
quotient morphism `PaperLib.Idiom.quotientHom j`, the prenucleus lattice and Knaster–Tarski
idempotent closure `PaperLib.Idiom.Prenucleus.idempotentClosure`, Simmons's interval-preserving
nucleus `PaperLib.Idiom.chi` and collapsing nuclei `PaperLib.Idiom.collapseSet` /
`PaperLib.Idiom.collapse`, abstract/basic/congruence/pre-division/division interval sets
(`PaperLib.Idiom.DivisionSet`), Simmons's order isomorphism
`PaperLib.Idiom.orderIsoDivisionSet : Nucleus A ≃o DivisionSet A`, and the induced `Order.Frame`
structures on `PaperLib.Idiom.DivisionSet A` and `Nucleus A`.

## Main definitions

- `PaperLib.Idiom.FixedPoints`, `PaperLib.Idiom.toFixedPoints`, `PaperLib.Idiom.giFixedPoints`,
  `PaperLib.Idiom.quotientHom`: fixed-point complete lattice and idiom of a nucleus and its
  surjective idiom quotient morphism.
- `PaperLib.Idiom.Prenucleus`, `PaperLib.Idiom.Prenucleus.comp`, `PaperLib.Idiom.toPrenucleus`,
  `PaperLib.Idiom.Prenucleus.directedSup`, `PaperLib.Idiom.Prenucleus.idempotentClosure`: bundled
  prenuclei, composition, directed suprema on upper-continuous complete lattices, and ordinal-free
  idempotent closure into `Nucleus A`.
- `PaperLib.Idiom.chi`, `PaperLib.Idiom.collapseSet`, `PaperLib.Idiom.collapse`: Simmons's
  interval-preserving nucleus and interval-collapsing nuclei.
- `PaperLib.Idiom.IsAbstractIntervalSet`, `PaperLib.Idiom.IsBasicIntervalSet`,
  `PaperLib.Idiom.IsCongruenceIntervalSet`, `PaperLib.Idiom.IsPreDivisionIntervalSet`,
  `PaperLib.Idiom.IsDivisionIntervalSet`, `PaperLib.Idiom.DivisionSet`: interval classes and the
  complete frame of division sets on an idiom.
- `PaperLib.Idiom.divisionSet`, `PaperLib.Idiom.DivisionSet.toNucleus`,
  `PaperLib.Idiom.orderIsoDivisionSet`, `PaperLib.Idiom.frameOfIsIdiom`,
  `PaperLib.Idiom.instFrameNucleus`: Simmons's isomorphism and the frame structure on `Nucleus A`
  for any idiom `A`.

## Main results

- `PaperLib.Idiom.isIdiomQuotient_quotientHom`, `PaperLib.Idiom.ext_fixedPoints`,
  `PaperLib.Idiom.FixedPoints.instIsIdiom`: quotient preservation and fixed-point extensionality.
- `PaperLib.Idiom.le_chi_iff`, `PaperLib.Idiom.eq_iInf_chi_top`,
  `PaperLib.Idiom.chi_inf_left_eq_chi_sup_right`, `PaperLib.Idiom.chi_sup_of_inf_eq`,
  `PaperLib.Idiom.Prenucleus.idempotentClosure_apply_eq_closureFixedPoint`: calculus of
  `PaperLib.Idiom.chi` and ordinal-free idempotent closure.
- `PaperLib.Idiom.DivisionSet.divisionSet_toNucleus`, `PaperLib.Idiom.toNucleus_divisionSet`,
  `PaperLib.Idiom.divisionSet_sSup`, `PaperLib.Idiom.frameOfIsIdiom_himp_eq`,
  `PaperLib.Idiom.frameOfIsIdiom_compl_eq`: Simmons's isomorphism and frame compatibility.

## References

- H. Simmons, *The Gabriel Dimension and Cantor–Bendixson Rank of a Ring*, Bull. London Math. Soc.
  **20** (1988), 16–22, `doi:10.1112/blms/20.1.16`.
- J. Picado and A. Pultr, *Frames and Locales: Topology without Points*, Frontiers in Mathematics,
  Birkhäuser Basel, 2012, `doi:10.1007/978-3-0348-0154-6`.
- H. Simmons, *Cantor–Bendixson Properties of the Assembly of a Frame*, Outstanding Contributions
  to Logic, Springer, 2014, `doi:10.1007/978-94-017-8860-1_9`.
- M. H. Escardó, *Joins in the Frame of Nuclei*, Appl. Categ. Structures **11** (2003), 117–124,
  `doi:10.1023/a:1023555514029`.
- R. Gordon and J. C. Robson, *The Gabriel Dimension of a Module*, J. Algebra **29** (1974),
  459–473, `doi:10.1016/0021-8693(74)90081-7`.
* Mauricio Medina-Bárcenas, Martha Lizbeth Shaid Sandoval-Miranda, Ángel Zaldívar-Corichi, *A
  point-free version of torsionfree classes and the Goldie torsion theory*, arXiv:2402.17084
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Idiom

open scoped PaperLib.Idiom PaperLib.Idiom.Ici

/-! ### Fixed-point complete lattice and quotient idiom of a nucleus -/

section FixedPointsSemilatticeInf

variable {A : Type*} [SemilatticeInf A]

/-- The fixed-point type `A_j = {x : A // j x = x}` of a nucleus `j : Nucleus A`. -/
@[ext] structure FixedPoints (j : Nucleus A) where
  /-- Underlying element in `A`. -/
  val : A
  /-- Fixed-point equation `j val = val`. -/
  apply_val : j val = val

attribute [coe] FixedPoints.val

namespace FixedPoints

instance instCoeOut (j : Nucleus A) : CoeOut (FixedPoints j) A := ⟨FixedPoints.val⟩
@[simp] lemma coe_mk {j : Nucleus A} (a : A) (ha : j a = a) :
    ((⟨a, ha⟩ : FixedPoints j) : A) = a := rfl

theorem coe_injective {j : Nucleus A} : Function.Injective ((↑) : FixedPoints j → A) :=
  fun _ _ ↦ FixedPoints.ext

@[simp, norm_cast, grind =] lemma coe_inj {j : Nucleus A} {x y : FixedPoints j} :
    (x : A) = (y : A) ↔ x = y := coe_injective.eq_iff
@[simp, grind =] lemma apply_coe {j : Nucleus A} (x : FixedPoints j) : j (x : A) = (x : A) :=
  x.apply_val

instance instPartialOrder (j : Nucleus A) : PartialOrder (FixedPoints j) :=
  PartialOrder.lift FixedPoints.val coe_injective

@[simp, norm_cast, grind =] lemma coe_le_coe {j : Nucleus A} {x y : FixedPoints j} :
    (x : A) ≤ (y : A) ↔ x ≤ y := Iff.rfl
@[simp, norm_cast, grind =] lemma coe_lt_coe {j : Nucleus A} {x y : FixedPoints j} :
    (x : A) < (y : A) ↔ x < y := Iff.rfl
@[simp, grind =] lemma mk_le_mk {j : Nucleus A} {a b : A} {ha : j a = a} {hb : j b = b} :
    (⟨a, ha⟩ : FixedPoints j) ≤ ⟨b, hb⟩ ↔ a ≤ b := Iff.rfl

instance instMin (j : Nucleus A) : Min (FixedPoints j) where
  min x y := ⟨(x : A) ⊓ (y : A), by rw [j.map_inf, x.apply_coe, y.apply_coe]⟩

@[simp, norm_cast, grind =] lemma coe_inf {j : Nucleus A} (x y : FixedPoints j) :
    ((x ⊓ y : FixedPoints j) : A) = (x : A) ⊓ (y : A) := rfl

instance instSemilatticeInf (j : Nucleus A) : SemilatticeInf (FixedPoints j) :=
  coe_injective.semilatticeInf FixedPoints.val .rfl .rfl coe_inf

end FixedPoints

/-- Canonical projection `a ↦ ⟨j a, j.idempotent a⟩` onto the fixed points of `j`. -/
@[expose] def toFixedPoints (j : Nucleus A) (a : A) : FixedPoints j := ⟨j a, j.idempotent a⟩
theorem toFixedPoints_def (j : Nucleus A) (a : A) :
    toFixedPoints j a = ⟨j a, j.idempotent a⟩ := rfl
@[simp, grind =] lemma coe_toFixedPoints (j : Nucleus A) (a : A) :
    ((toFixedPoints j a : FixedPoints j) : A) = j a := rfl
@[simp, grind =] lemma toFixedPoints_coe (j : Nucleus A) (x : FixedPoints j) :
    toFixedPoints j (x : A) = x := FixedPoints.ext x.apply_coe

theorem toFixedPoints_surjective (j : Nucleus A) : Function.Surjective (toFixedPoints j) :=
  fun x ↦ ⟨(x : A), toFixedPoints_coe j x⟩

@[simp, grind =] lemma toFixedPoints_le_iff {j : Nucleus A} {a : A} {x : FixedPoints j} :
    toFixedPoints j a ≤ x ↔ a ≤ (x : A) :=
  ⟨j.le_apply.trans, fun h ↦ (j.monotone h).trans_eq x.apply_coe⟩

/-- Galois insertion between `toFixedPoints j` and the coercion `FixedPoints j → A`. -/
@[expose] def giFixedPoints (j : Nucleus A) : GaloisInsertion (toFixedPoints j) (↑) where
  choice a ha := ⟨a, ha.antisymm j.le_apply⟩
  gc _ _ := toFixedPoints_le_iff
  le_l_u _ := FixedPoints.coe_le_coe.mp j.le_apply
  choice_eq _ ha := FixedPoints.ext (j.le_apply.antisymm ha)

/-- Two nuclei on a meet-semilattice are equal if and only if they have the same fixed points. -/
theorem ext_fixedPoints {j k : Nucleus A} (h : ∀ x : A, j x = x ↔ k x = x) : j = k := by
  have hc := ClosureOperator.ext_isClosed j.toClosureOperator k.toClosureOperator h
  exact Nucleus.ext fun x ↦ DFunLike.congr_fun hc x

end FixedPointsSemilatticeInf

section FixedPointsCompleteLattice

variable {A : Type*} [CompleteLattice A]

namespace FixedPoints

instance instMax (j : Nucleus A) : Max (FixedPoints j) :=
  ⟨fun x y ↦ ⟨j ((x : A) ⊔ (y : A)), j.idempotent _⟩⟩
instance instTop (j : Nucleus A) : Top (FixedPoints j) := ⟨⟨⊤, map_top j⟩⟩
instance instBot (j : Nucleus A) : Bot (FixedPoints j) := ⟨⟨j ⊥, j.idempotent ⊥⟩⟩
instance instSupSet (j : Nucleus A) : SupSet (FixedPoints j) :=
  ⟨fun S ↦ ⟨j (sSup ((↑) '' S)), j.idempotent _⟩⟩
instance instInfSet (j : Nucleus A) : InfSet (FixedPoints j) :=
  ⟨fun S ↦ ⟨sInf ((↑) '' S), j.toClosureOperator.sInf_isClosed <| by
    rintro _ ⟨x, _, rfl⟩; exact x.apply_coe⟩⟩

@[simp, grind =] lemma coe_sup {j : Nucleus A} (x y : FixedPoints j) :
    ((x ⊔ y : FixedPoints j) : A) = j ((x : A) ⊔ (y : A)) := rfl
@[simp, norm_cast, grind =] lemma coe_top (j : Nucleus A) :
    ((⊤ : FixedPoints j) : A) = ⊤ := rfl
@[simp, grind =] lemma coe_bot (j : Nucleus A) : ((⊥ : FixedPoints j) : A) = j ⊥ := rfl
@[simp, grind =] lemma coe_sSup {j : Nucleus A} (S : Set (FixedPoints j)) :
    ((sSup S : FixedPoints j) : A) = j (sSup ((↑) '' S)) := rfl
@[simp, norm_cast, grind =] lemma coe_sInf {j : Nucleus A} (S : Set (FixedPoints j)) :
    ((sInf S : FixedPoints j) : A) = sInf ((↑) '' S) := rfl

/-- Complete lattice structure on `FixedPoints j`, extending `instSemilatticeInf`. -/
instance instCompleteLattice (j : Nucleus A) : CompleteLattice (FixedPoints j) where
  __ := instSemilatticeInf j
  sup := (· ⊔ ·); top := ⊤; bot := ⊥; sSup := sSup; sInf := sInf
  le_sup_left _ _ := coe_le_coe.mp (le_sup_left.trans j.le_apply)
  le_sup_right _ _ := coe_le_coe.mp (le_sup_right.trans j.le_apply)
  sup_le _ _ z h₁ h₂ := coe_le_coe.mp ((j.monotone (sup_le h₁ h₂)).trans_eq z.apply_coe)
  le_top _ := coe_le_coe.mp le_top
  bot_le x := coe_le_coe.mp ((j.monotone bot_le).trans_eq x.apply_coe)
  isLUB_sSup _ :=
    ⟨fun _ hx ↦ coe_le_coe.mp ((le_sSup (Set.mem_image_of_mem (↑) hx)).trans j.le_apply),
      fun y hy ↦ coe_le_coe.mp <|
        (j.monotone (sSup_le <| by rintro _ ⟨x, hx, rfl⟩; exact hy hx)).trans_eq y.apply_coe⟩
  isGLB_sInf _ := .of_image coe_le_coe (isGLB_sInf _)

@[simp, grind =] lemma coe_iSup {ι : Sort*} {j : Nucleus A} (f : ι → FixedPoints j) :
    ((⨆ i, f i : FixedPoints j) : A) = j (⨆ i, (f i : A)) := by
  rw [iSup, coe_sSup, ← Set.range_comp]; rfl

@[simp, norm_cast, grind =] lemma coe_iInf {ι : Sort*} {j : Nucleus A} (f : ι → FixedPoints j) :
    ((⨅ i, f i : FixedPoints j) : A) = ⨅ i, (f i : A) := by
  rw [iInf, coe_sInf, ← Set.range_comp]; rfl

end FixedPoints

/-- The surjective idiom/frame morphism `j* : FrameHom A (FixedPoints j)` sending `a ↦ j a`. -/
@[expose] def quotientHom (j : Nucleus A) : FrameHom A (FixedPoints j) where
  toFun := toFixedPoints j
  map_inf' _ _ := FixedPoints.ext j.map_inf
  map_top' := FixedPoints.ext (map_top j)
  map_sSup' s := FixedPoints.ext <| by
    rw [coe_toFixedPoints, FixedPoints.coe_sSup, ← Set.image_comp, sSup_eq_iSup, sSup_image]
    exact (j.toClosureOperator.closure_iSup₂_closure fun x (_ : x ∈ s) ↦ x).symm

/-- Unfolding formula for `PaperLib.Idiom.quotientHom`. -/
theorem quotientHom_def (j : Nucleus A) : ⇑(quotientHom j) = toFixedPoints j := rfl
@[simp, grind =] lemma quotientHom_apply (j : Nucleus A) (a : A) :
    quotientHom j a = toFixedPoints j a := rfl
@[simp, grind =] lemma coe_quotientHom_apply (j : Nucleus A) (a : A) :
    ((quotientHom j a : FixedPoints j) : A) = j a := rfl

/-- `PaperLib.Idiom.quotientHom j` is surjective. -/
theorem quotientHom_surjective (j : Nucleus A) : Function.Surjective (quotientHom j) :=
  toFixedPoints_surjective j

/-- `PaperLib.Idiom.quotientHom j` is an idiom quotient (`PaperLib.Idiom.IsIdiomQuotient`). -/
theorem isIdiomQuotient_quotientHom (j : Nucleus A) : IsIdiomQuotient (quotientHom j) :=
  quotientHom_surjective j

namespace FixedPoints

/-- For any nucleus `j` on a modular complete lattice `A`, `FixedPoints j` is modular. -/
instance instIsModularLattice [IsModularLattice A] (j : Nucleus A) :
    IsModularLattice (FixedPoints j) :=
  frameHom_isModularLattice_of_surjective (quotientHom_surjective j)

/-- For any nucleus `j` on an upper-continuous complete lattice `A`, `FixedPoints j` is upper
continuous. -/
instance instIsUpperContinuous [PaperLib.Order.IsUpperContinuous A] (j : Nucleus A) :
    PaperLib.Order.IsUpperContinuous (FixedPoints j) :=
  frameHom_isUpperContinuous_of_surjective (quotientHom_surjective j)

/-- For any nucleus `j` on an idiom `A`, `FixedPoints j` is an idiom. -/
instance instIsIdiom [IsIdiom A] (j : Nucleus A) : IsIdiom (FixedPoints j) :=
  frameHom_isIdiom_of_surjective (quotientHom_surjective j)

end FixedPoints

end FixedPointsCompleteLattice

/-! ### Prenuclei and directed joins of prenuclei -/

/-- A prenucleus on a meet-semilattice `A` is an inflationary binary-meet-preserving map `A → A`. -/
structure Prenucleus (A : Type*) [SemilatticeInf A] extends InfHom A A where
  /-- Every element is bounded above by its image under the prenucleus. -/
  le_apply' (x : A) : x ≤ toFun x

namespace Prenucleus

section SemilatticeInf

variable {A : Type*} [SemilatticeInf A]

/-- `FunLike` instance on `Prenucleus A`. -/
instance instFunLike : FunLike (Prenucleus A) A A where
  coe p := p.toFun
  coe_injective f g h := by obtain ⟨⟨_, _⟩, _⟩ := f; obtain ⟨⟨_, _⟩, _⟩ := g; congr

/-- `InfHomClass` instance on `Prenucleus A`. -/
instance instInfHomClass : InfHomClass (Prenucleus A) A A := ⟨fun p ↦ p.map_inf'⟩

@[simp, grind =] lemma toFun_eq_coe (p : Prenucleus A) : p.toFun = p := rfl
@[simp, grind =] lemma coe_toInfHom (p : Prenucleus A) : ⇑p.toInfHom = p := rfl
@[simp] lemma coe_mk (f : InfHom A A) (h) : ⇑(mk f h) = f := rfl
@[ext] theorem ext {p q : Prenucleus A} (h : ∀ x : A, p x = q x) : p = q := DFunLike.ext p q h

/-- A prenucleus is inflationary (`x ≤ p x`). -/
theorem le_apply (p : Prenucleus A) (x : A) : x ≤ p x := p.le_apply' x

/-- Every prenucleus is monotone. -/
theorem monotone (p : Prenucleus A) : Monotone p := OrderHomClass.mono p

/-- Every prenucleus is an inflationary operator (`Order.IsInflationaryOperator`). -/
theorem isInflationaryOperator (p : Prenucleus A) : Order.IsInflationaryOperator p :=
  ⟨p.monotone, p.le_apply⟩

/-- A prenucleus preserves binary meets. -/
theorem map_inf (p : Prenucleus A) (x y : A) : p (x ⊓ y) = p x ⊓ p y :=
  InfHomClass.map_inf p x y

/-- Pointwise partial order on `Prenucleus A`. -/
instance instPartialOrder : PartialOrder (Prenucleus A) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

@[simp, norm_cast, grind =]
lemma coe_le_coe {p q : Prenucleus A} : (p : A → A) ≤ q ↔ p ≤ q := Iff.rfl
@[simp, norm_cast, grind =]
lemma coe_lt_coe {p q : Prenucleus A} : (p : A → A) < q ↔ p < q := Iff.rfl

/-- Pointwise binary meet of prenuclei. -/
instance instMin : Min (Prenucleus A) where
  min p q :=
    { toFun := p ⊓ q
      map_inf' := fun x y ↦ by simp [p.map_inf, q.map_inf, inf_inf_inf_comm]
      le_apply' := fun x ↦ le_inf (p.le_apply x) (q.le_apply x) }

@[simp, norm_cast, grind =] lemma coe_inf (p q : Prenucleus A) : ⇑(p ⊓ q) = ⇑p ⊓ ⇑q := rfl
@[simp, grind =] lemma inf_apply (p q : Prenucleus A) (x : A) : (p ⊓ q) x = p x ⊓ q x := rfl

instance instSemilatticeInf : SemilatticeInf (Prenucleus A) :=
  DFunLike.coe_injective.semilatticeInf _ .rfl .rfl coe_inf

instance instOrderBot : OrderBot (Prenucleus A) where
  bot := { toFun := id, map_inf' := fun _ _ ↦ rfl, le_apply' := fun _ ↦ le_rfl }
  bot_le p x := p.le_apply x

@[simp, norm_cast, grind =] lemma coe_bot : ⇑(⊥ : Prenucleus A) = id := rfl
@[simp, grind =] lemma bot_apply (x : A) : (⊥ : Prenucleus A) x = x := rfl

/-- Composition `(p.comp q) x = p (q x)` of two prenuclei on `A`. -/
@[expose] def comp (p q : Prenucleus A) : Prenucleus A where
  toFun x := p (q x)
  map_inf' x y := by rw [q.map_inf, p.map_inf]
  le_apply' x := (q.le_apply x).trans (p.le_apply (q x))

/-- Unfolding formula for `Prenucleus.comp`. -/
theorem comp_def (p q : Prenucleus A) : ⇑(p.comp q) = p ∘ q := rfl
@[simp, grind =] lemma comp_apply (p q : Prenucleus A) (x : A) : p.comp q x = p (q x) := rfl

/-- Left factor is bounded above by the composition `p.comp q`. -/
theorem le_comp_left (p q : Prenucleus A) : p ≤ p.comp q := fun x ↦ p.monotone (q.le_apply x)

/-- Right factor is bounded above by the composition `p.comp q`. -/
theorem le_comp_right (p q : Prenucleus A) : q ≤ p.comp q := fun x ↦ p.le_apply (q x)

end SemilatticeInf

section OrderTop

variable {A : Type*} [SemilatticeInf A] [OrderTop A]

/-- Every prenucleus preserves `⊤`. -/
instance instTopHomClass : TopHomClass (Prenucleus A) A A := ⟨fun p ↦ top_unique (p.le_apply ⊤)⟩

/-- Top prenucleus sending every element to `⊤`. -/
instance instTop : Top (Prenucleus A) :=
  ⟨{ toFun := ⊤, map_inf' := fun _ _ ↦ by simp, le_apply' := fun _ ↦ le_top }⟩

@[simp, norm_cast, grind =] lemma coe_top : ⇑(⊤ : Prenucleus A) = ⊤ := rfl
@[simp, grind =] lemma top_apply (x : A) : (⊤ : Prenucleus A) x = ⊤ := rfl

/-- Bounded order structure on `Prenucleus A`. -/
instance instBoundedOrder : BoundedOrder (Prenucleus A) where
  bot_le p x := p.le_apply x
  le_top _ _ := le_top

end OrderTop

section CompleteLattice

variable {A : Type*} [CompleteLattice A]

/-- Pointwise arbitrary infimum of prenuclei on a complete lattice. -/
instance instInfSet : InfSet (Prenucleus A) where
  sInf S :=
    { toFun := fun x ↦ ⨅ p ∈ S, p x
      map_inf' := fun x y ↦ by
        simp only [InfHomClass.map_inf, le_antisymm_iff, le_inf_iff, le_iInf_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rintro p hp
        · exact iInf₂_le_of_le p hp inf_le_left
        · exact iInf₂_le_of_le p hp inf_le_right
        · exact ⟨inf_le_of_left_le <| iInf₂_le p hp, inf_le_of_right_le <| iInf₂_le p hp⟩
      le_apply' := fun x ↦ le_iInf₂ fun p _ ↦ p.le_apply x }

@[simp, grind =] lemma sInf_apply (S : Set (Prenucleus A)) (x : A) :
    sInf S x = ⨅ p ∈ S, p x := rfl
@[simp, grind =] lemma iInf_apply {ι : Sort*} (f : ι → Prenucleus A) (x : A) :
    (⨅ i, f i) x = ⨅ i, f i x := by rw [iInf, sInf_apply, iInf_range]

/-- Complete meet-semilattice structure on `Prenucleus A`. -/
instance instCompleteSemilatticeInf : CompleteSemilatticeInf (Prenucleus A) where
  isGLB_sInf _ :=
    ⟨by simp +contextual [mem_lowerBounds, ← coe_le_coe, Pi.le_def, iInf_le_iff],
      by simp +contextual [mem_lowerBounds, mem_upperBounds, ← coe_le_coe, Pi.le_def]⟩

/-- Complete lattice structure on `Prenucleus A`. -/
instance instCompleteLattice : CompleteLattice (Prenucleus A) where
  __ : SemilatticeInf (Prenucleus A) := inferInstance
  __ : OrderBot (Prenucleus A) := inferInstance
  __ : OrderTop (Prenucleus A) := inferInstance
  __ := completeLatticeOfCompleteSemilatticeInf (Prenucleus A)

/-- Pointwise supremum of a nonempty directed family of prenuclei on an upper-continuous complete
lattice is a prenucleus (and equals `sSup S` in `Prenucleus A`). -/
@[expose] def directedSup [PaperLib.Order.IsUpperContinuous A] {S : Set (Prenucleus A)}
    (hS : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) : Prenucleus A where
  toFun x := ⨆ p ∈ S, p x
  map_inf' x y := by
    have hxy : (⨆ p ∈ S, p x) ⊓ (⨆ p ∈ S, p y) = ⨆ p ∈ S, ⨆ q ∈ S, p x ⊓ q y := by
      have hpair := inf_sSup_pair_eq_directedOn (hdir.mono_comp fun _ _ h ↦ h x)
        (hdir.mono_comp fun _ _ h ↦ h y)
      simpa only [sSup_image, iSup_image] using hpair
    rw [hxy]
    refine le_antisymm
      (iSup₂_le fun p hp ↦
        (p.map_inf x y).trans_le (le_iSup₂_of_le p hp (le_iSup₂_of_le p hp le_rfl)))
      (iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_)
    obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
    exact (inf_le_inf (hpr x) (hqr y)).trans
      ((r.map_inf x y).symm.trans_le (le_iSup₂_of_le r hr le_rfl))
  le_apply' x := let ⟨p, hp⟩ := hS; (p.le_apply x).trans (le_iSup₂_of_le p hp le_rfl)

/-- Unfolding formula for `Prenucleus.directedSup`. -/
theorem directedSup_def [PaperLib.Order.IsUpperContinuous A] {S : Set (Prenucleus A)}
    (hS : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) :
    ⇑(directedSup hS hdir) = fun x ↦ ⨆ p ∈ S, p x := rfl

@[simp, grind =]
lemma directedSup_apply [PaperLib.Order.IsUpperContinuous A] {S : Set (Prenucleus A)}
    (hS : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) (x : A) :
    directedSup hS hdir x = ⨆ p ∈ S, p x := rfl

/-- `Prenucleus.directedSup hS hdir` equals `sSup S` in `Prenucleus A`. -/
theorem directedSup_eq_sSup [PaperLib.Order.IsUpperContinuous A] {S : Set (Prenucleus A)}
    (hS : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) : directedSup hS hdir = sSup S :=
  le_antisymm (fun _ ↦ iSup₂_le fun p hp ↦ (le_sSup hp : p ≤ sSup S) _)
    (sSup_le fun p hp _ ↦ le_iSup₂_of_le p hp le_rfl)

end CompleteLattice

end Prenucleus

section ToPrenucleus

variable {A : Type*} [SemilatticeInf A]

/-- Forgetful map sending a nucleus `j : Nucleus A` to its underlying prenucleus. -/
@[expose] def toPrenucleus (j : Nucleus A) : Prenucleus A := ⟨j.toInfHom, j.le_apply'⟩

/-- Unfolding formula for `PaperLib.Idiom.toPrenucleus`. -/
theorem toPrenucleus_def (j : Nucleus A) : ⇑(toPrenucleus j) = ⇑j := rfl
@[simp, grind =] lemma coe_toPrenucleus (j : Nucleus A) : ⇑(toPrenucleus j) = ⇑j := rfl
@[simp, grind =] lemma toPrenucleus_apply (j : Nucleus A) (x : A) :
    toPrenucleus j x = j x := rfl

/-- `PaperLib.Idiom.toPrenucleus` is injective. -/
theorem toPrenucleus_injective : Function.Injective (toPrenucleus : Nucleus A → Prenucleus A) :=
  fun _ _ h ↦ Nucleus.ext fun x ↦ DFunLike.congr_fun h x

@[simp, grind =] lemma toPrenucleus_le_toPrenucleus_iff {j k : Nucleus A} :
    toPrenucleus j ≤ toPrenucleus k ↔ j ≤ k := Iff.rfl
@[simp, grind =] lemma toPrenucleus_inj {j k : Nucleus A} :
    toPrenucleus j = toPrenucleus k ↔ j = k := toPrenucleus_injective.eq_iff
@[simp, grind =] lemma toPrenucleus_bot : toPrenucleus (⊥ : Nucleus A) = ⊥ := rfl
@[simp, grind =] lemma toPrenucleus_inf (j k : Nucleus A) :
    toPrenucleus (j ⊓ k) = toPrenucleus j ⊓ toPrenucleus k := rfl

end ToPrenucleus

/-! ### Simmons's interval-preserving nucleus `PaperLib.Idiom.chi` and collapsing nuclei -/

section ChiUpperContinuous

private lemma nonempty_prenuclei_inf_le {A : Type*} [CompleteLattice A] (a b : A) :
    {q : Prenucleus A | q a ⊓ b ≤ a}.Nonempty := ⟨⊥, by simp⟩

private lemma comp_mem_prenuclei_inf_le {A : Type*} [CompleteLattice A] {a b : A}
    {p q : Prenucleus A} (hp : p a ⊓ b ≤ a) (hq : q a ⊓ b ≤ a) : (p.comp q) a ⊓ b ≤ a := by
  have h₁ : p (q a) ⊓ b ≤ p a :=
    calc p (q a) ⊓ b ≤ p (q a) ⊓ p b := inf_le_inf_left _ (p.le_apply b)
      _ = p (q a ⊓ b) := (p.map_inf (q a) b).symm
      _ ≤ p a := p.monotone hq
  exact (le_inf h₁ inf_le_right).trans hp

private lemma directedOn_prenuclei_inf_le {A : Type*} [CompleteLattice A] (a b : A) :
    DirectedOn (· ≤ ·) {q : Prenucleus A | q a ⊓ b ≤ a} :=
  fun p hp q hq ↦ ⟨p.comp q, comp_mem_prenuclei_inf_le hp hq, p.le_comp_left q, p.le_comp_right q⟩

variable {A : Type*} [CompleteLattice A] [PaperLib.Order.IsUpperContinuous A]

/-- Simmons's interval-preserving nucleus `χ(a, b)` on an upper-continuous complete lattice `A`: the
largest nucleus (and largest prenucleus) `j` satisfying `j a ⊓ b ≤ a` (equivalently `j a ⊓ b = a`
whenever `a ≤ b`). -/
@[expose] def chi (a b : A) : Nucleus A where
  toFun x := ⨆ q ∈ {q : Prenucleus A | q a ⊓ b ≤ a}, q x
  map_inf' x y := by
    exact (Prenucleus.directedSup (nonempty_prenuclei_inf_le a b)
      (directedOn_prenuclei_inf_le a b)).map_inf x y
  le_apply' x := by
    exact (Prenucleus.directedSup (nonempty_prenuclei_inf_le a b)
      (directedOn_prenuclei_inf_le a b)).le_apply x
  idempotent' _ := by
    let S : Set (Prenucleus A) := {q : Prenucleus A | q a ⊓ b ≤ a}
    let χ₀ : Prenucleus A :=
      Prenucleus.directedSup (nonempty_prenuclei_inf_le a b) (directedOn_prenuclei_inf_le a b)
    have hsup : (⨆ q ∈ S, q a) ⊓ b = ⨆ q ∈ S, q a ⊓ b := by
      simpa only [sSup_image, iSup_image] using sSup_inf_directed_eq
        ((directedOn_prenuclei_inf_le a b).mono_comp fun _ _ h ↦ h a) b
    have hχ₀ : χ₀ ∈ S := by
      change (⨆ q ∈ S, q a) ⊓ b ≤ a; rw [hsup]; exact iSup₂_le fun _ hq ↦ hq
    exact le_iSup₂_of_le (χ₀.comp χ₀) (comp_mem_prenuclei_inf_le hχ₀ hχ₀) le_rfl

/-- Explicit pointwise supremum formula for `PaperLib.Idiom.chi`. -/
theorem chi_def (a b : A) :
    ⇑(chi a b) = fun x ↦ ⨆ q ∈ {q : Prenucleus A | q a ⊓ b ≤ a}, q x := rfl

/-- Pointwise evaluation formula for `PaperLib.Idiom.chi` as a supremum over prenuclei. -/
theorem chi_apply (a b x : A) : chi a b x = ⨆ q ∈ {q : Prenucleus A | q a ⊓ b ≤ a}, q x := rfl

/-- Fundamental inequality `chi a b a ⊓ b ≤ a` for `PaperLib.Idiom.chi`. -/
theorem chi_apply_inf_le (a b : A) : chi a b a ⊓ b ≤ a := by
  rw [chi_apply]
  have hsup : (⨆ q ∈ {q : Prenucleus A | q a ⊓ b ≤ a}, q a) ⊓ b =
      ⨆ q ∈ {q : Prenucleus A | q a ⊓ b ≤ a}, q a ⊓ b := by
    simpa only [sSup_image, iSup_image] using sSup_inf_directed_eq
      ((directedOn_prenuclei_inf_le a b).mono_comp fun _ _ h ↦ h a) b
  rw [hsup]; exact iSup₂_le fun _ hq ↦ hq

/-- Universal property of `PaperLib.Idiom.chi` with respect to prenuclei. -/
@[simp, grind =]
theorem prenucleus_le_chi_iff {p : Prenucleus A} {a b : A} :
    p ≤ toPrenucleus (chi a b) ↔ p a ⊓ b ≤ a :=
  ⟨fun h ↦ (inf_le_inf_right b (h a)).trans (chi_apply_inf_le a b),
    fun hp _ ↦ le_iSup₂_of_le p hp le_rfl⟩

/-- Universal property of `PaperLib.Idiom.chi`: `j ≤ chi a b` if and only if `j a ⊓ b ≤ a`. -/
@[simp, grind =]
theorem le_chi_iff {j : Nucleus A} {a b : A} : j ≤ chi a b ↔ j a ⊓ b ≤ a := by
  rw [← toPrenucleus_le_toPrenucleus_iff, prenucleus_le_chi_iff, toPrenucleus_apply]

/-- For an interval `a ≤ b`, `chi a b a ⊓ b = a`. -/
theorem chi_apply_inf_eq {a b : A} (hab : a ≤ b) : chi a b a ⊓ b = a :=
  le_antisymm (chi_apply_inf_le a b) (le_inf Nucleus.le_apply hab)

/-- For an interval `a ≤ b`, `j ≤ chi a b` holds if and only if `j a ⊓ b = a`. -/
theorem le_chi_iff_of_le {j : Nucleus A} {a b : A} (hab : a ≤ b) :
    j ≤ chi a b ↔ j a ⊓ b = a :=
  le_chi_iff.trans ⟨fun h ↦ le_antisymm h (le_inf Nucleus.le_apply hab), le_of_eq⟩

@[simp, grind =] theorem chi_top_apply_self (a : A) : chi a ⊤ a = a := by
  simpa using chi_apply_inf_eq (le_top : a ≤ ⊤)

/-- Universal property of `chi a ⊤`: `j ≤ chi a ⊤` if and only if `j a = a`. -/
theorem le_chi_top_iff {j : Nucleus A} {a : A} : j ≤ chi a ⊤ ↔ j a = a := by
  simpa using le_chi_iff_of_le (j := j) (le_top : a ≤ ⊤)

/-- Universal property of `chi a ⊤` for prenuclei: `p ≤ toPrenucleus (chi a ⊤) ↔ p a = a`. -/
theorem prenucleus_le_chi_top_iff {p : Prenucleus A} {a : A} :
    p ≤ toPrenucleus (chi a ⊤) ↔ p a = a := by
  rw [prenucleus_le_chi_iff, inf_top_eq]
  exact ⟨fun h ↦ le_antisymm h (p.le_apply a), le_of_eq⟩

/-- Whenever `b ≤ a`, `chi a b = ⊤`. -/
theorem chi_eq_top_of_le {a b : A} (hba : b ≤ a) : chi a b = ⊤ :=
  top_unique <| le_chi_iff.mpr (inf_le_right.trans hba)

@[simp, grind =] theorem chi_self (a : A) : chi a a = ⊤ := chi_eq_top_of_le le_rfl
@[simp, grind =] theorem chi_top_left (b : A) : chi ⊤ b = ⊤ := chi_eq_top_of_le le_top

/-- `PaperLib.Idiom.chi` is antitone in its second argument. -/
theorem chi_anti_right {a b c : A} (hbc : b ≤ c) : chi a c ≤ chi a b :=
  le_chi_iff.mpr <| (inf_le_inf_left _ hbc).trans (chi_apply_inf_le a c)

/-- Transitivity inequality `chi a b ⊓ chi b c ≤ chi a c` for `a ≤ b`. -/
theorem chi_inf_chi_le {a b c : A} (hab : a ≤ b) : chi a b ⊓ chi b c ≤ chi a c := by
  rw [le_chi_iff]
  calc (chi a b a ⊓ chi b c a) ⊓ c = chi a b a ⊓ (chi b c a ⊓ c) := inf_assoc _ _ _
    _ ≤ chi a b a ⊓ (chi b c b ⊓ c) :=
      inf_le_inf_left _ (inf_le_inf_right c (Nucleus.monotone hab))
    _ ≤ chi a b a ⊓ b := inf_le_inf_left _ (chi_apply_inf_le b c)
    _ ≤ a := chi_apply_inf_le a b

/-- Directed-join identity `chi a (sSup X) = ⨅ x ∈ X, chi a x` for any directed `X : Set A`. -/
theorem chi_sSup_of_directedOn (a : A) {X : Set A} (hdir : DirectedOn (· ≤ ·) X) :
    chi a (sSup X) = ⨅ x ∈ X, chi a x := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ chi_anti_right (le_sSup hx)) ?_
  rw [le_chi_iff, inf_sSup_directed_eq _ hdir]
  exact iSup₂_le fun x hx ↦ le_chi_iff.mp (iInf₂_le x hx)

/-- Essential-subinterval invariance of `PaperLib.Idiom.chi`: if `a ≤ x ≤ b` and `x` is essential
in `[a, b]`, then `chi a x = chi a b`. -/
theorem chi_eq_of_essential {a x b : A} (hax : a ≤ x) (hxb : x ≤ b)
    (hess : ∀ y : A, a ≤ y → y ≤ b → x ⊓ y = a → y = a) : chi a x = chi a b := by
  refine le_antisymm ?_ (chi_anti_right hxb)
  rw [le_chi_iff_of_le (hax.trans hxb)]
  refine hess (chi a x a ⊓ b) (le_inf Nucleus.le_apply (hax.trans hxb)) inf_le_right ?_
  calc x ⊓ (chi a x a ⊓ b) = chi a x a ⊓ (x ⊓ b) := by ac_rfl
    _ = chi a x a ⊓ x := by rw [inf_eq_left.mpr hxb]
    _ = a := chi_apply_inf_eq hax

/-- Every nucleus `j` on an upper-continuous complete lattice is the infimum of `chi a b` over all
pairs with `j ≤ chi a b`. -/
theorem eq_iInf_chi (j : Nucleus A) : j = ⨅ (a : A) (b : A) (_ : j ≤ chi a b), chi a b := by
  refine le_antisymm (le_iInf₂ fun _ _ ↦ le_iInf fun h ↦ h) (fun x ↦ ?_)
  set k : Nucleus A := ⨅ (a : A) (b : A) (_ : j ≤ chi a b), chi a b
  have hj : j ≤ chi (j x ⊓ k x) (k x) := le_chi_iff.mpr
    (by rw [Nucleus.map_inf, Nucleus.idempotent, inf_assoc, inf_eq_right.mpr Nucleus.le_apply])
  have hk_le : k ≤ chi (j x ⊓ k x) (k x) := iInf₂_le_of_le (j x ⊓ k x) (k x) (iInf_le _ hj)
  have hkx : k x ≤ chi (j x ⊓ k x) (k x) (j x ⊓ k x) :=
    (le_inf ((hk_le x).trans (Nucleus.monotone Nucleus.le_apply)) Nucleus.le_apply).trans_eq
      Nucleus.map_inf.symm
  exact ((le_inf hkx le_rfl).trans (chi_apply_inf_le (j x ⊓ k x) (k x))).trans inf_le_left

/-- Every nucleus `j` on an upper-continuous complete lattice is the infimum of `chi a ⊤` over its
fixed points `j a = a`. -/
theorem eq_iInf_chi_top (j : Nucleus A) : j = ⨅ (a : A) (_ : j a = a), chi a ⊤ := by
  refine le_antisymm (le_iInf₂ fun _ ha ↦ le_chi_top_iff.mpr ha) (fun x ↦ ?_)
  have hle : (⨅ (a : A) (_ : j a = a), chi a ⊤) ≤ chi (j x) ⊤ :=
    iInf_le_of_le (j x) (iInf_le _ (j.idempotent x))
  exact (hle x).trans ((Nucleus.monotone Nucleus.le_apply).trans_eq (chi_top_apply_self (j x)))

end ChiUpperContinuous

section ChiIdiom

variable {A : Type*} [CompleteLattice A] [IsIdiom A]

/-- Diamond similarity invariance of `PaperLib.Idiom.chi` in an idiom:
`chi (l ⊓ r) r = chi l (l ⊔ r)`. -/
theorem chi_inf_left_eq_chi_sup_right (l r : A) : chi (l ⊓ r) r = chi l (l ⊔ r) := by
  apply le_antisymm
  · rw [le_chi_iff]
    have hmod : chi (l ⊓ r) r l ⊓ (l ⊔ r) = l ⊔ (r ⊓ chi (l ⊓ r) r l) := by
      rw [inf_comm, sup_inf_assoc_of_le r Nucleus.le_apply]
    rw [hmod]
    refine sup_le le_rfl ?_
    have h₁ : r ⊓ chi (l ⊓ r) r l = chi (l ⊓ r) r (l ⊓ r) ⊓ r := by
      rw [Nucleus.map_inf, inf_comm r, inf_assoc, inf_eq_right.mpr Nucleus.le_apply]
    exact (h₁.trans_le (chi_apply_inf_le (l ⊓ r) r)).trans inf_le_left
  · rw [le_chi_iff]
    have h₂ : chi l (l ⊔ r) (l ⊓ r) ⊓ r = chi l (l ⊔ r) l ⊓ r := by
      rw [Nucleus.map_inf, inf_assoc, inf_eq_right.mpr Nucleus.le_apply]
    exact h₂.trans_le (le_inf
      ((inf_le_inf_left _ le_sup_right).trans (chi_apply_inf_le l (l ⊔ r))) inf_le_right)

/-- Symmetric diamond similarity invariance of `PaperLib.Idiom.chi` in an idiom:
`chi (l ⊓ r) l = chi r (l ⊔ r)`. -/
theorem chi_inf_right_eq_chi_sup_left (l r : A) : chi (l ⊓ r) l = chi r (l ⊔ r) := by
  rw [inf_comm, sup_comm, chi_inf_left_eq_chi_sup_right]

/-- Binary independent-join identity for `PaperLib.Idiom.chi` in an idiom: if `a ≤ x₁`, `a ≤ x₂`,
and `x₁ ⊓ x₂ = a`, then `chi a (x₁ ⊔ x₂) = chi a x₁ ⊓ chi a x₂`. -/
theorem chi_sup_of_inf_eq {a x₁ x₂ : A} (hx₁ : a ≤ x₁) (hx₂ : a ≤ x₂) (h : x₁ ⊓ x₂ = a) :
    chi a (x₁ ⊔ x₂) = chi a x₁ ⊓ chi a x₂ := by
  refine le_antisymm (le_inf (chi_anti_right le_sup_left) (chi_anti_right le_sup_right)) ?_
  set j : Nucleus A := chi a x₁ ⊓ chi a x₂
  have hj₁ : j a ⊓ x₁ = a := (le_chi_iff_of_le hx₁).mp inf_le_left
  have hj₂ : j a ⊓ x₂ = a := (le_chi_iff_of_le hx₂).mp inf_le_right
  rw [le_chi_iff_of_le (hx₁.trans le_sup_left)]
  set w : A := j a ⊓ (x₁ ⊔ x₂)
  have hj_wx₁ : j (w ⊔ x₁) = j x₁ :=
    le_antisymm
      ((j.monotone (sup_le (inf_le_left.trans (j.monotone hx₁)) Nucleus.le_apply)).trans_eq
        (j.idempotent x₁))
      (j.monotone le_sup_right)
  have hz_le_ja : (w ⊔ x₁) ⊓ x₂ ≤ j a :=
    calc (w ⊔ x₁) ⊓ x₂ ≤ j ((w ⊔ x₁) ⊓ x₂) := Nucleus.le_apply
      _ = j (w ⊔ x₁) ⊓ j x₂ := j.map_inf
      _ = j x₁ ⊓ j x₂ := by rw [hj_wx₁]
      _ = j a := by rw [← j.map_inf, h]
  have hz_eq_a : (w ⊔ x₁) ⊓ x₂ = a :=
    le_antisymm ((le_inf hz_le_ja inf_le_right).trans_eq hj₂)
      (le_inf (hx₁.trans le_sup_right) hx₂)
  have hwx₁_eq : w ⊔ x₁ = x₁ :=
    calc w ⊔ x₁ = (x₁ ⊔ x₂) ⊓ (w ⊔ x₁) :=
        (inf_eq_right.mpr (sup_le inf_le_right le_sup_left)).symm
      _ = x₁ ⊔ (x₂ ⊓ (w ⊔ x₁)) := sup_inf_assoc_of_le x₂ le_sup_right
      _ = x₁ := by rw [inf_comm x₂, hz_eq_a, sup_eq_left.mpr hx₁]
  exact le_antisymm ((le_inf inf_le_left (le_sup_left.trans_eq hwx₁_eq)).trans_eq hj₁)
    (le_inf Nucleus.le_apply (hx₁.trans le_sup_left))

end ChiIdiom

namespace Prenucleus

section IdempotentClosure

variable {A : Type*} [CompleteLattice A] [PaperLib.Order.IsUpperContinuous A]

/-- The ordinal-free idempotent closure `p^∞ : Nucleus A` of a prenucleus `p : Prenucleus A` on an
upper-continuous complete lattice, defined as `sInf ((fun a ↦ chi a ⊤) '' {a | p a = a})`
and agreeing pointwise with `Order.closureFixedPoint p`. -/
@[expose] def idempotentClosure (p : Prenucleus A) : Nucleus A :=
  sInf ((fun a : A ↦ chi a ⊤) '' {a : A | p a = a})

/-- Unfolding formula for `Prenucleus.idempotentClosure`. -/
theorem idempotentClosure_def (p : Prenucleus A) :
    p.idempotentClosure = sInf ((fun a : A ↦ chi a ⊤) '' {a : A | p a = a}) := rfl

/-- Indexed-infimum representation of `Prenucleus.idempotentClosure`. -/
theorem idempotentClosure_eq_biInf_chi_top (p : Prenucleus A) :
    p.idempotentClosure = ⨅ (a : A) (_ : p a = a), chi a ⊤ := sInf_image

/-- Every prenucleus is bounded above by its idempotent closure `p.idempotentClosure`. -/
theorem le_idempotentClosure (p : Prenucleus A) : p ≤ toPrenucleus p.idempotentClosure := by
  intro x; rw [toPrenucleus_apply, idempotentClosure_def, Nucleus.sInf_apply]
  refine le_iInf₂ ?_; rintro _ ⟨a, ha, rfl⟩; exact (prenucleus_le_chi_top_iff.mpr ha) x

/-- Pointwise agreement of `p.idempotentClosure` with `Order.closureFixedPoint p`. -/
theorem idempotentClosure_apply_eq_closureFixedPoint (p : Prenucleus A) (x : A) :
    p.idempotentClosure x = Order.closureFixedPoint p x := by
  refine le_antisymm ?_ (Order.closureFixedPoint_le p.idempotentClosure.le_apply
    ((p.le_idempotentClosure (p.idempotentClosure x)).trans_eq
      (p.idempotentClosure.idempotent x)))
  rw [p.isInflationaryOperator.closureFixedPoint_eq_sInf_fixed]
  exact le_sInf fun a ⟨hxa, ha⟩ ↦
    ((sInf_le (Set.mem_image_of_mem _ ha) : p.idempotentClosure ≤ chi a ⊤) x).trans
      (((chi a ⊤).monotone hxa).trans_eq (chi_top_apply_self a))

/-- Explicit `sInf` formula for `p.idempotentClosure x` over `p`-fixed points above `x`. -/
theorem idempotentClosure_apply (p : Prenucleus A) (x : A) :
    p.idempotentClosure x = sInf {a : A | x ≤ a ∧ p a = a} :=
  (p.idempotentClosure_apply_eq_closureFixedPoint x).trans
    (p.isInflationaryOperator.closureFixedPoint_eq_sInf_fixed x)

/-- Fixed points of `p.idempotentClosure` coincide with fixed points of `p`. -/
@[simp]
theorem idempotentClosure_apply_eq_self_iff (p : Prenucleus A) {a : A} :
    p.idempotentClosure a = a ↔ p a = a := by
  rw [idempotentClosure_apply_eq_closureFixedPoint,
    p.isInflationaryOperator.closureFixedPoint_eq_self_iff]

/-- Galois adjunction making `Prenucleus.idempotentClosure` the least nucleus above `p`. -/
@[simp, grind =]
theorem idempotentClosure_le_iff {p : Prenucleus A} {j : Nucleus A} :
    p.idempotentClosure ≤ j ↔ p ≤ toPrenucleus j :=
  ⟨fun h ↦ p.le_idempotentClosure.trans (toPrenucleus_le_toPrenucleus_iff.mpr h),
    fun h x ↦ (p.idempotentClosure_apply x).trans_le <|
      sInf_le ⟨j.le_apply, le_antisymm ((h (j x)).trans_eq (j.idempotent x)) (p.le_apply (j x))⟩⟩

@[simp]
theorem idempotentClosure_toPrenucleus (j : Nucleus A) :
    (toPrenucleus j).idempotentClosure = j :=
  le_antisymm (idempotentClosure_le_iff.mpr le_rfl)
    (fun x ↦ (toPrenucleus j).le_idempotentClosure x)

end IdempotentClosure

end Prenucleus

section Collapse

variable {A : Type*} [CompleteLattice A]

/-- The least nucleus `ξ_C` collapsing every interval `I ∈ C` (`I.snd ≤ j I.fst`). -/
@[expose] def collapseSet (C : Set (NonemptyInterval A)) : Nucleus A :=
  sInf {j : Nucleus A | ∀ I ∈ C, I.snd ≤ j I.fst}

/-- Unfolding formula for `PaperLib.Idiom.collapseSet`. -/
theorem collapseSet_def (C : Set (NonemptyInterval A)) :
    collapseSet C = sInf {j : Nucleus A | ∀ I ∈ C, I.snd ≤ j I.fst} := rfl

/-- Universal property of `PaperLib.Idiom.collapseSet`: `collapseSet C ≤ j` iff `j` collapses every
interval in `C`. -/
@[grind =]
theorem collapseSet_le_iff {C : Set (NonemptyInterval A)} {j : Nucleus A} :
    collapseSet C ≤ j ↔ ∀ I ∈ C, I.snd ≤ j I.fst :=
  ⟨fun h I hI ↦
    (by rw [collapseSet_def, Nucleus.sInf_apply]; exact le_iInf₂ fun _ hk ↦ hk I hI :
      I.snd ≤ collapseSet C I.fst).trans (h I.fst),
    fun h ↦ sInf_le h⟩

/-- For every `I ∈ C`, `collapseSet C` collapses `I` (`I.snd ≤ collapseSet C I.fst`). -/
theorem le_collapseSet_apply {C : Set (NonemptyInterval A)} {I : NonemptyInterval A}
    (hI : I ∈ C) : I.snd ≤ collapseSet C I.fst := collapseSet_le_iff.mp le_rfl I hI

@[simp, grind =]
theorem collapseSet_empty : collapseSet (∅ : Set (NonemptyInterval A)) = ⊥ :=
  le_bot_iff.mp (collapseSet_le_iff.mpr (by simp))

/-- `PaperLib.Idiom.collapseSet` is monotone with respect to inclusion of interval sets. -/
theorem collapseSet_mono {C₁ C₂ : Set (NonemptyInterval A)} (h : C₁ ⊆ C₂) :
    collapseSet C₁ ≤ collapseSet C₂ :=
  collapseSet_le_iff.mpr fun _ hI ↦ le_collapseSet_apply (h hI)

/-- The least nucleus `ξ(a, b)` collapsing the pair `(a, b)` (`b ≤ j a`). -/
@[expose] def collapse (a b : A) : Nucleus A := sInf {j : Nucleus A | b ≤ j a}

/-- Unfolding formula for `PaperLib.Idiom.collapse`. -/
theorem collapse_def (a b : A) : collapse a b = sInf {j : Nucleus A | b ≤ j a} := rfl

/-- Universal property of `PaperLib.Idiom.collapse`: `collapse a b ≤ j ↔ b ≤ j a`. -/
@[simp, grind =]
theorem collapse_le_iff {a b : A} {j : Nucleus A} : collapse a b ≤ j ↔ b ≤ j a :=
  ⟨fun h ↦ (by rw [collapse_def, Nucleus.sInf_apply]; exact le_iInf₂ fun _ hk ↦ hk :
    b ≤ collapse a b a).trans (h a), fun h ↦ sInf_le h⟩

/-- `collapse a b` sends `a` above `b`. -/
theorem le_collapse_apply (a b : A) : b ≤ collapse a b a := collapse_le_iff.mp le_rfl

/-- For `a ≤ b`, `collapse a b` agrees with `collapseSet {⟨(a, b), hab⟩}`. -/
theorem collapse_eq_collapseSet_singleton {a b : A} (hab : a ≤ b) :
    collapse a b = collapseSet {⟨(a, b), hab⟩} := by
  let I : NonemptyInterval A := ⟨(a, b), hab⟩
  exact le_antisymm (collapse_le_iff.mpr <| le_collapseSet_apply (I := I) (Set.mem_singleton I))
    (collapseSet_le_iff.mpr <| by rintro _ rfl; exact le_collapse_apply a b)

/-- Whenever `b ≤ a`, `collapse a b = ⊥`. -/
theorem collapse_eq_bot_of_le {a b : A} (hba : b ≤ a) : collapse a b = ⊥ :=
  le_bot_iff.mp (collapse_le_iff.mpr hba)

@[simp, grind =] theorem collapse_self (a : A) : collapse a a = ⊥ := collapse_eq_bot_of_le le_rfl

/-- `collapseSet C` equals the supremum of `collapse I.fst I.snd` over `I ∈ C`. -/
theorem collapseSet_eq_biSup_collapse (C : Set (NonemptyInterval A)) :
    collapseSet C = ⨆ I ∈ C, collapse I.fst I.snd :=
  le_antisymm (collapseSet_le_iff.mpr fun I hI ↦ collapse_le_iff.mp (le_iSup₂_of_le I hI le_rfl))
    (iSup₂_le fun _ hI ↦ collapse_le_iff.mpr (le_collapseSet_apply hI))

/-- Every nucleus `j` is the supremum of `collapse a b` over all pairs `(a, b)` with `b ≤ j a`. -/
theorem eq_biSup_collapse (j : Nucleus A) :
    j = ⨆ (a : A) (b : A) (_ : b ≤ j a), collapse a b := by
  refine le_antisymm (fun x ↦ ?_) (iSup₂_le fun a b ↦ iSup_le fun h ↦ collapse_le_iff.mpr h)
  have hle : collapse x (j x) ≤ ⨆ (a : A) (b : A) (_ : b ≤ j a), collapse a b :=
    le_iSup₂_of_le x (j x) (le_iSup_of_le le_rfl le_rfl)
  exact (le_collapse_apply x (j x)).trans (hle x)

end Collapse

/-! ### Interval classes, `DivisionSet A`, Simmons's isomorphism, and the nucleus frame -/

section IntervalClasses

/-- A set `S` of nonempty intervals in a lattice `A` is abstract if it is nonempty and closed under
diamond similarity (`[l ⊓ r, r] ∈ S ↔ [l, l ⊔ r] ∈ S`). -/
@[expose] def IsAbstractIntervalSet {A : Type*} [Lattice A] (S : Set (NonemptyInterval A)) : Prop :=
  S.Nonempty ∧ ∀ l r : A, ⟨(l ⊓ r, r), inf_le_right⟩ ∈ S ↔ ⟨(l, l ⊔ r), le_sup_left⟩ ∈ S

theorem isAbstractIntervalSet_def {A : Type*} [Lattice A] (S : Set (NonemptyInterval A)) :
    IsAbstractIntervalSet S =
      (S.Nonempty ∧ ∀ l r : A, ⟨(l ⊓ r, r), inf_le_right⟩ ∈ S ↔ ⟨(l, l ⊔ r), le_sup_left⟩ ∈ S) :=
  rfl
@[grind =] lemma isAbstractIntervalSet_iff {A : Type*} [Lattice A]
    {S : Set (NonemptyInterval A)} : IsAbstractIntervalSet S ↔
      S.Nonempty ∧ ∀ l r : A, ⟨(l ⊓ r, r), inf_le_right⟩ ∈ S ↔ ⟨(l, l ⊔ r), le_sup_left⟩ ∈ S :=
  Iff.rfl

/-- Symmetric diamond similarity invariance `[l ⊓ r, l] ∈ S ↔ [r, l ⊔ r] ∈ S` for abstract sets. -/
theorem IsAbstractIntervalSet.inf_left_mem_iff_sup_right_mem {A : Type*} [Lattice A]
    {S : Set (NonemptyInterval A)} (hS : IsAbstractIntervalSet S) (l r : A) :
    ⟨(l ⊓ r, l), inf_le_left⟩ ∈ S ↔ ⟨(r, l ⊔ r), le_sup_right⟩ ∈ S := by
  simpa [inf_comm, sup_comm] using hS.2 r l

/-- A set `S` of nonempty intervals in a lattice `A` is basic if it is abstract and downward closed
under subintervals (`J ≤ I → I ∈ S → J ∈ S`). -/
@[expose] def IsBasicIntervalSet {A : Type*} [Lattice A] (S : Set (NonemptyInterval A)) : Prop :=
  IsAbstractIntervalSet S ∧ ∀ ⦃I J : NonemptyInterval A⦄, J ≤ I → I ∈ S → J ∈ S

theorem isBasicIntervalSet_def {A : Type*} [Lattice A] (S : Set (NonemptyInterval A)) :
    IsBasicIntervalSet S =
      (IsAbstractIntervalSet S ∧ ∀ ⦃I J : NonemptyInterval A⦄, J ≤ I → I ∈ S → J ∈ S) := rfl
@[grind =] lemma isBasicIntervalSet_iff {A : Type*} [Lattice A]
    {S : Set (NonemptyInterval A)} : IsBasicIntervalSet S ↔
      IsAbstractIntervalSet S ∧ ∀ ⦃I J : NonemptyInterval A⦄, J ≤ I → I ∈ S → J ∈ S := Iff.rfl

private lemma mk_eq_of_eq {A : Type*} [LE A] {a₁ b₁ a₂ b₂ : A} {h₁ : a₁ ≤ b₁} {h₂ : a₂ ≤ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (⟨(a₁, b₁), h₁⟩ : NonemptyInterval A) = ⟨(a₂, b₂), h₂⟩ := by subst ha; subst hb; rfl

/-- Every basic interval set contains every degenerate interval `NonemptyInterval.pure a = [a, a]`.
-/
theorem IsBasicIntervalSet.pure_mem {A : Type*} [Lattice A] {S : Set (NonemptyInterval A)}
    (hS : IsBasicIntervalSet S) (a : A) : NonemptyInterval.pure a ∈ S := by
  obtain ⟨⟨⟨I₀, hI₀⟩, hsim⟩, hsub⟩ := hS
  let u : A := I₀.fst
  have hu : NonemptyInterval.pure u ∈ S :=
    hsub (I := I₀) (J := NonemptyInterval.pure u) ⟨le_rfl, I₀.fst_le_snd⟩ hI₀
  have h₁ : (⟨(u, u ⊔ (u ⊓ a)), le_sup_left⟩ : NonemptyInterval A) = NonemptyInterval.pure u :=
    mk_eq_of_eq rfl sup_inf_self
  have h₂ : (⟨(u ⊓ (u ⊓ a), u ⊓ a), inf_le_right⟩ : NonemptyInterval A) =
      NonemptyInterval.pure (u ⊓ a) := mk_eq_of_eq (by rw [← inf_assoc, inf_idem]) rfl
  have hua : NonemptyInterval.pure (u ⊓ a) ∈ S := h₂ ▸ (hsim u (u ⊓ a)).mpr (h₁.symm ▸ hu)
  have h₃ : (⟨(a ⊓ (u ⊓ a), u ⊓ a), inf_le_right⟩ : NonemptyInterval A) =
      NonemptyInterval.pure (u ⊓ a) := mk_eq_of_eq (by rw [inf_comm a, inf_assoc, inf_idem]) rfl
  have h₄ : (⟨(a, a ⊔ (u ⊓ a)), le_sup_left⟩ : NonemptyInterval A) = NonemptyInterval.pure a :=
    mk_eq_of_eq rfl (by rw [inf_comm, sup_inf_self])
  exact h₄ ▸ (hsim a (u ⊓ a)).mp (h₃.symm ▸ hua)

/-- A basic interval set `S` is a congruence set if it is closed under abutting intervals
(`[a, b] ∈ S → [b, c] ∈ S → [a, c] ∈ S`). -/
@[expose]
def IsCongruenceIntervalSet {A : Type*} [Lattice A] (S : Set (NonemptyInterval A)) : Prop :=
  IsBasicIntervalSet S ∧ ∀ ⦃a b c : A⦄ (hab : a ≤ b) (hbc : b ≤ c),
    ⟨(a, b), hab⟩ ∈ S → ⟨(b, c), hbc⟩ ∈ S → ⟨(a, c), hab.trans hbc⟩ ∈ S

theorem isCongruenceIntervalSet_def {A : Type*} [Lattice A] (S : Set (NonemptyInterval A)) :
    IsCongruenceIntervalSet S = (IsBasicIntervalSet S ∧ ∀ ⦃a b c : A⦄ (hab : a ≤ b) (hbc : b ≤ c),
      ⟨(a, b), hab⟩ ∈ S → ⟨(b, c), hbc⟩ ∈ S → ⟨(a, c), hab.trans hbc⟩ ∈ S) := rfl
@[grind =] lemma isCongruenceIntervalSet_iff {A : Type*} [Lattice A]
    {S : Set (NonemptyInterval A)} : IsCongruenceIntervalSet S ↔
      IsBasicIntervalSet S ∧ ∀ ⦃a b c : A⦄ (hab : a ≤ b) (hbc : b ≤ c),
        ⟨(a, b), hab⟩ ∈ S → ⟨(b, c), hbc⟩ ∈ S → ⟨(a, c), hab.trans hbc⟩ ∈ S := Iff.rfl

/-- A basic interval set `S` in a complete lattice `A` is a pre-division set if for every `a : A`
and `X ⊆ [a, ⊤]`, `[a, x] ∈ S` for all `x ∈ X` implies `[a, a ⊔ sSup X] ∈ S`. -/
@[expose] def IsPreDivisionIntervalSet {A : Type*} [CompleteLattice A]
    (S : Set (NonemptyInterval A)) : Prop :=
  IsBasicIntervalSet S ∧ ∀ (a : A) (X : Set A) (hX : ∀ x ∈ X, a ≤ x),
    (∀ x (hx : x ∈ X), ⟨(a, x), hX x hx⟩ ∈ S) → ⟨(a, a ⊔ sSup X), le_sup_left⟩ ∈ S

theorem isPreDivisionIntervalSet_def {A : Type*} [CompleteLattice A]
    (S : Set (NonemptyInterval A)) : IsPreDivisionIntervalSet S =
      (IsBasicIntervalSet S ∧ ∀ (a : A) (X : Set A) (hX : ∀ x ∈ X, a ≤ x),
        (∀ x (hx : x ∈ X), ⟨(a, x), hX x hx⟩ ∈ S) → ⟨(a, a ⊔ sSup X), le_sup_left⟩ ∈ S) := rfl
@[grind =] lemma isPreDivisionIntervalSet_iff {A : Type*} [CompleteLattice A]
    {S : Set (NonemptyInterval A)} : IsPreDivisionIntervalSet S ↔
      IsBasicIntervalSet S ∧ ∀ (a : A) (X : Set A) (hX : ∀ x ∈ X, a ≤ x),
        (∀ x (hx : x ∈ X), ⟨(a, x), hX x hx⟩ ∈ S) → ⟨(a, a ⊔ sSup X), le_sup_left⟩ ∈ S := Iff.rfl

/-- A subset `S` of nonempty intervals in a complete lattice `A` is a division set if it is both a
congruence set and a pre-division set. -/
@[expose]
def IsDivisionIntervalSet {A : Type*} [CompleteLattice A] (S : Set (NonemptyInterval A)) : Prop :=
  IsCongruenceIntervalSet S ∧ IsPreDivisionIntervalSet S

theorem isDivisionIntervalSet_def {A : Type*} [CompleteLattice A] (S : Set (NonemptyInterval A)) :
    IsDivisionIntervalSet S = (IsCongruenceIntervalSet S ∧ IsPreDivisionIntervalSet S) := rfl
@[simp, grind =] lemma isDivisionIntervalSet_iff {A : Type*} [CompleteLattice A]
    {S : Set (NonemptyInterval A)} :
    IsDivisionIntervalSet S ↔ IsCongruenceIntervalSet S ∧ IsPreDivisionIntervalSet S := Iff.rfl

end IntervalClasses

/-- Bundled division set `𝒟 ∈ 𝒟(A)` of nonempty intervals in a complete lattice `A`. -/
@[ext] structure DivisionSet (A : Type*) [CompleteLattice A] where
  /-- Underlying set of nonempty intervals. -/
  carrier : Set (NonemptyInterval A)
  /-- Proof that `carrier` is a division set. -/
  isDivision' : IsDivisionIntervalSet carrier

namespace DivisionSet

section CompleteLattice

variable {A : Type*} [CompleteLattice A]

/-- `SetLike` instance on `DivisionSet A`. -/
instance instSetLike : SetLike (DivisionSet A) (NonemptyInterval A) where
  coe := DivisionSet.carrier
  coe_injective _ _ := DivisionSet.ext

@[simp, grind =] lemma carrier_eq_coe (D : DivisionSet A) :
    D.carrier = (D : Set (NonemptyInterval A)) := rfl
@[simp] lemma mem_mk {S : Set (NonemptyInterval A)} {hS} {I : NonemptyInterval A} :
    I ∈ (⟨S, hS⟩ : DivisionSet A) ↔ I ∈ S := Iff.rfl

theorem isDivision (D : DivisionSet A) :
    IsDivisionIntervalSet (D : Set (NonemptyInterval A)) := D.isDivision'
theorem isCongruence (D : DivisionSet A) :
    IsCongruenceIntervalSet (D : Set (NonemptyInterval A)) := D.isDivision.1
theorem isPreDivision (D : DivisionSet A) :
    IsPreDivisionIntervalSet (D : Set (NonemptyInterval A)) := D.isDivision.2
theorem isBasic (D : DivisionSet A) : IsBasicIntervalSet (D : Set (NonemptyInterval A)) :=
  D.isCongruence.1
theorem isAbstract (D : DivisionSet A) :
    IsAbstractIntervalSet (D : Set (NonemptyInterval A)) := D.isBasic.1

/-- Diamond similarity invariance for `D : DivisionSet A`. -/
theorem inf_right_mem_iff_sup_left_mem (D : DivisionSet A) (l r : A) :
    ⟨(l ⊓ r, r), inf_le_right⟩ ∈ D ↔ ⟨(l, l ⊔ r), le_sup_left⟩ ∈ D := D.isAbstract.2 l r

/-- Subinterval closure for `D : DivisionSet A`. -/
theorem mem_of_le (D : DivisionSet A) {I J : NonemptyInterval A} (hJI : J ≤ I) (hI : I ∈ D) :
    J ∈ D := D.isBasic.2 hJI hI

@[simp]
theorem pure_mem (D : DivisionSet A) (a : A) : NonemptyInterval.pure a ∈ D := D.isBasic.pure_mem a

/-- Transitivity on abutting intervals `[a, b], [b, c] ∈ D`. -/
theorem trans_mem (D : DivisionSet A) {a b c : A} {hab : a ≤ b} {hbc : b ≤ c}
    (h₁ : ⟨(a, b), hab⟩ ∈ D) (h₂ : ⟨(b, c), hbc⟩ ∈ D) : ⟨(a, c), hab.trans hbc⟩ ∈ D :=
  D.isCongruence.2 hab hbc h₁ h₂

/-- Pre-division closure on `[a, ⊤]` for `D : DivisionSet A`. -/
theorem sup_sSup_mem (D : DivisionSet A) (a : A) {X : Set A} (hX : ∀ x ∈ X, a ≤ x)
    (hmem : ∀ x (hx : x ∈ X), ⟨(a, x), hX x hx⟩ ∈ D) : ⟨(a, a ⊔ sSup X), le_sup_left⟩ ∈ D :=
  D.isPreDivision.2 a X hX hmem

/-- Pre-division closure on nonempty subsets `X ⊆ [a, ⊤]` for `D : DivisionSet A`. -/
theorem sSup_mem (D : DivisionSet A) {a : A} {X : Set A} (hne : X.Nonempty)
    (hX : ∀ x ∈ X, a ≤ x) (hmem : ∀ x (hx : x ∈ X), ⟨(a, x), hX x hx⟩ ∈ D)
    {haX : a ≤ sSup X} : ⟨(a, sSup X), haX⟩ ∈ D := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact mk_eq_of_eq rfl (sup_eq_right.mpr ((hX x₀ hx₀).trans (le_sSup hx₀))) ▸
    D.sup_sSup_mem a hX hmem

instance instPartialOrder : PartialOrder (DivisionSet A) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

instance instTop : Top (DivisionSet A) where
  top :=
    { carrier := Set.univ
      isDivision' :=
        let hbas : IsBasicIntervalSet (Set.univ : Set (NonemptyInterval A)) :=
          ⟨⟨⟨NonemptyInterval.pure ⊥, trivial⟩, fun _ _ ↦ by simp⟩, fun _ _ _ _ ↦ trivial⟩
        ⟨⟨hbas, fun _ _ _ _ _ _ _ ↦ trivial⟩, ⟨hbas, fun _ _ _ _ ↦ trivial⟩⟩ }

@[simp, norm_cast, grind =] lemma coe_top :
    ((⊤ : DivisionSet A) : Set (NonemptyInterval A)) = Set.univ := rfl
@[simp] lemma mem_top (I : NonemptyInterval A) : I ∈ (⊤ : DivisionSet A) := trivial

/-- The bottom division set `⊥ : DivisionSet A` (`𝒪(A)`) consisting of all trivial intervals. -/
instance instBot : Bot (DivisionSet A) where
  bot :=
    { carrier := {I : NonemptyInterval A | I.fst = I.snd}
      isDivision' := by
        have habs : IsAbstractIntervalSet {I : NonemptyInterval A | I.fst = I.snd} :=
          ⟨⟨NonemptyInterval.pure ⊥, rfl⟩, fun l r ↦ by
            change l ⊓ r = r ↔ l = l ⊔ r; rw [inf_eq_right, left_eq_sup]⟩
        have hbas : IsBasicIntervalSet {I : NonemptyInterval A | I.fst = I.snd} :=
          ⟨habs, fun I J hJI (hI : I.fst = I.snd) ↦
            le_antisymm J.fst_le_snd (hJI.2.trans (hI.symm.trans_le hJI.1))⟩
        refine ⟨⟨hbas, fun _ _ _ _ _ h₁ h₂ ↦ Eq.trans h₁ h₂⟩, ⟨hbas, fun a X _ hmem ↦ ?_⟩⟩
        exact le_antisymm le_sup_left
          (sup_le le_rfl (sSup_le fun x hx ↦ (hmem x hx : a = x).symm.le)) }

@[simp, grind =] lemma mem_bot_iff {I : NonemptyInterval A} :
    I ∈ (⊥ : DivisionSet A) ↔ I.fst = I.snd := Iff.rfl
theorem coe_bot :
    ((⊥ : DivisionSet A) : Set (NonemptyInterval A)) = {I : NonemptyInterval A | I.fst = I.snd} :=
  rfl

instance instInfSet : InfSet (DivisionSet A) where
  sInf 𝒮 :=
    { carrier := ⋂ D ∈ 𝒮, (D : Set (NonemptyInterval A))
      isDivision' := by
        have habs : IsAbstractIntervalSet (⋂ D ∈ 𝒮, (D : Set (NonemptyInterval A))) := by
          refine ⟨⟨NonemptyInterval.pure ⊥, Set.mem_iInter₂.mpr fun D _ ↦ D.pure_mem ⊥⟩,
            fun l r ↦ ?_⟩
          simp only [Set.mem_iInter]
          exact forall₂_congr fun D _ ↦ D.inf_right_mem_iff_sup_left_mem l r
        have hbas : IsBasicIntervalSet (⋂ D ∈ 𝒮, (D : Set (NonemptyInterval A))) :=
          ⟨habs, fun _ _ hJI hI ↦ Set.mem_iInter₂.mpr fun D hD ↦
            D.mem_of_le hJI (Set.mem_iInter₂.mp hI D hD)⟩
        refine ⟨⟨hbas, fun _ _ _ _ _ h₁ h₂ ↦ Set.mem_iInter₂.mpr fun D hD ↦
            D.trans_mem (Set.mem_iInter₂.mp h₁ D hD) (Set.mem_iInter₂.mp h₂ D hD)⟩,
          ⟨hbas, fun a X hX hmem ↦ Set.mem_iInter₂.mpr fun D hD ↦
            D.sup_sSup_mem a hX fun x hx ↦ Set.mem_iInter₂.mp (hmem x hx) D hD⟩⟩ }

@[simp, norm_cast, grind =] lemma coe_sInf (𝒮 : Set (DivisionSet A)) :
    ((sInf 𝒮 : DivisionSet A) : Set (NonemptyInterval A)) =
      ⋂ D ∈ 𝒮, (D : Set (NonemptyInterval A)) := rfl
@[simp, grind =] lemma mem_sInf {𝒮 : Set (DivisionSet A)} {I : NonemptyInterval A} :
    I ∈ sInf 𝒮 ↔ ∀ D ∈ 𝒮, I ∈ D := Set.mem_iInter₂

instance instMin : Min (DivisionSet A) where
  min D E :=
    { carrier := (D : Set (NonemptyInterval A)) ∩ (E : Set (NonemptyInterval A))
      isDivision' := by
        have heq : (D : Set (NonemptyInterval A)) ∩ (E : Set (NonemptyInterval A)) =
            ((sInf {D, E} : DivisionSet A) : Set (NonemptyInterval A)) := by ext I; simp
        exact heq ▸ (sInf {D, E} : DivisionSet A).isDivision }

@[simp, norm_cast, grind =] lemma coe_inf (D E : DivisionSet A) :
    ((D ⊓ E : DivisionSet A) : Set (NonemptyInterval A)) =
      (D : Set (NonemptyInterval A)) ∩ (E : Set (NonemptyInterval A)) := rfl
@[simp, grind =] lemma mem_inf {D E : DivisionSet A} {I : NonemptyInterval A} :
    I ∈ D ⊓ E ↔ I ∈ D ∧ I ∈ E := Iff.rfl

instance instSemilatticeInf : SemilatticeInf (DivisionSet A) :=
  SetLike.coe_injective.semilatticeInf SetLike.coe .rfl .rfl coe_inf

instance instBoundedOrder : BoundedOrder (DivisionSet A) where
  le_top _ _ _ := trivial
  bot_le D I hI := by
    have hp : I = NonemptyInterval.pure I.fst := by
      rcases I with ⟨⟨a, b⟩, hab⟩; exact mk_eq_of_eq rfl (mem_bot_iff.mp hI).symm
    exact hp.symm ▸ D.pure_mem I.fst

instance instCompleteSemilatticeInf : CompleteSemilatticeInf (DivisionSet A) where
  isGLB_sInf _ :=
    ⟨fun _ hD _ hI ↦ mem_sInf.mp hI _ hD, fun _ hE _ hI ↦ mem_sInf.mpr fun _ hD ↦ hE hD hI⟩

/-- Complete lattice structure on `DivisionSet A`. -/
instance instCompleteLattice : CompleteLattice (DivisionSet A) where
  __ : SemilatticeInf (DivisionSet A) := inferInstance
  __ : OrderBot (DivisionSet A) := inferInstance
  __ : OrderTop (DivisionSet A) := inferInstance
  __ := completeLatticeOfCompleteSemilatticeInf (DivisionSet A)

end CompleteLattice

end DivisionSet

section DivisionSetOfNucleus

variable {A : Type*} [CompleteLattice A]

/-- The division set `𝒟_j : DivisionSet A` associated to a nucleus `j : Nucleus A`, consisting of
all nonempty intervals `[a, b]` collapsed by `j` (`b ≤ j a`, equivalently `j a = j b`). -/
@[expose] def divisionSet (j : Nucleus A) : DivisionSet A where
  carrier := {I : NonemptyInterval A | I.snd ≤ j I.fst}
  isDivision' := by
    have habs : IsAbstractIntervalSet {I : NonemptyInterval A | I.snd ≤ j I.fst} := by
      refine ⟨⟨NonemptyInterval.pure ⊥, j.le_apply⟩, fun l r ↦ ?_⟩
      change r ≤ j (l ⊓ r) ↔ l ⊔ r ≤ j l; rw [j.map_inf]
      exact ⟨fun h ↦ sup_le j.le_apply (h.trans inf_le_left),
        fun h ↦ le_inf (le_sup_right.trans h) j.le_apply⟩
    have hbas : IsBasicIntervalSet {I : NonemptyInterval A | I.snd ≤ j I.fst} :=
      ⟨habs, fun I J hJI (hI : I.snd ≤ j I.fst) ↦ hJI.2.trans (hI.trans (j.monotone hJI.1))⟩
    refine ⟨⟨hbas, fun a b c _ _ (h₁ : b ≤ j a) (h₂ : c ≤ j b) ↦
        h₂.trans ((j.monotone h₁).trans_eq (j.idempotent a))⟩,
      ⟨hbas, fun _ X _ hmem ↦ sup_le j.le_apply (sSup_le fun x hx ↦ hmem x hx)⟩⟩

/-- Unfolding formula for `PaperLib.Idiom.divisionSet`. -/
theorem divisionSet_def (j : Nucleus A) :
    (divisionSet j : Set (NonemptyInterval A)) = {I : NonemptyInterval A | I.snd ≤ j I.fst} := rfl

@[simp, grind =] lemma mem_divisionSet_iff {j : Nucleus A} {I : NonemptyInterval A} :
    I ∈ divisionSet j ↔ I.snd ≤ j I.fst := Iff.rfl

/-- An interval `I` lies in `divisionSet j` if and only if `j I.fst = j I.snd`. -/
theorem mem_divisionSet_iff_apply_eq {j : Nucleus A} {I : NonemptyInterval A} :
    I ∈ divisionSet j ↔ j I.fst = j I.snd :=
  ⟨fun h ↦ le_antisymm (j.monotone I.fst_le_snd) ((j.monotone h).trans_eq (j.idempotent I.fst)),
    fun h ↦ j.le_apply.trans_eq h.symm⟩

@[simp, grind =] theorem divisionSet_le_divisionSet_iff {j k : Nucleus A} :
    divisionSet j ≤ divisionSet k ↔ j ≤ k :=
  ⟨fun h x ↦ h (show (⟨(x, j x), j.le_apply⟩ : NonemptyInterval A) ∈ divisionSet j from le_rfl),
    fun h _ hI ↦ hI.trans (h _)⟩

@[simp, grind =] theorem divisionSet_bot : divisionSet (⊥ : Nucleus A) = ⊥ := by
  ext I; exact ⟨fun h ↦ le_antisymm I.fst_le_snd h, fun h ↦ h.symm.le⟩
@[simp, grind =] theorem divisionSet_top : divisionSet (⊤ : Nucleus A) = ⊤ := by ext; simp
@[simp, grind =] theorem divisionSet_inf (j k : Nucleus A) :
    divisionSet (j ⊓ k) = divisionSet j ⊓ divisionSet k := by ext; exact le_inf_iff

@[simp, grind =] theorem divisionSet_sInf (𝒮 : Set (Nucleus A)) :
    divisionSet (sInf 𝒮) = sInf (divisionSet '' 𝒮) := by
  refine SetLike.ext fun I ↦ ?_
  rw [mem_divisionSet_iff, Nucleus.sInf_apply, le_iInf₂_iff, DivisionSet.mem_sInf,
    Set.forall_mem_image]
  rfl

/-- Every nucleus `j` equals `collapseSet (divisionSet j)`. -/
@[simp, grind =]
theorem collapseSet_divisionSet (j : Nucleus A) : collapseSet (divisionSet j : Set _) = j :=
  le_antisymm (collapseSet_le_iff.mpr fun _ hI ↦ hI)
    (fun x ↦ le_collapseSet_apply (I := ⟨(x, j x), j.le_apply⟩) le_rfl)

/-- Explicit representation `j = ⨆ I ∈ divisionSet j, collapse I.fst I.snd`. -/
theorem eq_biSup_divisionSet_collapse (j : Nucleus A) :
    j = ⨆ I ∈ divisionSet j, collapse I.fst I.snd :=
  (collapseSet_divisionSet j).symm.trans (collapseSet_eq_biSup_collapse _)

end DivisionSetOfNucleus

namespace DivisionSet

section ToNucleus

variable {A : Type*} [CompleteLattice A]

private lemma mem_toNucleus_self (D : DivisionSet A) (a : A) :
    (⟨(a, sSup {x : A | ∃ h : a ≤ x, ⟨(a, x), h⟩ ∈ D}),
      le_sSup (s := {x : A | ∃ h : a ≤ x, ⟨(a, x), h⟩ ∈ D}) ⟨le_rfl, D.pure_mem a⟩⟩ :
      NonemptyInterval A) ∈ D :=
  D.sSup_mem (X := {x : A | ∃ h : a ≤ x, ⟨(a, x), h⟩ ∈ D}) ⟨a, ⟨le_rfl, D.pure_mem a⟩⟩
    (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2)
    (haX := le_sSup (s := {x : A | ∃ h : a ≤ x, ⟨(a, x), h⟩ ∈ D}) ⟨le_rfl, D.pure_mem a⟩)

/-- The nucleus `|𝒟| : Nucleus A` associated to a division set `D : DivisionSet A`, sending
`a ↦ sSup {x : A | ∃ h : a ≤ x, ⟨(a, x), h⟩ ∈ D}`. -/
@[expose] def toNucleus (D : DivisionSet A) : Nucleus A where
  toFun a := sSup {x : A | ∃ h : a ≤ x, ⟨(a, x), h⟩ ∈ D}
  le_apply' a := le_sSup (s := {x : A | ∃ h : a ≤ x, ⟨(a, x), h⟩ ∈ D}) ⟨le_rfl, D.pure_mem a⟩
  idempotent' a := by
    let S : A → Set A := fun y ↦ {x : A | ∃ h : y ≤ x, ⟨(y, x), h⟩ ∈ D}
    have hle : ∀ y : A, y ≤ sSup (S y) := fun y ↦ le_sSup (s := S y) ⟨le_rfl, D.pure_mem y⟩
    exact le_sSup (s := S a) ⟨(hle a).trans (hle (sSup (S a))),
      D.trans_mem (mem_toNucleus_self D a) (mem_toNucleus_self D (sSup (S a)))⟩
  map_inf' a b := by
    let S : A → Set A := fun y ↦ {x : A | ∃ h : y ≤ x, ⟨(y, x), h⟩ ∈ D}
    have hle : ∀ y : A, y ≤ sSup (S y) := fun y ↦ le_sSup (s := S y) ⟨le_rfl, D.pure_mem y⟩
    have hmono : ∀ {x y : A}, x ≤ y → sSup (S x) ≤ sSup (S y) := fun {x y} hxy ↦ by
      have hsub := D.mem_of_le (I := ⟨(x, sSup (S x)), hle x⟩)
        (J := ⟨(y ⊓ sSup (S x), sSup (S x)), inf_le_right⟩)
        ⟨le_inf hxy (hle x), le_rfl⟩ (mem_toNucleus_self D x)
      exact le_sup_right.trans (le_sSup (s := S y)
        ⟨le_sup_left, (D.inf_right_mem_iff_sup_left_mem y (sSup (S x))).mp hsub⟩)
    refine le_antisymm (le_inf (hmono inf_le_left) (hmono inf_le_right)) ?_
    set u : A := sSup (S a) ⊓ sSup (S b)
    have hab_u : a ⊓ b ≤ u := le_inf (inf_le_left.trans (hle a)) (inf_le_right.trans (hle b))
    have h₁_sup := D.mem_of_le (I := ⟨(b, sSup (S b)), hle b⟩)
      (J := ⟨(b, b ⊔ (a ⊓ u)), le_sup_left⟩)
      ⟨le_rfl, sup_le (hle b) (inf_le_right.trans inf_le_right)⟩ (mem_toNucleus_self D b)
    have heq₁ : b ⊓ (a ⊓ u) = a ⊓ b := by
      calc b ⊓ (a ⊓ u) = (a ⊓ b) ⊓ u := by ac_rfl
        _ = a ⊓ b := inf_eq_left.mpr hab_u
    have h₁ : (⟨(a ⊓ b, a ⊓ u), le_inf inf_le_left hab_u⟩ : NonemptyInterval A) ∈ D :=
      mk_eq_of_eq heq₁ rfl ▸ (D.inf_right_mem_iff_sup_left_mem b (a ⊓ u)).mpr h₁_sup
    have h₂_sup := D.mem_of_le (I := ⟨(a, sSup (S a)), hle a⟩) (J := ⟨(a, a ⊔ u), le_sup_left⟩)
      ⟨le_rfl, sup_le (hle a) inf_le_left⟩ (mem_toNucleus_self D a)
    exact le_sSup (s := S (a ⊓ b))
      ⟨hab_u, D.trans_mem h₁ ((D.inf_right_mem_iff_sup_left_mem a u).mpr h₂_sup)⟩

theorem toNucleus_def (D : DivisionSet A) :
    ⇑D.toNucleus = fun a ↦ sSup {x : A | ∃ h : a ≤ x, ⟨(a, x), h⟩ ∈ D} := rfl
theorem toNucleus_apply (D : DivisionSet A) (a : A) :
    D.toNucleus a = sSup {x : A | ∃ h : a ≤ x, ⟨(a, x), h⟩ ∈ D} := rfl

/-- `[a, D.toNucleus a]` belongs to `D` for every `a : A`. -/
theorem apply_mem_self (D : DivisionSet A) (a : A) :
    (⟨(a, D.toNucleus a), D.toNucleus.le_apply⟩ : NonemptyInterval A) ∈ D :=
  mem_toNucleus_self D a

@[simp, grind =] theorem divisionSet_toNucleus (D : DivisionSet A) :
    divisionSet D.toNucleus = D :=
  SetLike.ext fun I ↦ by
    rw [mem_divisionSet_iff]
    exact ⟨fun h ↦ D.mem_of_le (I := ⟨(I.fst, D.toNucleus I.fst), D.toNucleus.le_apply⟩) (J := I)
        ⟨le_rfl, h⟩ (D.apply_mem_self I.fst),
      fun hI ↦ (le_sSup (s := {x : A | ∃ h : I.fst ≤ x, ⟨(I.fst, x), h⟩ ∈ D})
        ⟨I.fst_le_snd, hI⟩).trans_eq (D.toNucleus_apply I.fst).symm⟩

end ToNucleus

section Idiom

private lemma himp_isDivision {A : Type*} [CompleteLattice A] [IsIdiom A]
    (D E : DivisionSet A) :
    IsDivisionIntervalSet
      {I : NonemptyInterval A | ∀ ⦃J : NonemptyInterval A⦄, J ≤ I → J ∈ D → J ∈ E} := by
  let H : Set (NonemptyInterval A) :=
    {I : NonemptyInterval A | ∀ ⦃J : NonemptyInterval A⦄, J ≤ I → J ∈ D → J ∈ E}
  have hpure : ∀ a : A, NonemptyInterval.pure a ∈ H := fun a J hJ _ ↦ by
    have hJa : J = NonemptyInterval.pure a := by
      rcases J with ⟨⟨u, v⟩, huv⟩
      exact mk_eq_of_eq (le_antisymm (huv.trans hJ.2) hJ.1)
        (le_antisymm hJ.2 (hJ.1.trans huv))
    exact hJa.symm ▸ E.pure_mem a
  have hsim_dir : ∀ (l r : A), (⟨(l, l ⊔ r), le_sup_left⟩ : NonemptyInterval A) ∈ H →
      (⟨(l ⊓ r, r), inf_le_right⟩ : NonemptyInterval A) ∈ H := fun l r hL J hJR hJD ↦ by
    let J' : NonemptyInterval A := ⟨(l ⊔ J.fst, l ⊔ J.snd), sup_le_sup_left J.fst_le_snd l⟩
    have hmod : (l ⊔ J.fst) ⊓ J.snd = J.fst := by
      rw [sup_comm, sup_inf_assoc_of_le l J.fst_le_snd]
      exact sup_eq_left.mpr ((inf_le_inf_left l hJR.2).trans hJR.1)
    have hJ'_eq : (⟨((l ⊔ J.fst) ⊓ J.snd, J.snd), inf_le_right⟩ : NonemptyInterval A) = J :=
      mk_eq_of_eq hmod rfl
    have hJ'_sup : (⟨(l ⊔ J.fst, (l ⊔ J.fst) ⊔ J.snd), le_sup_left⟩ : NonemptyInterval A) = J' :=
      mk_eq_of_eq rfl (by rw [sup_assoc, sup_eq_right.mpr J.fst_le_snd])
    have hJ'D : J' ∈ D :=
      hJ'_sup ▸ (D.inf_right_mem_iff_sup_left_mem (l ⊔ J.fst) J.snd).mp (hJ'_eq.symm ▸ hJD)
    exact hJ'_eq ▸ (E.inf_right_mem_iff_sup_left_mem (l ⊔ J.fst) J.snd).mpr (hJ'_sup.symm ▸
      hL (J := J') ⟨le_sup_left, sup_le le_sup_left (hJR.2.trans le_sup_right)⟩ hJ'D)
  have hsim_rev : ∀ (l r : A), (⟨(l ⊓ r, r), inf_le_right⟩ : NonemptyInterval A) ∈ H →
      (⟨(l, l ⊔ r), le_sup_left⟩ : NonemptyInterval A) ∈ H := fun l r hR J hJL hJD ↦ by
    let J' : NonemptyInterval A := ⟨(J.fst ⊓ r, J.snd ⊓ r), inf_le_inf_right r J.fst_le_snd⟩
    have hmod : J.fst ⊔ (J.snd ⊓ r) = J.snd := by
      rw [inf_comm, ← sup_inf_assoc_of_le r J.fst_le_snd]
      exact inf_eq_right.mpr (hJL.2.trans (sup_le_sup_right hJL.1 r))
    have hJ'_inf : (⟨(J.fst ⊓ (J.snd ⊓ r), J.snd ⊓ r), inf_le_right⟩ : NonemptyInterval A) = J' :=
      mk_eq_of_eq (by rw [← inf_assoc, inf_eq_left.mpr J.fst_le_snd]) rfl
    have hJ'_sup : (⟨(J.fst, J.fst ⊔ (J.snd ⊓ r)), le_sup_left⟩ : NonemptyInterval A) = J :=
      mk_eq_of_eq rfl hmod
    have hJ'D : J' ∈ D :=
      hJ'_inf ▸ (D.inf_right_mem_iff_sup_left_mem J.fst (J.snd ⊓ r)).mpr (hJ'_sup.symm ▸ hJD)
    exact hJ'_sup ▸ (E.inf_right_mem_iff_sup_left_mem J.fst (J.snd ⊓ r)).mp (hJ'_inf.symm ▸
      hR (J := J') ⟨inf_le_inf_right r hJL.1, inf_le_right⟩ hJ'D)
  have hbas : IsBasicIntervalSet H :=
    ⟨⟨⟨NonemptyInterval.pure ⊥, hpure ⊥⟩, fun l r ↦ ⟨hsim_rev l r, hsim_dir l r⟩⟩,
      fun _ _ hJI hI _ hKJ hKD ↦ hI (hKJ.trans hJI) hKD⟩
  have hcong : IsCongruenceIntervalSet H := by
    refine ⟨hbas, fun a b c hab hbc h₁ h₂ J hJ hJD ↦ ?_⟩
    let u := J.fst; let v := J.snd; have huv := J.fst_le_snd
    have h_uvb : u ⊓ (v ⊓ b) = u ⊓ b := by rw [← inf_assoc, inf_eq_left.mpr huv]
    have hD₁ : (⟨(u ⊓ b, v ⊓ b), inf_le_inf_right b huv⟩ : NonemptyInterval A) ∈ D :=
      mk_eq_of_eq h_uvb rfl ▸ (D.inf_right_mem_iff_sup_left_mem u (v ⊓ b)).mpr
        (D.mem_of_le (I := J) (J := ⟨(u, u ⊔ (v ⊓ b)), le_sup_left⟩)
          ⟨le_rfl, sup_le huv inf_le_left⟩ hJD)
    have hE_left : (⟨(u, u ⊔ (v ⊓ b)), le_sup_left⟩ : NonemptyInterval A) ∈ E :=
      (E.inf_right_mem_iff_sup_left_mem u (v ⊓ b)).mp (mk_eq_of_eq h_uvb.symm rfl ▸
        h₁ (J := ⟨(u ⊓ b, v ⊓ b), inf_le_inf_right b huv⟩) ⟨le_inf hJ.1 hab, inf_le_right⟩ hD₁)
    have h_ubv : (u ⊔ b) ⊔ v = v ⊔ b := by rw [sup_right_comm, sup_eq_right.mpr huv]
    have hD₂ : (⟨(u ⊔ b, v ⊔ b), sup_le_sup_right huv b⟩ : NonemptyInterval A) ∈ D :=
      mk_eq_of_eq rfl h_ubv ▸ (D.inf_right_mem_iff_sup_left_mem (u ⊔ b) v).mp
        (D.mem_of_le (I := J) (J := ⟨((u ⊔ b) ⊓ v, v), inf_le_right⟩)
          ⟨le_inf le_sup_left huv, le_rfl⟩ hJD)
    have hmod : (u ⊔ b) ⊓ v = u ⊔ (v ⊓ b) := by rw [sup_inf_assoc_of_le b huv, inf_comm b v]
    have hE_right : (⟨(u ⊔ (v ⊓ b), v), sup_le huv inf_le_left⟩ : NonemptyInterval A) ∈ E :=
      mk_eq_of_eq hmod rfl ▸ (E.inf_right_mem_iff_sup_left_mem (u ⊔ b) v).mpr
        (mk_eq_of_eq rfl h_ubv.symm ▸
          h₂ (J := ⟨(u ⊔ b, v ⊔ b), sup_le_sup_right huv b⟩) ⟨le_sup_right, sup_le hJ.2 hbc⟩ hD₂)
    exact (show (⟨(u, v), huv⟩ : NonemptyInterval A) = J from rfl) ▸ E.trans_mem hE_left hE_right
  refine ⟨hcong, ⟨hbas, fun a X hX hmem ↦ ?_⟩⟩
  classical
  let g : Finset X → A := fun t ↦ a ⊔ t.sup Subtype.val
  have hg_mem : ∀ t : Finset X, (⟨(a, g t), le_sup_left⟩ : NonemptyInterval A) ∈ H := fun t ↦ by
    induction t using Finset.induction with
    | empty => exact mk_eq_of_eq rfl (by simp [g] : a = g ∅) ▸ hpure a
    | insert x t' _ ih =>
      have hstep := hsim_rev (g t') x.val (hbas.2 (I := ⟨(a, x.val), hX x.val x.property⟩)
        (J := ⟨(g t' ⊓ x.val, x.val), inf_le_right⟩)
        ⟨le_inf le_sup_left (hX x.val x.property), le_rfl⟩ (hmem x.val x.property))
      exact mk_eq_of_eq rfl (by simp [g, Finset.sup_insert, sup_left_comm, sup_comm] :
        g t' ⊔ x.val = g (insert x t')) ▸ hcong.2 le_sup_left le_sup_left ih hstep
  intro J hJ hJD
  let u := J.fst; let v := J.snd; have huv := J.fst_le_snd
  have hdir : Directed (· ≤ ·) g := fun t₁ t₂ ↦
    ⟨t₁ ∪ t₂, sup_le_sup_left (Finset.sup_mono Finset.subset_union_left) a,
      sup_le_sup_left (Finset.sup_mono Finset.subset_union_right) a⟩
  have hsSup_eq : a ⊔ sSup X = ⨆ t : Finset X, g t :=
    le_antisymm (sup_le ((by simp [g] : a ≤ g ∅).trans (le_iSup g ∅))
      (sSup_le fun x hx ↦ (by simp [g] : x ≤ g {⟨x, hx⟩}).trans (le_iSup g {⟨x, hx⟩})))
      (iSup_le fun _ ↦ sup_le le_sup_left
        (Finset.sup_le fun x _ ↦ (le_sSup x.property).trans le_sup_right))
  have hv_eq : v = ⨆ t : Finset X, u ⊔ (v ⊓ g t) := by
    refine le_antisymm ?_ (iSup_le fun _ ↦ sup_le huv inf_le_left)
    calc v = v ⊓ (⨆ t : Finset X, g t) := (inf_eq_left.mpr (hJ.2.trans_eq hsSup_eq)).symm
      _ = ⨆ t : Finset X, v ⊓ g t := inf_iSup_directed_eq v hdir
      _ ≤ ⨆ t : Finset X, u ⊔ (v ⊓ g t) := iSup_mono fun _ ↦ le_sup_right
  let Y : Set A := Set.range fun t : Finset X ↦ u ⊔ (v ⊓ g t)
  have hY_u : ∀ y ∈ Y, u ≤ y := by rintro _ ⟨_, rfl⟩; exact le_sup_left
  have hY_E : ∀ y (hy : y ∈ Y), (⟨(u, y), hY_u y hy⟩ : NonemptyInterval A) ∈ E := by
    rintro _ ⟨t, rfl⟩
    have h_uvg : u ⊓ (v ⊓ g t) = u ⊓ g t := by rw [← inf_assoc, inf_eq_left.mpr huv]
    have hDt' : (⟨(u ⊓ g t, v ⊓ g t), inf_le_inf_right (g t) huv⟩ : NonemptyInterval A) ∈ D :=
      mk_eq_of_eq h_uvg rfl ▸ (D.inf_right_mem_iff_sup_left_mem u (v ⊓ g t)).mpr
        (D.mem_of_le (I := J) (J := ⟨(u, u ⊔ (v ⊓ g t)), le_sup_left⟩)
          ⟨le_rfl, sup_le huv inf_le_left⟩ hJD)
    exact (E.inf_right_mem_iff_sup_left_mem u (v ⊓ g t)).mp (mk_eq_of_eq h_uvg.symm rfl ▸
      hg_mem t (J := ⟨(u ⊓ g t, v ⊓ g t), inf_le_inf_right (g t) huv⟩)
        ⟨le_inf hJ.1 le_sup_left, inf_le_right⟩ hDt')
  have hEY := E.sSup_mem (Set.range_nonempty _) hY_u hY_E
    (haX := huv.trans_eq (hv_eq.trans sSup_range.symm))
  have hJ_eq : (⟨(u, sSup Y), huv.trans_eq (hv_eq.trans sSup_range.symm)⟩ : NonemptyInterval A) =
      J := mk_eq_of_eq rfl (sSup_range.trans hv_eq.symm)
  exact hJ_eq ▸ hEY

variable {A : Type*} [CompleteLattice A] [IsIdiom A]

/-- Heyting implication `D ⇨ E` of division sets on an idiom `A`, consisting of all intervals `I`
whose subintervals belonging to `D` also belong to `E`. -/
instance instHImp : HImp (DivisionSet A) where
  himp D E :=
    { carrier := {I : NonemptyInterval A | ∀ ⦃J : NonemptyInterval A⦄, J ≤ I → J ∈ D → J ∈ E}
      isDivision' := by exact himp_isDivision D E }

@[grind =] lemma mem_himp_iff {D E : DivisionSet A} {I : NonemptyInterval A} :
    I ∈ D ⇨ E ↔ ∀ ⦃J : NonemptyInterval A⦄, J ≤ I → J ∈ D → J ∈ E := Iff.rfl

/-- Heyting algebra structure on `DivisionSet A` for any idiom `A`. -/
instance instHeytingAlgebra : HeytingAlgebra (DivisionSet A) where
  __ := instCompleteLattice
  compl D := D ⇨ ⊥
  le_himp_iff _ _ _ :=
    ⟨fun h _ hI ↦ mem_himp_iff.mp (h hI.1) le_rfl hI.2,
      fun h _ hIF ↦ mem_himp_iff.mpr fun _ hJI hJD ↦ h ⟨mem_of_le _ hJI hIF, hJD⟩⟩
  himp_bot _ := rfl

@[grind =] lemma mem_compl_iff {D : DivisionSet A} {I : NonemptyInterval A} :
    I ∈ Dᶜ ↔ ∀ ⦃J : NonemptyInterval A⦄, J ≤ I → J ∈ D → J.fst = J.snd := Iff.rfl

/-- Frame structure on `DivisionSet A` for any idiom `A`. -/
instance instFrame : Order.Frame (DivisionSet A) where
  __ := instHeytingAlgebra
  __ := instCompleteLattice

end Idiom

end DivisionSet

section SimmonsIsomorphism

variable {A : Type*} [CompleteLattice A]

@[simp, grind =] theorem toNucleus_divisionSet (j : Nucleus A) :
    (divisionSet j).toNucleus = j := by
  ext a; rw [DivisionSet.toNucleus_apply]
  exact le_antisymm (sSup_le fun _ ⟨_, hx⟩ ↦ hx)
    (le_sSup (s := {x : A | ∃ h : a ≤ x, ⟨(a, x), h⟩ ∈ divisionSet j}) ⟨j.le_apply, le_rfl⟩)

/-- Simmons's order isomorphism `Nucleus A ≃o DivisionSet A` between nuclei and division sets on a
complete lattice `A`, sending `j ↦ divisionSet j` with inverse `D ↦ D.toNucleus`. -/
@[expose] def orderIsoDivisionSet : Nucleus A ≃o DivisionSet A where
  toFun := divisionSet
  invFun := DivisionSet.toNucleus
  left_inv := toNucleus_divisionSet
  right_inv := DivisionSet.divisionSet_toNucleus
  map_rel_iff' := divisionSet_le_divisionSet_iff

/-- Unfolding formula for `PaperLib.Idiom.orderIsoDivisionSet`. -/
theorem orderIsoDivisionSet_def :
    ⇑(orderIsoDivisionSet : Nucleus A ≃o DivisionSet A) = divisionSet := rfl
@[simp, grind =] lemma orderIsoDivisionSet_apply (j : Nucleus A) :
    orderIsoDivisionSet j = divisionSet j := rfl
@[simp, grind =] lemma orderIsoDivisionSet_symm_apply (D : DivisionSet A) :
    orderIsoDivisionSet.symm D = D.toNucleus := rfl

theorem divisionSet_sSup (𝒮 : Set (Nucleus A)) :
    divisionSet (sSup 𝒮) = sSup (divisionSet '' 𝒮) :=
  sSupHomClass.map_sSup orderIsoDivisionSet 𝒮

theorem divisionSet_sup (j k : Nucleus A) :
    divisionSet (j ⊔ k) = divisionSet j ⊔ divisionSet k :=
  map_sup orderIsoDivisionSet j k

/-- Two nuclei on a complete lattice are disjoint (`j ⊓ k = ⊥`) if and only if every interval
collapsed by both `j` and `k` is trivial. -/
theorem inf_eq_bot_iff_divisionSet {j k : Nucleus A} :
    j ⊓ k = ⊥ ↔
      ∀ I : NonemptyInterval A, I ∈ divisionSet j → I ∈ divisionSet k → I.fst = I.snd := by
  rw [← orderIsoDivisionSet.injective.eq_iff]
  change divisionSet (j ⊓ k) = divisionSet (⊥ : Nucleus A) ↔ _
  rw [divisionSet_inf, divisionSet_bot]
  exact ⟨fun h I hj hk ↦ DivisionSet.mem_bot_iff.mp (h ▸ ⟨hj, hk⟩),
    fun h ↦ le_bot_iff.mp fun I ⟨hj, hk⟩ ↦ h I hj hk⟩

end SimmonsIsomorphism

section FrameOfIsIdiom

variable (A : Type*) [CompleteLattice A] [IsIdiom A]

/-- Simmons's theorem: for any idiom `A`, the complete lattice `Nucleus A` is an `Order.Frame`
extending `Nucleus.instCompleteLattice`. Exposed as scoped instance
`PaperLib.Idiom.instFrameNucleus` (`open scoped PaperLib.Idiom`) to avoid any diamond with
`Mathlib.Order.Nucleus` on `[Order.Frame L]`. -/
@[expose, instance_reducible] def frameOfIsIdiom : Order.Frame (Nucleus A) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun j 𝒮 ↦ by
        rw [← divisionSet_le_divisionSet_iff, divisionSet_inf, divisionSet_sSup, inf_sSup_eq,
          iSup_image]
        refine iSup₂_le fun k hk ↦ ?_
        rw [← divisionSet_inf]
        exact divisionSet_le_divisionSet_iff.mpr (le_iSup₂_of_le k hk le_rfl) }

end FrameOfIsIdiom

section FrameCompatibility

variable {L : Type*} [Order.Frame L]

/-- On any frame `L`, `(PaperLib.Idiom.frameOfIsIdiom L).himp` agrees with Mathlib's `j ⇨ k`. -/
theorem frameOfIsIdiom_himp_eq (j k : Nucleus L) : (frameOfIsIdiom L).himp j k = j ⇨ k := by
  let gh₁ := (frameOfIsIdiom L).toHeytingAlgebra.toGeneralizedHeytingAlgebra
  let gh₂ := Nucleus.instHeytingAlgebra (X := L).toGeneralizedHeytingAlgebra
  exact le_antisymm
    ((@le_himp_iff (Nucleus L) gh₂ ((frameOfIsIdiom L).himp j k) j k).mpr
      (@himp_inf_le (Nucleus L) gh₁ j k))
    ((@le_himp_iff (Nucleus L) gh₁ (j ⇨ k) j k).mpr (@himp_inf_le (Nucleus L) gh₂ j k))

/-- On any frame `L`, `(PaperLib.Idiom.frameOfIsIdiom L).compl` agrees with Mathlib's `jᶜ`. -/
theorem frameOfIsIdiom_compl_eq (j : Nucleus L) : (frameOfIsIdiom L).compl j = jᶜ := by
  rw [(@himp_bot (Nucleus L) (frameOfIsIdiom L).toHeytingAlgebra j).symm,
    frameOfIsIdiom_himp_eq, himp_bot]

end FrameCompatibility

/-- Scoped low-priority `Order.Frame (Nucleus A)` instance for any idiom `A`. -/
scoped instance (priority := 90) instFrameNucleus (A : Type*) [CompleteLattice A]
    [IsIdiom A] : Order.Frame (Nucleus A) := frameOfIsIdiom A

section IdiomHeytingCalculus

variable {A : Type*} [CompleteLattice A] [IsIdiom A]

@[simp, grind =] theorem divisionSet_himp (j k : Nucleus A) :
    divisionSet (j ⇨ k) = divisionSet j ⇨ divisionSet k := by
  refine le_antisymm ?_ ?_
  · rw [le_himp_iff (a := divisionSet (j ⇨ k)), ← divisionSet_inf, divisionSet_le_divisionSet_iff]
    exact himp_inf_le
  · rw [← DivisionSet.divisionSet_toNucleus (divisionSet j ⇨ divisionSet k),
      divisionSet_le_divisionSet_iff, le_himp_iff (a := (divisionSet j ⇨ divisionSet k).toNucleus),
      ← divisionSet_le_divisionSet_iff, divisionSet_inf, DivisionSet.divisionSet_toNucleus]
    exact himp_inf_le

@[simp, grind =] theorem divisionSet_compl (j : Nucleus A) :
    divisionSet jᶜ = (divisionSet j)ᶜ := by
  rw [← himp_bot (a := j), ← himp_bot (a := divisionSet j), divisionSet_himp, divisionSet_bot]

/-- Interval membership characterization of the division set of `jᶜ`. -/
theorem mem_divisionSet_compl_iff {j : Nucleus A} {I : NonemptyInterval A} :
    I ∈ divisionSet jᶜ ↔
      ∀ ⦃J : NonemptyInterval A⦄, J ≤ I → J ∈ divisionSet j → J.fst = J.snd := by
  rw [divisionSet_compl, DivisionSet.mem_compl_iff]

/-- Elementwise characterization of `b ≤ jᶜ a` (for `a ≤ b`) via `PaperLib.Idiom.divisionSet`. -/
theorem le_compl_apply_iff {j : Nucleus A} {a b : A} (hab : a ≤ b) :
    b ≤ jᶜ a ↔ ∀ x : A, a ≤ x → x ≤ b → j x ⊓ b = x := by
  have hI : b ≤ jᶜ a ↔ (⟨(a, b), hab⟩ : NonemptyInterval A) ∈ divisionSet jᶜ := Iff.rfl
  rw [hI, mem_divisionSet_compl_iff]
  refine ⟨fun h x hax hxb ↦ ?_, fun h J hJ hJD ↦ ?_⟩
  · let J : NonemptyInterval A := ⟨(x, j x ⊓ b), le_inf j.le_apply hxb⟩
    exact (h (J := J) ⟨hax, inf_le_right⟩ (mem_divisionSet_iff.mpr inf_le_left)).symm
  · exact le_antisymm J.fst_le_snd ((le_inf hJD hJ.2).trans_eq
      (h J.fst hJ.1 (J.fst_le_snd.trans hJ.2)))

end IdiomHeytingCalculus

end PaperLib.Idiom
