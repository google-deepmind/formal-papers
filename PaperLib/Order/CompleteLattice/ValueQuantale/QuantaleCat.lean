module

public import PaperLib.Order.CompleteLattice.ValueQuantale.ValueLattice
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Data.Fintype.Order
public import Mathlib.Topology.Bases

import Mathlib.Basic.ENNReal.Operations

/-!
# Quantale-Enriched Categories and Flagg's Open-Ball Topology

This file develops the category of quantale-enriched categories `PaperLib.Quantale.QuantaleCat Q`
over a quantale `Q`, its morphisms `PaperLib.Quantale.QuantaleFunctor`, separation and symmetry
predicates (`IsSeparated`, `IsSymmetric`), **Flagg's open-ball topology**
`PaperLib.Quantale.QuantaleCat.topology` and centered-ball topology
`PaperLib.Quantale.QuantaleCat.centeredBallTopology` when `Q` is a value quantale, continuity of
quantale functors, and concrete witnesses over the Boolean quantale
`PaperLib.Quantale.FrameQuantale Bool` and the Lawvere quantale
`PaperLib.Quantale.AddQuantaleMul (ℝ≥0∞ᵒᵈ)`. All results are proved using standard Lean axioms.

## Main definitions

- `PaperLib.Quantale.QuantaleCat`: a `Q`-enriched category `(X, hom)` over a quantale `Q` with
  `⊤ ≤ hom x x` and `hom x z * hom z y ≤ hom x y`.
- `PaperLib.Quantale.QuantaleCat.IsSeparated`, `PaperLib.Quantale.QuantaleCat.IsSymmetric`:
  separation and symmetry predicates.
- `PaperLib.Quantale.QuantaleFunctor`: non-expansive / `Q`-enriched functors `X → Y` satisfying
  `X.hom x y ≤ Y.hom (f x) (f y)`, with `FunLike`, `id`, `comp`, and `Category (QuantaleCat Q)`.
- `PaperLib.Quantale.QuantaleCat.isoMk`: helper constructor for isomorphisms in `QuantaleCat Q`.
- `PaperLib.Quantale.QuantaleCat.openBall`, `PaperLib.Quantale.QuantaleCat.openBallFamily`,
  `PaperLib.Quantale.QuantaleCat.topology`, `PaperLib.Quantale.QuantaleCat.centeredBallTopology`:
  **Flagg's open-ball topology** and centered-ball topology for a value quantale `Q`.
- `PaperLib.Quantale.QuantaleCat.ofPreorderBool`, `PaperLib.Quantale.QuantaleCat.lawvereExample`:
  concrete `Q`-category witnesses over `FrameQuantale Bool` and `AddQuantaleMul (ℝ≥0∞ᵒᵈ)`.

## Main results

- `PaperLib.Quantale.QuantaleCat.exists_openBall_subset_openBall`,
  `PaperLib.Quantale.QuantaleCat.isTopologicalBasis_openBallFamily`,
  `PaperLib.Quantale.QuantaleCat.isOpen_topology_iff`,
  `PaperLib.Quantale.QuantaleCat.centeredBallTopology_eq_topology`,
  `PaperLib.Quantale.QuantaleCat.isOpen_openBall`,
  `PaperLib.Quantale.QuantaleCat.mem_openBall_self`,
  `PaperLib.Quantale.QuantaleCat.mem_nhds_topology_iff`,
  `PaperLib.Quantale.QuantaleFunctor.continuous`: topological basis theorem for unital value
  quantales and functorial continuity.
- `PaperLib.Quantale.instIsAddQuantaleOrderDualENNReal`,
  `PaperLib.Quantale.instIsQuantaleLawvere`, `PaperLib.Quantale.instIsIntegralQuantaleLawvere`,
  `PaperLib.Quantale.QuantaleCat.lawvereExample_properties`: Lawvere quantale instances on
  `AddQuantaleMul (ℝ≥0∞ᵒᵈ)` and separation, symmetry, and basis properties of the discrete
  two-point Lawvere metric space.

## References

- F. William Lawvere, *Metric spaces, generalized logic, and closed categories*, Rendiconti del
  Seminario Matematico e Fisico di Milano **43** (1973), 135–166. doi:10.1007/BF02924844
- R. C. Flagg, *Quantales and continuity spaces*, Algebra Universalis **37** (1997), 257–276.
  doi:10.1007/s000120050018
- Dirk Hofmann, Gavin J. Seal, and Walter Tholen (eds.), *Monoidal Topology: A Categorical
  Approach to Order, Metric, and Topology*, Encyclopedia of Mathematics and its Applications
  **153**, Cambridge University Press (2014). doi:10.1017/CBO9781107517288
- Gerhard Gierz, Karl Heinrich Hofmann, Klaus Keimel, Jimmie D. Lawson, Michael W. Mislove, and
  Dana S. Scott, *A Compendium of Continuous Lattices*, Springer-Verlag, Berlin–New York (1980).
  ISBN 3-540-10111-X, MR614752, doi:10.1007/978-3-642-67678-9
* César López-Pastor, Tatiana Pedraza, Jesús Rodríguez-López, *Quasi-pseudometric modular spaces
  as $\mathscr{Q}$-categories*, arXiv:2604.27588 (2026) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory
open scoped ENNReal

universe u v

namespace PaperLib

namespace Quantale

section QuantaleCatDef

variable (Q : Type v) [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]

/-- A **quantale-enriched category** (`Q`-category) over a quantale `Q`: a carrier type
equipped with a `Q`-valued hom-object satisfying reflexivity `⊤ ≤ hom x x` and the enriched
composition inequality `hom x z * hom z y ≤ hom x y`. -/
structure QuantaleCat where
  /-- The underlying set of objects. -/
  carrier : Type u
  /-- The `Q`-valued hom-object between objects. -/
  hom : carrier → carrier → Q
  /-- Reflexivity: `⊤ ≤ hom x x`. -/
  top_le_self (x : carrier) : (⊤ : Q) ≤ hom x x
  /-- Enriched composition: `hom x z * hom z y ≤ hom x y`. -/
  mul_le_hom (x y z : carrier) : hom x z * hom z y ≤ hom x y

end QuantaleCatDef

namespace QuantaleCat

section Basic

variable {Q : Type v} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]

/-- Coerce a `QuantaleCat Q` to its underlying carrier type. -/
instance instCoeSort : CoeSort (QuantaleCat.{u} Q) (Type u) := ⟨QuantaleCat.carrier⟩

omit [IsQuantale Q] in
/-- Diagonal hom-values in a `QuantaleCat Q` equal `⊤`. -/
@[simp, grind =]
theorem hom_self (X : QuantaleCat.{u} Q) (x : X) : X.hom x x = ⊤ :=
  top_unique (X.top_le_self x)

/-- A `QuantaleCat Q` is **separated** (skeletal / antisymmetric) if `hom x y = ⊤` and
`hom y x = ⊤` imply `x = y`. -/
@[expose]
def IsSeparated (X : QuantaleCat.{u} Q) : Prop :=
  ∀ x y : X, X.hom x y = ⊤ → X.hom y x = ⊤ → x = y

omit [IsQuantale Q] in
/-- Definitional formula for `QuantaleCat.IsSeparated`. -/
theorem isSeparated_def (X : QuantaleCat.{u} Q) :
    X.IsSeparated = ∀ x y : X, X.hom x y = ⊤ → X.hom y x = ⊤ → x = y := rfl

omit [IsQuantale Q] in
/-- Characterization of `QuantaleCat.IsSeparated`. -/
@[grind =]
theorem isSeparated_iff (X : QuantaleCat.{u} Q) :
    X.IsSeparated ↔ ∀ x y : X, X.hom x y = ⊤ → X.hom y x = ⊤ → x = y := Iff.rfl

/-- A `QuantaleCat Q` is **symmetric** if `hom x y = hom y x` for all `x, y : X`. -/
@[expose]
def IsSymmetric (X : QuantaleCat.{u} Q) : Prop :=
  ∀ x y : X, X.hom x y = X.hom y x

omit [IsQuantale Q] in
/-- Definitional formula for `QuantaleCat.IsSymmetric`. -/
theorem isSymmetric_def (X : QuantaleCat.{u} Q) :
    X.IsSymmetric = ∀ x y : X, X.hom x y = X.hom y x := rfl

omit [IsQuantale Q] in
/-- Characterization of `QuantaleCat.IsSymmetric`. -/
@[grind =]
theorem isSymmetric_iff (X : QuantaleCat.{u} Q) :
    X.IsSymmetric ↔ ∀ x y : X, X.hom x y = X.hom y x := Iff.rfl

end Basic

end QuantaleCat

section QuantaleFunctorDef

variable {Q : Type v} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]

/-- A **`Q`-enriched functor** (or non-expansive map) between `Q`-enriched categories `X` and `Y`
is a function `toFun : X → Y` satisfying `X.hom x y ≤ Y.hom (toFun x) (toFun y)`. -/
structure QuantaleFunctor (X Y : QuantaleCat.{u} Q) where
  /-- The underlying function on objects. -/
  toFun : X → Y
  /-- Enriched functoriality: `X.hom x y ≤ Y.hom (toFun x) (toFun y)`. -/
  le_hom (x y : X) : X.hom x y ≤ Y.hom (toFun x) (toFun y)

namespace QuantaleFunctor

variable {X Y Z W : QuantaleCat.{u} Q}

/-- `FunLike` instance for `QuantaleFunctor`. -/
instance instFunLike : FunLike (QuantaleFunctor X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

omit [IsQuantale Q] in
/-- Extensionality for `QuantaleFunctor`. -/
@[ext]
theorem ext {f g : QuantaleFunctor X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

omit [IsQuantale Q] in
/-- Evaluation of `QuantaleFunctor.mk`. -/
@[simp, grind =]
theorem coe_mk (f : X → Y) (hf : ∀ x y : X, X.hom x y ≤ Y.hom (f x) (f y)) :
    ⇑(mk f hf) = f := rfl

omit [IsQuantale Q] in
/-- Coercion to function agrees with `toFun`. -/
@[simp, grind =]
theorem toFun_eq_coe (f : QuantaleFunctor X Y) : f.toFun = f := rfl

omit [IsQuantale Q] in
/-- Functoriality inequality using function coercion. -/
theorem map_hom_le (f : QuantaleFunctor X Y) (x y : X) : X.hom x y ≤ Y.hom (f x) (f y) :=
  f.le_hom x y

variable (X) in
/-- Identity `QuantaleFunctor` on `X`. -/
@[expose]
def id : QuantaleFunctor X X where
  toFun x := x
  le_hom _ _ := le_rfl

omit [IsQuantale Q] in
/-- Evaluation of `QuantaleFunctor.id`. -/
@[simp, grind =]
theorem id_apply (x : X) : QuantaleFunctor.id X x = x := rfl

/-- `QuantaleFunctor X X` is inhabited by `id X`. -/
instance instInhabited : Inhabited (QuantaleFunctor X X) := ⟨id X⟩

/-- Composition of `QuantaleFunctor`s. -/
@[expose]
def comp (g : QuantaleFunctor Y Z) (f : QuantaleFunctor X Y) : QuantaleFunctor X Z where
  toFun x := g (f x)
  le_hom x y := (f.le_hom x y).trans (g.le_hom (f x) (f y))

omit [IsQuantale Q] in
/-- Evaluation of `QuantaleFunctor.comp`. -/
@[simp, grind =]
theorem comp_apply (g : QuantaleFunctor Y Z) (f : QuantaleFunctor X Y) (x : X) :
    g.comp f x = g (f x) := rfl

omit [IsQuantale Q] in
/-- Associativity of `QuantaleFunctor.comp`. -/
@[simp, grind =]
theorem comp_assoc (h : QuantaleFunctor Z W) (g : QuantaleFunctor Y Z)
    (f : QuantaleFunctor X Y) : (h.comp g).comp f = h.comp (g.comp f) := rfl

omit [IsQuantale Q] in
/-- Right identity law for `QuantaleFunctor.comp`. -/
@[simp, grind =]
theorem comp_id (f : QuantaleFunctor X Y) : f.comp (id X) = f := rfl

omit [IsQuantale Q] in
/-- Left identity law for `QuantaleFunctor.comp`. -/
@[simp, grind =]
theorem id_comp (f : QuantaleFunctor X Y) : (id Y).comp f = f := rfl

end QuantaleFunctor

namespace QuantaleCat

/-- `CategoryTheory.Category` instance on `QuantaleCat.{u} Q`. -/
instance instCategory : Category.{u} (QuantaleCat.{u} Q) where
  Hom X Y := QuantaleFunctor X Y
  id X := QuantaleFunctor.id X
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

omit [IsQuantale Q] in
/-- Categorical identity on `QuantaleCat Q` is `QuantaleFunctor.id`. -/
@[simp, grind =]
theorem id_eq_quantaleFunctor_id (X : QuantaleCat.{u} Q) :
    (𝟙 X : X ⟶ X) = QuantaleFunctor.id X := rfl

omit [IsQuantale Q] in
/-- Categorical composition on `QuantaleCat Q` is `QuantaleFunctor.comp`. -/
@[simp, grind =]
theorem comp_eq_quantaleFunctor_comp {X Y Z : QuantaleCat.{u} Q} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = g.comp f := rfl

omit [IsQuantale Q] in
/-- Pointwise evaluation of the categorical identity morphism on `QuantaleCat Q`. -/
theorem id_apply (X : QuantaleCat.{u} Q) (x : X) : (𝟙 X : X ⟶ X).toFun x = x := rfl

omit [IsQuantale Q] in
/-- Pointwise evaluation of categorical composition on `QuantaleCat Q`. -/
theorem comp_apply {X Y Z : QuantaleCat.{u} Q} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

/-- Construct an isomorphism in `QuantaleCat Q` from a bijection preserving `hom` exactly. -/
@[expose]
def isoMk {X Y : QuantaleCat.{u} Q} (e : X ≃ Y)
    (he : ∀ x y : X, Y.hom (e x) (e y) = X.hom x y) : X ≅ Y where
  hom := ⟨e, fun x y ↦ (he x y).ge⟩
  inv := ⟨e.symm, fun x y ↦ by
    have h := he (e.symm x) (e.symm y)
    simp only [Equiv.apply_symm_apply] at h
    exact h.le⟩
  hom_inv_id := QuantaleFunctor.ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := QuantaleFunctor.ext fun y ↦ e.apply_symm_apply y

omit [IsQuantale Q] in
/-- Forward map of `QuantaleCat.isoMk`. -/
theorem isoMk_hom_apply {X Y : QuantaleCat.{u} Q} (e : X ≃ Y)
    (he : ∀ x y : X, Y.hom (e x) (e y) = X.hom x y) (x : X) :
    (isoMk e he).hom.toFun x = e x := rfl

omit [IsQuantale Q] in
/-- Inverse map of `QuantaleCat.isoMk`. -/
theorem isoMk_inv_apply {X Y : QuantaleCat.{u} Q} (e : X ≃ Y)
    (he : ∀ x y : X, Y.hom (e x) (e y) = X.hom x y) (y : Y) :
    (isoMk e he).inv.toFun y = e.symm y := rfl

end QuantaleCat

end QuantaleFunctorDef

section FlaggBalls

variable {Q : Type v} [Semigroup Q] [CompletelyDistribLattice Q] [IsQuantale Q]

namespace QuantaleCat

/-- **Flagg's open ball** centered at `x : X` with radius `r : Q`:
`{y : X | Order.WellBelow r (X.hom x y)}`. -/
@[expose]
def openBall (X : QuantaleCat.{u} Q) (x : X) (r : Q) : Set X :=
  {y : X | Order.WellBelow r (X.hom x y)}

omit [IsQuantale Q] in
/-- Definitional formula for `QuantaleCat.openBall`. -/
theorem openBall_def (X : QuantaleCat.{u} Q) (x : X) (r : Q) :
    X.openBall x r = {y : X | Order.WellBelow r (X.hom x y)} := rfl

omit [IsQuantale Q] in
/-- Membership characterization for `QuantaleCat.openBall`. -/
@[simp, grind =]
theorem mem_openBall_iff (X : QuantaleCat.{u} Q) (x y : X) (r : Q) :
    y ∈ X.openBall x r ↔ Order.WellBelow r (X.hom x y) := Iff.rfl

omit [IsQuantale Q] in
/-- An open ball centered at `x` with radius `r` well below `⊤` contains `x`. -/
theorem mem_openBall_self (X : QuantaleCat.{u} Q) (x : X) {r : Q}
    (hr : Order.WellBelow r (⊤ : Q)) : x ∈ X.openBall x r := by
  rw [mem_openBall_iff, hom_self]
  exact hr

omit [IsQuantale Q] in
/-- Open balls are anti-monotone in the radius `r`: if `r₁ ≤ r₂`, then
`openBall x r₂ ⊆ openBall x r₁`. -/
theorem openBall_anti (X : QuantaleCat.{u} Q) (x : X) {r₁ r₂ : Q} (hr : r₁ ≤ r₂) :
    X.openBall x r₂ ⊆ X.openBall x r₁ := fun _ hy ↦ Order.WellBelow.le_trans hr hy

/-- The family of Flagg open balls `{X.openBall x r | x : X, Order.WellBelow r ⊤}`. -/
@[expose]
def openBallFamily (X : QuantaleCat.{u} Q) : Set (Set X) :=
  {U : Set X | ∃ x : X, ∃ r : Q, Order.WellBelow r (⊤ : Q) ∧ U = X.openBall x r}

omit [IsQuantale Q] in
/-- Definitional formula for `QuantaleCat.openBallFamily`. -/
theorem openBallFamily_def (X : QuantaleCat.{u} Q) :
    X.openBallFamily =
      {U : Set X | ∃ x : X, ∃ r : Q, Order.WellBelow r (⊤ : Q) ∧ U = X.openBall x r} := rfl

omit [IsQuantale Q] in
/-- Membership characterization for `QuantaleCat.openBallFamily`. -/
@[grind =]
theorem mem_openBallFamily_iff (X : QuantaleCat.{u} Q) (U : Set X) :
    U ∈ X.openBallFamily ↔ ∃ x : X, ∃ r : Q, Order.WellBelow r (⊤ : Q) ∧ U = X.openBall x r :=
  Iff.rfl

/-- **Flagg's open-ball topology** on a `Q`-enriched category `X`, generated by
`X.openBallFamily`. -/
@[expose, instance_reducible]
def topology (X : QuantaleCat.{u} Q) : TopologicalSpace X :=
  TopologicalSpace.generateFrom X.openBallFamily

omit [IsQuantale Q] in
/-- Definitional formula for `QuantaleCat.topology`. -/
theorem topology_def (X : QuantaleCat.{u} Q) :
    X.topology = TopologicalSpace.generateFrom X.openBallFamily := rfl

/-- The **centered-ball topology** on a `Q`-enriched category `X` over a value quantale `Q`:
a set `U` is open if every `x ∈ U` admits `r` well below `⊤` with `X.openBall x r ⊆ U`. This forms
a topology even when `Q` is non-unital, and coincides with `X.topology` when `Q` is unital. -/
@[expose, instance_reducible]
def centeredBallTopology [IsValueQuantale Q] (X : QuantaleCat.{u} Q) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ r : Q, Order.WellBelow r (⊤ : Q) ∧ X.openBall x r ⊆ U
  isOpen_univ _ _ := ⟨⊥, Order.IsValueDistribLattice.bot_wellBelow_top, Set.subset_univ _⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨r₁, hr₁, hsub₁⟩ := hU x hx.1
    obtain ⟨r₂, hr₂, hsub₂⟩ := hV x hx.2
    exact ⟨r₁ ⊔ r₂, Order.IsValueDistribLattice.sup_wellBelow_top hr₁ hr₂,
      Set.subset_inter ((X.openBall_anti x le_sup_left).trans hsub₁)
        ((X.openBall_anti x le_sup_right).trans hsub₂)⟩
  isOpen_sUnion S hS x hx := by
    obtain ⟨U, hUS, hxU⟩ := hx
    obtain ⟨r, hr, hsub⟩ := hS U hUS x hxU
    exact ⟨r, hr, hsub.trans (Set.subset_sUnion_of_mem hUS)⟩

/-- Characterization of open sets in `QuantaleCat.centeredBallTopology`. -/
theorem isOpen_centeredBallTopology_iff [IsValueQuantale Q] (X : QuantaleCat.{u} Q) (U : Set X) :
    @IsOpen X X.centeredBallTopology U ↔
      ∀ x ∈ U, ∃ r : Q, Order.WellBelow r (⊤ : Q) ∧ X.openBall x r ⊆ U := Iff.rfl

end QuantaleCat

end FlaggBalls

section FlaggTopology

variable {Q : Type v} [Monoid Q] [CompletelyDistribLattice Q] [IsQuantale Q]

namespace QuantaleCat

/-- Every point `y` inside an open ball `X.openBall x r` over a unital quantale `Q` admits a
radius `s` well below `⊤` such that `X.openBall y s ⊆ X.openBall x r`. -/
theorem exists_openBall_subset_openBall (X : QuantaleCat.{u} Q) {x y : X} {r : Q}
    (hy : y ∈ X.openBall x r) :
    ∃ s : Q, Order.WellBelow s (⊤ : Q) ∧ X.openBall y s ⊆ X.openBall x r := by
  obtain ⟨r', s, hrr', hs, hr's⟩ := exists_wellBelow_mul_of_wellBelow hy
  refine ⟨s, hs, fun z hz ↦ ?_⟩
  have hmul : X.hom x y * s ≤ X.hom x z :=
    (mul_le_mul_right hz.le (X.hom x y)).trans (X.mul_le_hom x z y)
  exact hrr'.trans_le (hr's.trans hmul)

variable [IsValueQuantale Q]

/-- **Flagg's Open-Ball Basis Theorem.** For every `Q`-enriched category `X` over a unital value
quantale `Q`, the family `X.openBallFamily` of open balls is a topological basis for
`X.topology`. -/
theorem isTopologicalBasis_openBallFamily (X : QuantaleCat.{u} Q) :
    @TopologicalSpace.IsTopologicalBasis X X.topology X.openBallFamily := by
  let _ : TopologicalSpace X := X.topology
  refine ⟨?_, ?_, rfl⟩
  · rintro U₁ ⟨x₁, r₁, -, rfl⟩ U₂ ⟨x₂, r₂, -, rfl⟩ y ⟨hy₁, hy₂⟩
    obtain ⟨s₁, hs₁, hsub₁⟩ := X.exists_openBall_subset_openBall hy₁
    obtain ⟨s₂, hs₂, hsub₂⟩ := X.exists_openBall_subset_openBall hy₂
    have hs : Order.WellBelow (s₁ ⊔ s₂) (⊤ : Q) :=
      Order.IsValueDistribLattice.sup_wellBelow_top hs₁ hs₂
    refine ⟨X.openBall y (s₁ ⊔ s₂), ⟨y, s₁ ⊔ s₂, hs, rfl⟩, X.mem_openBall_self y hs, ?_⟩
    exact Set.subset_inter
      ((X.openBall_anti y le_sup_left).trans hsub₁)
      ((X.openBall_anti y le_sup_right).trans hsub₂)
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    have hbot : Order.WellBelow (⊥ : Q) (⊤ : Q) := Order.IsValueDistribLattice.bot_wellBelow_top
    exact Set.mem_sUnion.mpr ⟨X.openBall x ⊥, ⟨x, ⊥, hbot, rfl⟩, X.mem_openBall_self x hbot⟩

/-- Every Flagg open ball `X.openBall x r` with `Order.WellBelow r ⊤` is open in `X.topology`. -/
theorem isOpen_openBall (X : QuantaleCat.{u} Q) (x : X) {r : Q}
    (hr : Order.WellBelow r (⊤ : Q)) : @IsOpen X X.topology (X.openBall x r) := by
  let _ : TopologicalSpace X := X.topology
  exact X.isTopologicalBasis_openBallFamily.isOpen ⟨x, r, hr, rfl⟩

/-- Characterization of open sets in Flagg's open-ball topology `X.topology`: `U` is open if and
only if every `x ∈ U` admits `r` well below `⊤` with `X.openBall x r ⊆ U`. -/
theorem isOpen_topology_iff (X : QuantaleCat.{u} Q) (U : Set X) :
    @IsOpen X X.topology U ↔ ∀ x ∈ U, ∃ r : Q, Order.WellBelow r (⊤ : Q) ∧ X.openBall x r ⊆ U := by
  let _ : TopologicalSpace X := X.topology
  rw [X.isTopologicalBasis_openBallFamily.isOpen_iff]
  refine ⟨fun h x hxU ↦ ?_, fun h x hxU ↦ ?_⟩
  · obtain ⟨B, ⟨z, r, -, rfl⟩, hxz, hBU⟩ := h x hxU
    obtain ⟨s, hs, hsub⟩ := X.exists_openBall_subset_openBall hxz
    exact ⟨s, hs, hsub.trans hBU⟩
  · obtain ⟨r, hr, hsub⟩ := h x hxU
    exact ⟨X.openBall x r, ⟨x, r, hr, rfl⟩, X.mem_openBall_self x hr, hsub⟩

/-- Over a unital value quantale `Q`, `X.centeredBallTopology` coincides with Flagg's open-ball
topology `X.topology`. -/
theorem centeredBallTopology_eq_topology (X : QuantaleCat.{u} Q) :
    X.centeredBallTopology = X.topology := by
  ext U
  exact (X.isOpen_topology_iff U).symm

/-- Characterization of neighborhoods in Flagg's open-ball topology `X.topology`: `U` is a
neighborhood of `x` if and only if there exists `r` well below `⊤` with `X.openBall x r ⊆ U`. -/
theorem mem_nhds_topology_iff (X : QuantaleCat.{u} Q) (x : X) (U : Set X) :
    U ∈ @nhds X X.topology x ↔ ∃ r : Q, Order.WellBelow r (⊤ : Q) ∧ X.openBall x r ⊆ U := by
  let _ : TopologicalSpace X := X.topology
  rw [X.isTopologicalBasis_openBallFamily.mem_nhds_iff]
  constructor
  · rintro ⟨B, ⟨z, r, -, rfl⟩, hxz, hBU⟩
    obtain ⟨s, hs, hsub⟩ := X.exists_openBall_subset_openBall hxz
    exact ⟨s, hs, hsub.trans hBU⟩
  · rintro ⟨r, hr, hsub⟩
    exact ⟨X.openBall x r, ⟨x, r, hr, rfl⟩, X.mem_openBall_self x hr, hsub⟩

end QuantaleCat

/-- **Continuity of quantale functors.** Every `QuantaleFunctor f : X → Y` between `Q`-enriched
categories over a unital value quantale `Q` is continuous with respect to Flagg's open-ball
topologies `X.topology` and `Y.topology`. -/
theorem QuantaleFunctor.continuous [IsValueQuantale Q] {X Y : QuantaleCat.{u} Q}
    (f : QuantaleFunctor X Y) :
    @Continuous X Y X.topology Y.topology f := by
  let _ : TopologicalSpace X := X.topology
  let _ : TopologicalSpace Y := Y.topology
  rw [continuous_def]
  intro U hU
  rw [Y.isOpen_topology_iff] at hU
  rw [X.isOpen_topology_iff]
  intro x hx
  obtain ⟨r, hr, hsub⟩ := hU (f x) hx
  refine ⟨r, hr, fun z hz ↦ hsub ?_⟩
  exact hz.trans_le (f.le_hom x z)

end FlaggTopology

section Witnesses

/-- The dual extended nonnegative reals `ℝ≥0∞ᵒᵈ` (Lawvere's quantale) form an additive quantale
under `+`. -/
scoped instance instIsAddQuantaleOrderDualENNReal : IsAddQuantale (ℝ≥0∞ᵒᵈ) where
  add_sSup_distrib a s := by
    change OrderDual.toDual (OrderDual.ofDual a + sInf (OrderDual.toDual ⁻¹' s)) =
      OrderDual.toDual (⨅ y ∈ s, OrderDual.ofDual a + OrderDual.ofDual y)
    congr 1
    rw [ENNReal.add_sInf]
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun y hy ↦ iInf₂_le (OrderDual.ofDual y) hy
    · refine le_iInf₂ fun x hx ↦ iInf₂_le (OrderDual.toDual x) hx
  sSup_add_distrib s a := by
    change OrderDual.toDual (sInf (OrderDual.toDual ⁻¹' s) + OrderDual.ofDual a) =
      OrderDual.toDual (⨅ y ∈ s, OrderDual.ofDual y + OrderDual.ofDual a)
    congr 1
    rw [ENNReal.sInf_add]
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun y hy ↦ iInf₂_le (OrderDual.ofDual y) hy
    · refine le_iInf₂ fun x hx ↦ iInf₂_le (OrderDual.toDual x) hx

/-- The multiplicative Lawvere quantale `AddQuantaleMul (ℝ≥0∞ᵒᵈ)` is a quantale. -/
instance instIsQuantaleLawvere : IsQuantale (AddQuantaleMul (ℝ≥0∞ᵒᵈ)) :=
  AddQuantaleMul.instIsQuantale

/-- The multiplicative Lawvere quantale `AddQuantaleMul (ℝ≥0∞ᵒᵈ)` is an integral value quantale. -/
instance instIsIntegralQuantaleLawvere : IsIntegralQuantale (AddQuantaleMul (ℝ≥0∞ᵒᵈ)) where
  one_eq_top := AddQuantaleMul.ext rfl

/-- Non-vacuity witness: every preorder `α` yields a `FrameQuantale Bool`-enriched category. -/
@[expose]
noncomputable def QuantaleCat.ofPreorderBool (α : Type u) [Preorder α] :
    QuantaleCat.{u} (FrameQuantale Bool) where
  carrier := α
  hom x y := ⟨by classical exact decide (x ≤ y)⟩
  top_le_self x := by
    classical
    change true ≤ decide (x ≤ x)
    simp
  mul_le_hom x y z := by
    classical
    change (decide (x ≤ z) && decide (z ≤ y)) ≤ decide (x ≤ y)
    by_cases h1 : x ≤ z
    · by_cases h2 : z ≤ y
      · simp only [h1, h2, h1.trans h2, decide_true, Bool.and_self, le_refl]
      · simp only [h2, decide_false, Bool.and_false, Bool.false_le]
    · simp only [h1, decide_false, Bool.false_and, Bool.false_le]

/-- Evaluation of `hom` on `QuantaleCat.ofPreorderBool`. -/
@[simp, grind =]
theorem QuantaleCat.ofPreorderBool_hom (α : Type u) [Preorder α] (x y : α) :
    (QuantaleCat.ofPreorderBool α).hom x y = ⟨by classical exact decide (x ≤ y)⟩ := rfl

/-- Non-vacuity witness: a two-point `AddQuantaleMul (ℝ≥0∞ᵒᵈ)`-enriched category (Lawvere metric
space) illustrating nontrivial Flagg open-ball topology. -/
@[expose]
def QuantaleCat.lawvereExample : QuantaleCat.{0} (AddQuantaleMul (ℝ≥0∞ᵒᵈ)) where
  carrier := Bool
  hom x y := ⟨OrderDual.toDual (if x = y then 0 else 1)⟩
  top_le_self x := by
    change (if x = x then (0 : ℝ≥0∞) else 1) ≤ (0 : ℝ≥0∞)
    simp
  mul_le_hom x y z := by
    change (if x = y then (0 : ℝ≥0∞) else 1) ≤
      (if x = z then (0 : ℝ≥0∞) else 1) + (if z = y then (0 : ℝ≥0∞) else 1)
    by_cases hxy : x = y
    · simp [hxy]
    · by_cases hxz : x = z
      · subst hxz
        simp [hxy]
      · simp [hxy, hxz]

/-- Evaluation of `hom` on `QuantaleCat.lawvereExample`. -/
@[simp, grind =]
theorem QuantaleCat.lawvereExample_hom (x y : Bool) :
    QuantaleCat.lawvereExample.hom x y = ⟨OrderDual.toDual (if x = y then 0 else 1)⟩ := rfl

/-- Non-vacuity witness: `QuantaleCat.lawvereExample` is separated and symmetric, and its
Flagg open-ball family is a topological basis for its open-ball topology. -/
theorem QuantaleCat.lawvereExample_properties :
    QuantaleCat.lawvereExample.IsSeparated ∧ QuantaleCat.lawvereExample.IsSymmetric ∧
      @TopologicalSpace.IsTopologicalBasis Bool QuantaleCat.lawvereExample.topology
        QuantaleCat.lawvereExample.openBallFamily := by
  refine ⟨fun (x y : Bool) hxy _ ↦ ?_, fun (x y : Bool) ↦ ?_,
    QuantaleCat.lawvereExample.isTopologicalBasis_openBallFamily⟩
  · have h0 : (if x = y then (0 : ℝ≥0∞) else 1) = 0 :=
      congrArg (OrderDual.ofDual ∘ AddQuantaleMul.val) hxy
    simp only [ite_eq_left_iff, one_ne_zero, imp_false, Decidable.not_not] at h0
    exact h0
  · simp only [QuantaleCat.lawvereExample_hom, eq_comm]

end Witnesses

end Quantale

end PaperLib
