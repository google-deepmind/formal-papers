module

public import PaperLib.CategoryTheory.Abelian.Preabelian.Basic
public import PaperLib.CategoryTheory.Abelian.Preabelian.Strictness
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.MorphismProperty.Limits

import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import PaperLib.CategoryTheory.Abelian.Preabelian.Hierarchy

/-!
# Preabelian Exactness, Induced Kernel/Cokernel Maps, and Bimorphism Calculus of Fractions

This module develops induced kernel and cokernel morphisms on commutative squares together with
their opposite duality, Yakovlev's self-dual characterization of exact composable pairs in
preabelian categories, the Kopylov--Wegner exactness and monomorphism lemmas for semi-abelian
categories, and the Banica--Popescu / Rump / Buan--Marsh characterization of integral
semi-abelian categories via base-change stability and calculi of fractions for bimorphisms under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Note: pushout and pullback pasting cancellation (Kelly's pasting cancellation lemmas) are already
provided in Mathlib by `CategoryTheory.IsPushout.of_left`, `CategoryTheory.IsPushout.of_top`,
`CategoryTheory.IsPullback.of_right`, and `CategoryTheory.IsPullback.of_bot`.

## Main definitions

All public declarations below live in `namespace PaperLib.CategoryTheory.Preabelian`:

- `kernelMapOfCommSq`, `cokernelMapOfCommSq`: induced kernel and cokernel morphisms on commutative
  squares.
- `IsPreabelianExact`, `IsPreabelianCoexact`: Yakovlev exactness and coexactness of composable
  pairs.
- `bimorphisms`: morphism property of morphisms that are both monomorphisms and epimorphisms.

## Main results

All public declarations below live in `namespace PaperLib.CategoryTheory.Preabelian`:

- `kernelMapOfCommSq_comp_ι`, `kernelMapOfCommSq_unique`, `kernelMapOfCommSq_id`,
  `kernelMapOfCommSq_comp`, `π_comp_cokernelMapOfCommSq`, `cokernelMapOfCommSq_unique`,
  `cokernelMapOfCommSq_id`, `cokernelMapOfCommSq_comp`, `kernelMapOfCommSq_op`,
  `cokernelMapOfCommSq_op`, `epi_kernelMapOfCommSq_op_iff`, `mono_kernelMapOfCommSq_op_iff`,
  `mono_cokernelMapOfCommSq_op_iff`, `epi_cokernelMapOfCommSq_op_iff`,
  `isIso_kernelMapOfCommSq_of_isPullback`, `isIso_cokernelMapOfCommSq_of_isPushout`: properties,
  functoriality, pullback/pushout isomorphism bridges, and opposite duality for induced
  kernel/cokernel maps.
- `isPreabelianExact_iff_isPreabelianCoexact`, `isPreabelianExact_op_iff_isPreabelianCoexact`,
  `isPreabelianExact_op_iff`, `isPreabelianCoexact_op_iff`, `isPreabelianExact_of_epi_comp_kernel`,
  `isPreabelianCoexact_of_cokernel_comp_mono`, `isPreabelianExact_iff_isLimit_of_normalMono`,
  `isPreabelianCoexact_iff_isColimit_of_normalEpi`: Yakovlev's self-duality equivalence and
  normality/factorization bridges.
- `mono_of_isColimit_cokernel_of_isPreabelianExact`,
  `epi_of_isLimit_kernel_of_isPreabelianCoexact`,
  `isPreabelianExact_of_isPreabelianCoexact_comp_normalMono`,
  `isPreabelianCoexact_of_isPreabelianExact_normalEpi_comp`: Kopylov--Wegner exactness and
  monomorphism/epimorphism transfer lemmas.
- `isStableUnderBaseChange_bimorphisms_iff_hasRightCalculusOfFractions`,
  `isStableUnderCobaseChange_bimorphisms_iff_hasLeftCalculusOfFractions`,
  `isLeftIntegral_iff_isStableUnderBaseChange_bimorphisms`,
  `isRightIntegral_iff_isStableUnderCobaseChange_bimorphisms`,
  `isIntegral_iff_isStableUnderBaseChange_bimorphisms`,
  `isIntegral_iff_hasCalculusOfFractions_bimorphisms`,
  `hasLeftCalculusOfFractions_bimorphisms_iff_hasRightCalculusOfFractions`: characterizations of
  integral semi-abelian categories via bimorphism base-change stability and calculi of fractions.

## References

* W. Rump, *Almost abelian categories*, Cahiers de Topologie et Géométrie Différentielle
  Catégoriques **42** (2001), 163–225.
* Ya. A. Kopylov and S.-A. Wegner, *On the notion of a semi-abelian category in the sense of
  Palamodov*, Applied Categorical Structures **20** (2012), 531–541,
  doi:10.1007/s10485-011-9249-0.
* J.-P. Schneiders, *Quasi-abelian categories and sheaves*, Mémoires de la Société Mathématique de
  France **76** (1999), doi:10.24033/msmf.389.
* Yaroslav Kopylov, Max Zinchenko, *Some remarks about integral categories*, arXiv:2606.21248
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib

namespace CategoryTheory.Preabelian

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive Opposite

universe v u

/-! ### Induced kernel and cokernel morphisms on commutative squares -/

section CommSqMaps

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsPreabelian C]

/-- The morphism `kernel g ⟶ kernel f` induced by a commutative square `g ≫ β = α ≫ f`. -/
def kernelMapOfCommSq {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'} {β : B ⟶ B'}
    (h : g ≫ β = α ≫ f) : kernel g ⟶ kernel f :=
  kernel.map g f α β h

/-- Definitional characterization of `kernelMapOfCommSq`. -/
theorem kernelMapOfCommSq_def {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'} {β : B ⟶ B'}
    (h : g ≫ β = α ≫ f) :
    kernelMapOfCommSq h = kernel.map g f α β h := by
  rw [← cancel_mono (kernel.ι f), kernel.lift_ι]
  exact kernel.lift_ι _ _ _

/-- Compatibility of `kernelMapOfCommSq` with `kernel.ι`. -/
@[reassoc (attr := simp)]
theorem kernelMapOfCommSq_comp_ι {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'}
    {β : B ⟶ B'} (h : g ≫ β = α ≫ f) :
    kernelMapOfCommSq h ≫ kernel.ι f = kernel.ι g ≫ α :=
  kernel.lift_ι _ _ _

/-- Uniqueness of the induced morphism on kernels. -/
theorem kernelMapOfCommSq_unique {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'}
    {β : B ⟶ B'} (h : g ≫ β = α ≫ f) {m : kernel g ⟶ kernel f}
    (hm : m ≫ kernel.ι f = kernel.ι g ≫ α) :
    m = kernelMapOfCommSq h := by
  rw [← cancel_mono (kernel.ι f), hm, kernelMapOfCommSq_comp_ι]

/-- Identity commutative squares induce the identity morphism on kernels. -/
theorem kernelMapOfCommSq_id {A B : C} (g : A ⟶ B)
    (h : g ≫ 𝟙 B = 𝟙 A ≫ g := by simp) :
    kernelMapOfCommSq h = 𝟙 (kernel g) :=
  (kernelMapOfCommSq_unique h (by simp)).symm

/-- Functoriality of `kernelMapOfCommSq` with respect to horizontal pasting of squares. -/
theorem kernelMapOfCommSq_comp {A B A' B' A'' B'' : C} {g : A ⟶ B} {f : A' ⟶ B'} {k : A'' ⟶ B''}
    {α₁ : A ⟶ A'} {β₁ : B ⟶ B'} {α₂ : A' ⟶ A''} {β₂ : B' ⟶ B''}
    (h₁ : g ≫ β₁ = α₁ ≫ f) (h₂ : f ≫ β₂ = α₂ ≫ k)
    (h₁₂ : g ≫ (β₁ ≫ β₂) = (α₁ ≫ α₂) ≫ k := by rw [← Category.assoc, h₁, Category.assoc, h₂,
      Category.assoc]) :
    kernelMapOfCommSq h₁ ≫ kernelMapOfCommSq h₂ = kernelMapOfCommSq h₁₂ :=
  kernelMapOfCommSq_unique h₁₂ (by simp [Category.assoc])

/-- The morphism `cokernel g ⟶ cokernel f` induced by a commutative square `g ≫ β = α ≫ f`. -/
def cokernelMapOfCommSq {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'} {β : B ⟶ B'}
    (h : g ≫ β = α ≫ f) : cokernel g ⟶ cokernel f :=
  cokernel.map g f α β h.symm

/-- Definitional characterization of `cokernelMapOfCommSq`. -/
theorem cokernelMapOfCommSq_def {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'}
    {β : B ⟶ B'} (h : g ≫ β = α ≫ f) :
    cokernelMapOfCommSq h = cokernel.map g f α β h.symm := by
  rw [← cancel_epi (cokernel.π g), cokernel.π_desc]
  exact cokernel.π_desc _ _ _

/-- Compatibility of `cokernelMapOfCommSq` with `cokernel.π`. -/
@[reassoc (attr := simp)]
theorem π_comp_cokernelMapOfCommSq {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'}
    {β : B ⟶ B'} (h : g ≫ β = α ≫ f) :
    cokernel.π g ≫ cokernelMapOfCommSq h = β ≫ cokernel.π f :=
  cokernel.π_desc _ _ _

/-- Uniqueness of the induced morphism on cokernels. -/
theorem cokernelMapOfCommSq_unique {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'}
    {β : B ⟶ B'} (h : g ≫ β = α ≫ f) {m : cokernel g ⟶ cokernel f}
    (hm : cokernel.π g ≫ m = β ≫ cokernel.π f) :
    m = cokernelMapOfCommSq h := by
  rw [← cancel_epi (cokernel.π g), hm, π_comp_cokernelMapOfCommSq]

/-- Identity commutative squares induce the identity morphism on cokernels. -/
theorem cokernelMapOfCommSq_id {A B : C} (g : A ⟶ B)
    (h : g ≫ 𝟙 B = 𝟙 A ≫ g := by simp) :
    cokernelMapOfCommSq h = 𝟙 (cokernel g) :=
  (cokernelMapOfCommSq_unique h (by simp)).symm

/-- Functoriality of `cokernelMapOfCommSq` with respect to horizontal pasting of squares. -/
theorem cokernelMapOfCommSq_comp {A B A' B' A'' B'' : C} {g : A ⟶ B} {f : A' ⟶ B'} {k : A'' ⟶ B''}
    {α₁ : A ⟶ A'} {β₁ : B ⟶ B'} {α₂ : A' ⟶ A''} {β₂ : B' ⟶ B''}
    (h₁ : g ≫ β₁ = α₁ ≫ f) (h₂ : f ≫ β₂ = α₂ ≫ k)
    (h₁₂ : g ≫ (β₁ ≫ β₂) = (α₁ ≫ α₂) ≫ k := by rw [← Category.assoc, h₁, Category.assoc, h₂,
      Category.assoc]) :
    cokernelMapOfCommSq h₁ ≫ cokernelMapOfCommSq h₂ = cokernelMapOfCommSq h₁₂ :=
  cokernelMapOfCommSq_unique h₁₂ (by simp [Category.assoc])

/-- For a pullback square, the induced morphism on kernels agrees with `kernelIsoOfIsPullback`. -/
theorem kernelMapOfCommSq_eq_kernelIsoOfIsPullback_hom {P E G F : C} {pE : P ⟶ E} {pG : P ⟶ G}
    {f : E ⟶ F} {t : G ⟶ F} (sq : CategoryTheory.IsPullback pE pG f t) :
    kernelMapOfCommSq sq.w.symm = (kernelIsoOfIsPullback sq).hom :=
  (kernelMapOfCommSq_unique sq.w.symm (kernelIsoOfIsPullback_hom_comp_ι sq)).symm

/-- The induced morphism on kernels of a pullback square is an isomorphism. -/
theorem isIso_kernelMapOfCommSq_of_isPullback {P E G F : C} {pE : P ⟶ E} {pG : P ⟶ G}
    {f : E ⟶ F} {t : G ⟶ F} (sq : CategoryTheory.IsPullback pE pG f t) :
    IsIso (kernelMapOfCommSq sq.w.symm) := by
  rw [kernelMapOfCommSq_eq_kernelIsoOfIsPullback_hom sq]
  infer_instance

/-- For a pushout square, the induced morphism on cokernels agrees with
`cokernelIsoOfIsPushout`. -/
theorem cokernelMapOfCommSq_eq_cokernelIsoOfIsPushout_hom {E F G S : C} {g : E ⟶ F} {s : E ⟶ G}
    {sF : F ⟶ S} {sG : G ⟶ S} (sq : CategoryTheory.IsPushout g s sF sG) :
    cokernelMapOfCommSq sq.w = (cokernelIsoOfIsPushout sq).hom :=
  (cokernelMapOfCommSq_unique sq.w (π_comp_cokernelIsoOfIsPushout_hom sq)).symm

/-- The induced morphism on cokernels of a pushout square is an isomorphism. -/
theorem isIso_cokernelMapOfCommSq_of_isPushout {E F G S : C} {g : E ⟶ F} {s : E ⟶ G}
    {sF : F ⟶ S} {sG : G ⟶ S} (sq : CategoryTheory.IsPushout g s sF sG) :
    IsIso (cokernelMapOfCommSq sq.w) := by
  rw [cokernelMapOfCommSq_eq_cokernelIsoOfIsPushout_hom sq]
  infer_instance

/-- Opposite conjugation identifying the induced kernel morphism of the opposite square with the
opposite of the induced cokernel morphism. -/
theorem kernelMapOfCommSq_op {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'} {β : B ⟶ B'}
    (h : g ≫ β = α ≫ f) :
    kernelMapOfCommSq (show f.op ≫ α.op = β.op ≫ g.op by rw [← op_comp, ← op_comp, h]) =
      (kernelOpIso f).hom ≫ (cokernelMapOfCommSq h).op ≫ (kernelOpIso g).inv := by
  refine (kernelMapOfCommSq_unique _ ?_).symm
  simp only [Category.assoc, kernelOpIso_inv_comp_kernel_ι]
  rw [← op_comp, π_comp_cokernelMapOfCommSq, op_comp, kernelOpIso_hom_comp_op_cokernel_π_assoc]

/-- Opposite conjugation identifying the induced cokernel morphism of the opposite square with the
opposite of the induced kernel morphism. -/
theorem cokernelMapOfCommSq_op {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'} {β : B ⟶ B'}
    (h : g ≫ β = α ≫ f) :
    cokernelMapOfCommSq (show f.op ≫ α.op = β.op ≫ g.op by rw [← op_comp, ← op_comp, h]) =
      (cokernelOpIso f).hom ≫ (kernelMapOfCommSq h).op ≫ (cokernelOpIso g).inv := by
  refine (cokernelMapOfCommSq_unique _ ?_).symm
  simp only [cokernel_π_comp_cokernelOpIso_hom_assoc]
  rw [← op_comp_assoc, kernelMapOfCommSq_comp_ι, op_comp, Category.assoc,
    op_kernel_ι_comp_cokernelOpIso_inv]

omit [Preadditive C] [IsPreabelian C] in
private theorem epi_conj_iff {X Y X' Y' : C} (e₁ : X' ≅ X) (u : X ⟶ Y) (e₂ : Y' ≅ Y) :
    Epi (e₁.hom ≫ u ≫ e₂.inv) ↔ Epi u := by
  constructor
  · intro _
    have : Epi (u ≫ e₂.inv) := epi_of_epi e₁.hom (u ≫ e₂.inv)
    have hu : u = (u ≫ e₂.inv) ≫ e₂.hom := by simp
    rw [hu]
    exact epi_comp _ _
  · intro _
    exact epi_comp _ _

omit [Preadditive C] [IsPreabelian C] in
private theorem mono_conj_iff {X Y X' Y' : C} (e₁ : X' ≅ X) (u : X ⟶ Y) (e₂ : Y' ≅ Y) :
    Mono (e₁.hom ≫ u ≫ e₂.inv) ↔ Mono u := by
  constructor
  · intro h
    have : Mono ((e₁.hom ≫ u) ≫ e₂.inv) := by simpa [Category.assoc] using h
    have : Mono (e₁.hom ≫ u) := mono_of_mono (e₁.hom ≫ u) e₂.inv
    have hu : u = e₁.inv ≫ (e₁.hom ≫ u) := by simp
    rw [hu]
    exact mono_comp _ _
  · intro _
    exact mono_comp _ _

/-- The induced kernel morphism of the opposite square is an epimorphism if and only if the induced
cokernel morphism of the original square is a monomorphism. -/
theorem epi_kernelMapOfCommSq_op_iff {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'}
    {β : B ⟶ B'} (h : g ≫ β = α ≫ f) :
    Epi (kernelMapOfCommSq (show f.op ≫ α.op = β.op ≫ g.op by rw [← op_comp, ← op_comp, h])) ↔
      Mono (cokernelMapOfCommSq h) := by
  rw [kernelMapOfCommSq_op h, epi_conj_iff, op_epi_iff]

/-- The induced kernel morphism of the opposite square is a monomorphism if and only if the induced
cokernel morphism of the original square is an epimorphism. -/
theorem mono_kernelMapOfCommSq_op_iff {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'}
    {β : B ⟶ B'} (h : g ≫ β = α ≫ f) :
    Mono (kernelMapOfCommSq (show f.op ≫ α.op = β.op ≫ g.op by rw [← op_comp, ← op_comp, h])) ↔
      Epi (cokernelMapOfCommSq h) := by
  rw [kernelMapOfCommSq_op h, mono_conj_iff, op_mono_iff]

/-- The induced cokernel morphism of the opposite square is a monomorphism if and only if the
induced kernel morphism of the original square is an epimorphism. -/
theorem mono_cokernelMapOfCommSq_op_iff {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'}
    {β : B ⟶ B'} (h : g ≫ β = α ≫ f) :
    Mono (cokernelMapOfCommSq (show f.op ≫ α.op = β.op ≫ g.op by rw [← op_comp, ← op_comp, h])) ↔
      Epi (kernelMapOfCommSq h) := by
  rw [cokernelMapOfCommSq_op h, mono_conj_iff, op_mono_iff]

/-- The induced cokernel morphism of the opposite square is an epimorphism if and only if the
induced kernel morphism of the original square is a monomorphism. -/
theorem epi_cokernelMapOfCommSq_op_iff {A B A' B' : C} {g : A ⟶ B} {f : A' ⟶ B'} {α : A ⟶ A'}
    {β : B ⟶ B'} (h : g ≫ β = α ≫ f) :
    Epi (cokernelMapOfCommSq (show f.op ≫ α.op = β.op ≫ g.op by rw [← op_comp, ← op_comp, h])) ↔
      Mono (kernelMapOfCommSq h) := by
  rw [cokernelMapOfCommSq_op h, epi_conj_iff, op_epi_iff]

end CommSqMaps

/-! ### Yakovlev exactness of composable pairs -/

section YakovlevExactness

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsPreabelian C]

/-- A composable pair `f : X ⟶ Y`, `g : Y ⟶ Z` in a preabelian category is exact (in the sense
of Yakovlev) if `Abelian.image.ι f` is a kernel of `g`. -/
def IsPreabelianExact {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ (w : Abelian.image.ι f ≫ g = 0), Nonempty (IsLimit (KernelFork.ofι (Abelian.image.ι f) w))

/-- Characterization of `IsPreabelianExact`. -/
@[grind =]
theorem isPreabelianExact_iff {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPreabelianExact f g ↔
      ∃ (w : Abelian.image.ι f ≫ g = 0),
        Nonempty (IsLimit (KernelFork.ofι (Abelian.image.ι f) w)) :=
  Iff.rfl

/-- Definitional equality for `IsPreabelianExact`. -/
theorem isPreabelianExact_def {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPreabelianExact f g =
      (∃ (w : Abelian.image.ι f ≫ g = 0),
        Nonempty (IsLimit (KernelFork.ofι (Abelian.image.ι f) w))) :=
  propext (isPreabelianExact_iff f g)

/-- A composable pair `f : X ⟶ Y`, `g : Y ⟶ Z` in a preabelian category is coexact if
`Abelian.coimage.π g` is a cokernel of `f`. -/
def IsPreabelianCoexact {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ (w : f ≫ Abelian.coimage.π g = 0),
    Nonempty (IsColimit (CokernelCofork.ofπ (Abelian.coimage.π g) w))

/-- Characterization of `IsPreabelianCoexact`. -/
@[grind =]
theorem isPreabelianCoexact_iff {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPreabelianCoexact f g ↔
      ∃ (w : f ≫ Abelian.coimage.π g = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ (Abelian.coimage.π g) w)) :=
  Iff.rfl

/-- Definitional equality for `IsPreabelianCoexact`. -/
theorem isPreabelianCoexact_def {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPreabelianCoexact f g =
      (∃ (w : f ≫ Abelian.coimage.π g = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ (Abelian.coimage.π g) w))) :=
  propext (isPreabelianCoexact_iff f g)

/-- An exact composable pair composes to zero. -/
theorem IsPreabelianExact.comp_eq_zero {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsPreabelianExact f g) : f ≫ g = 0 := by
  obtain ⟨w, _⟩ := h
  rw [← Abelian.image.fac f, Category.assoc, w, comp_zero]

/-- A coexact composable pair composes to zero. -/
theorem IsPreabelianCoexact.comp_eq_zero {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsPreabelianCoexact f g) : f ≫ g = 0 := by
  obtain ⟨w, _⟩ := h
  rw [← Abelian.coimage.fac g, reassoc_of% w, zero_comp]

/-- Exactness of `(f, g)` is equivalent to a compatible isomorphism `Abelian.image f ≅ kernel g`. -/
theorem isPreabelianExact_iff_exists_iso {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPreabelianExact f g ↔
      ∃ e : Abelian.image f ≅ kernel g, e.hom ≫ kernel.ι g = Abelian.image.ι f := by
  constructor
  · rintro ⟨w, ⟨hl⟩⟩
    exact ⟨IsLimit.conePointUniqueUpToIso hl (limit.isLimit _),
      IsLimit.conePointUniqueUpToIso_hom_comp hl (limit.isLimit _) WalkingParallelPair.zero⟩
  · rintro ⟨e, he⟩
    have w : Abelian.image.ι f ≫ g = 0 := by
      rw [← he, Category.assoc, kernel.condition, comp_zero]
    refine ⟨w, ⟨IsLimit.ofIsoLimit (kernelIsKernel g) ?_⟩⟩
    exact Fork.ext e.symm (by simp [← he])

/-- Coexactness of `(f, g)` is equivalent to a compatible isomorphism
`cokernel f ≅ Abelian.coimage g`. -/
theorem isPreabelianCoexact_iff_exists_iso {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPreabelianCoexact f g ↔
      ∃ e : cokernel f ≅ Abelian.coimage g, cokernel.π f ≫ e.hom = Abelian.coimage.π g := by
  constructor
  · rintro ⟨w, ⟨hc⟩⟩
    exact ⟨IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) hc,
      IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel f) hc WalkingParallelPair.one⟩
  · rintro ⟨e, he⟩
    have w : f ≫ Abelian.coimage.π g = 0 := by
      rw [← he, cokernel.condition_assoc, zero_comp]
    refine ⟨w, ⟨IsColimit.ofIsoColimit (cokernelIsCokernel f) ?_⟩⟩
    exact Cofork.ext e he

private theorem image_ι_comp_eq_zero_iff {X Y W : C} (f : X ⟶ Y) (u : Y ⟶ W) :
    Abelian.image.ι f ≫ u = 0 ↔ f ≫ u = 0 :=
  ⟨fun h ↦ by rw [← Abelian.image.fac f, Category.assoc, h, comp_zero],
   fun h ↦ by
     have hu : cokernel.π f ≫ cokernel.desc f u h = u := cokernel.π_desc f u h
     rw [← hu, ← Category.assoc]
     have hk : Abelian.image.ι f ≫ cokernel.π f = 0 := kernel.condition (cokernel.π f)
     rw [hk, zero_comp]⟩

private theorem comp_coimage_π_eq_zero_iff {W Y Z : C} (v : W ⟶ Y) (g : Y ⟶ Z) :
    v ≫ Abelian.coimage.π g = 0 ↔ v ≫ g = 0 :=
  ⟨fun h ↦ by rw [← Abelian.coimage.fac g, reassoc_of% h, zero_comp],
   fun h ↦ by
     have hv : kernel.lift g v h ≫ kernel.ι g = v := kernel.lift_ι g v h
     rw [← hv, Category.assoc]
     have hc : kernel.ι g ≫ Abelian.coimage.π g = 0 := cokernel.condition (kernel.ι g)
     rw [hc, comp_zero]⟩

/-- Yakovlev's equivalence: in any preabelian category, a composable pair `(f, g)` is exact if and
only if it is coexact. -/
theorem isPreabelianExact_iff_isPreabelianCoexact {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPreabelianExact f g ↔ IsPreabelianCoexact f g := by
  constructor
  · intro hex
    obtain ⟨e, he⟩ := (isPreabelianExact_iff_exists_iso f g).mp hex
    have hiff : ∀ {W : C} (u : Y ⟶ W), kernel.ι g ≫ u = 0 ↔ f ≫ u = 0 := fun u ↦ by
      rw [← image_ι_comp_eq_zero_iff f u, ← he, Category.assoc]
      exact ⟨fun h ↦ by rw [h, comp_zero],
        fun h ↦ (cancel_epi e.hom).mp (by simpa using h)⟩
    have hw : f ≫ Abelian.coimage.π g = 0 :=
      (hiff (Abelian.coimage.π g)).mp (cokernel.condition (kernel.ι g))
    exact ⟨hw, ⟨CokernelCofork.isColimitOfIsColimitOfIff' (cokernelIsCokernel (kernel.ι g)) f
      (fun _ u ↦ hiff u)⟩⟩
  · intro hco
    obtain ⟨e, he⟩ := (isPreabelianCoexact_iff_exists_iso f g).mp hco
    have hiff : ∀ {W : C} (v : W ⟶ Y), v ≫ cokernel.π f = 0 ↔ v ≫ g = 0 := fun v ↦ by
      rw [← comp_coimage_π_eq_zero_iff v g, ← he, ← Category.assoc]
      exact ⟨fun h ↦ by rw [h, zero_comp],
        fun h ↦ (cancel_mono e.hom).mp (by simpa using h)⟩
    have hw : Abelian.image.ι f ≫ g = 0 :=
      (hiff (Abelian.image.ι f)).mp (kernel.condition (cokernel.π f))
    exact ⟨hw, ⟨KernelFork.isLimitOfIsLimitOfIff' (kernelIsKernel (cokernel.π f)) g
      (fun _ v ↦ hiff v)⟩⟩

/-- Exactness of `(g.op, f.op)` in `Cᵒᵖ` is directly equivalent to coexactness of `(f, g)` in
`C`. -/
theorem isPreabelianExact_op_iff_isPreabelianCoexact {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPreabelianExact g.op f.op ↔ IsPreabelianCoexact f g := by
  rw [isPreabelianExact_iff_exists_iso, isPreabelianCoexact_iff_exists_iso]
  constructor
  · rintro ⟨e, he⟩
    let iso : op (Abelian.coimage g) ≅ op (cokernel f) :=
      (imageOpIso g).symm ≪≫ e ≪≫ kernelOpIso f
    refine ⟨iso.unop, Quiver.Hom.op_inj ?_⟩
    change iso.hom ≫ (cokernel.π f).op = (Abelian.coimage.π g).op
    simp only [iso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      kernelOpIso_hom_comp_op_cokernel_π]
    rw [he, imageOpIso_inv_comp_image_ι]
  · rintro ⟨e, he⟩
    refine ⟨imageOpIso g ≪≫ e.op ≪≫ (kernelOpIso f).symm, ?_⟩
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.op_hom, Category.assoc,
      kernelOpIso_inv_comp_kernel_ι]
    rw [← op_comp, he, imageOpIso_hom_comp_op_coimage_π]

/-- Opposite duality for preabelian exactness. -/
theorem isPreabelianExact_op_iff {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPreabelianExact g.op f.op ↔ IsPreabelianExact f g :=
  (isPreabelianExact_op_iff_isPreabelianCoexact f g).trans
    (isPreabelianExact_iff_isPreabelianCoexact f g).symm

/-- Opposite duality for preabelian coexactness. -/
theorem isPreabelianCoexact_op_iff {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPreabelianCoexact g.op f.op ↔ IsPreabelianCoexact f g :=
  (isPreabelianExact_iff_isPreabelianCoexact g.op f.op).symm.trans
    (isPreabelianExact_op_iff_isPreabelianCoexact f g)

/-- If `f` factors as an epimorphism followed by a kernel of `g`, then `(f, g)` is exact. -/
theorem isPreabelianExact_of_epi_comp_kernel {X K Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (p : X ⟶ K) (k : K ⟶ Y) [Epi p] (hk_zero : k ≫ g = 0)
    (hk : IsLimit (KernelFork.ofι k hk_zero)) (hfac : p ≫ k = f) :
    IsPreabelianExact f g := by
  have hk_nm : NormalMono k := ⟨Z, g, hk_zero, hk⟩
  let e₁ : K ≅ Abelian.image f := imageIsoOfEpiNormalMonoFactorisation p k hk_nm hfac
  let e₂ : K ≅ kernel g := IsLimit.conePointUniqueUpToIso hk (limit.isLimit _)
  rw [isPreabelianExact_iff_exists_iso]
  refine ⟨e₁.symm ≪≫ e₂, ?_⟩
  have he₂ : e₂.hom ≫ kernel.ι g = k :=
    IsLimit.conePointUniqueUpToIso_hom_comp hk (limit.isLimit _) WalkingParallelPair.zero
  have he₁ : e₁.hom ≫ Abelian.image.ι f = k :=
    imageIsoOfEpiNormalMonoFactorisation_hom_comp_image_ι p k hk_nm hfac
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, he₂]
  rw [← he₁, Iso.inv_hom_id_assoc]

/-- Dual to `isPreabelianExact_of_epi_comp_kernel`: if `g` factors as a cokernel of `f` followed
by a monomorphism, then `(f, g)` is coexact. -/
theorem isPreabelianCoexact_of_cokernel_comp_mono {X Y Q Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (q : Y ⟶ Q) (m : Q ⟶ Z) [Mono m] (hq_zero : f ≫ q = 0)
    (hq : IsColimit (CokernelCofork.ofπ q hq_zero)) (hfac : q ≫ m = g) :
    IsPreabelianCoexact f g := by
  have hq_ne : NormalEpi q := ⟨X, f, hq_zero, hq⟩
  let e₁ : Abelian.coimage g ≅ Q := coimageIsoOfNormalEpiMonoFactorisation q m hq_ne hfac
  let e₂ : cokernel f ≅ Q := IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) hq
  rw [isPreabelianCoexact_iff_exists_iso]
  refine ⟨e₂ ≪≫ e₁.symm, ?_⟩
  have he₂ : cokernel.π f ≫ e₂.hom = q :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel f) hq WalkingParallelPair.one
  have he₁ : Abelian.coimage.π g ≫ e₁.hom = q :=
    coimage_π_comp_coimageIsoOfNormalEpiMonoFactorisation_hom q m hq_ne hfac
  simp only [Iso.trans_hom, Iso.symm_hom, reassoc_of% he₂]
  rw [← he₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- When `f` is a normal monomorphism, `(f, g)` is exact if and only if `f` is a kernel of `g`. -/
theorem isPreabelianExact_iff_isLimit_of_normalMono {X Y Z : C} {f : X ⟶ Y} (g : Y ⟶ Z)
    (hf : Nonempty (NormalMono f)) :
    IsPreabelianExact f g ↔ ∃ (w : f ≫ g = 0), Nonempty (IsLimit (KernelFork.ofι f w)) := by
  have : IsIso (Abelian.factorThruImage f) :=
    (nonempty_normalMono_iff_isIso_factorThruImage f).mp hf
  let e₀ : X ≅ Abelian.image f := asIso (Abelian.factorThruImage f)
  have he₀ : e₀.hom ≫ Abelian.image.ι f = f := Abelian.image.fac f
  rw [isPreabelianExact_iff_exists_iso]
  constructor
  · rintro ⟨e, he⟩
    have w : f ≫ g = 0 := by
      rw [← he₀, Category.assoc, ← he, Category.assoc, kernel.condition, comp_zero, comp_zero]
    refine ⟨w, ⟨IsLimit.ofIsoLimit (kernelIsKernel g) ?_⟩⟩
    exact Fork.ext (e₀ ≪≫ e).symm (by simp [← he₀, ← he])
  · rintro ⟨w, ⟨hl⟩⟩
    let e' : X ≅ kernel g := IsLimit.conePointUniqueUpToIso hl (limit.isLimit _)
    have he' : e'.hom ≫ kernel.ι g = f :=
      IsLimit.conePointUniqueUpToIso_hom_comp hl (limit.isLimit _) WalkingParallelPair.zero
    refine ⟨e₀.symm ≪≫ e', ?_⟩
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, he']
    rw [Iso.inv_comp_eq, he₀]

/-- When `g` is a normal epimorphism, `(f, g)` is coexact if and only if `g` is a cokernel of
`f`. -/
theorem isPreabelianCoexact_iff_isColimit_of_normalEpi {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z}
    (hg : Nonempty (NormalEpi g)) :
    IsPreabelianCoexact f g ↔
      ∃ (w : f ≫ g = 0), Nonempty (IsColimit (CokernelCofork.ofπ g w)) := by
  have : IsIso (Abelian.factorThruCoimage g) :=
    (nonempty_normalEpi_iff_isIso_factorThruCoimage g).mp hg
  let e₀ : Abelian.coimage g ≅ Z := asIso (Abelian.factorThruCoimage g)
  have he₀ : Abelian.coimage.π g ≫ e₀.hom = g := Abelian.coimage.fac g
  rw [isPreabelianCoexact_iff_exists_iso]
  constructor
  · rintro ⟨e, he⟩
    have w : f ≫ g = 0 := by
      rw [← he₀, ← he, ← Category.assoc, cokernel.condition_assoc, zero_comp, zero_comp]
    refine ⟨w, ⟨IsColimit.ofIsoColimit (cokernelIsCokernel f) ?_⟩⟩
    exact Cofork.ext (e ≪≫ e₀) (by simp [reassoc_of% he, he₀])
  · rintro ⟨w, ⟨hc⟩⟩
    let e' : cokernel f ≅ Z := IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) hc
    have he' : cokernel.π f ≫ e'.hom = g :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel f) hc WalkingParallelPair.one
    refine ⟨e' ≪≫ e₀.symm, ?_⟩
    simp only [Iso.trans_hom, Iso.symm_hom, reassoc_of% he']
    rw [Iso.comp_inv_eq, he₀]

end YakovlevExactness

/-! ### Kopylov--Wegner exactness lemmas in semi-abelian categories -/

section KopylovWegner

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsPreabelian C]

/-- Kopylov--Wegner: in a left semi-abelian category, if `α` is a cokernel of `β` and `(β, α ≫ ρ)`
is exact, then `ρ` is a monomorphism. -/
theorem mono_of_isColimit_cokernel_of_isPreabelianExact [IsLeftSemiAbelian C]
    {X Y Z W : C} {β : X ⟶ Y} {α : Y ⟶ Z} {ρ : Z ⟶ W}
    (w : β ≫ α = 0) (hα : IsColimit (CokernelCofork.ofπ α w))
    (hex : IsPreabelianExact β (α ≫ ρ)) : Mono ρ := by
  obtain ⟨_, ⟨hc⟩⟩ := (isPreabelianExact_iff_isPreabelianCoexact β (α ≫ ρ)).mp hex
  let e : Abelian.coimage (α ≫ ρ) ≅ Z := IsColimit.coconePointUniqueUpToIso hc hα
  have he : Abelian.coimage.π (α ≫ ρ) ≫ e.hom = α :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hc hα WalkingParallelPair.one
  have hfac : e.hom ≫ ρ = Abelian.factorThruCoimage (α ≫ ρ) := by
    rw [← cancel_epi (Abelian.coimage.π (α ≫ ρ)), reassoc_of% he, Abelian.coimage.fac]
  have : Mono (Abelian.factorThruCoimage (α ≫ ρ)) := mono_factorThruCoimage (α ≫ ρ)
  have : Mono (e.hom ≫ ρ) := hfac ▸ this
  have hρ : ρ = e.inv ≫ (e.hom ≫ ρ) := by simp
  rw [hρ]
  exact mono_comp _ _

/-- Dual to `mono_of_isColimit_cokernel_of_isPreabelianExact`: in a right semi-abelian category,
if `α` is a kernel of `β` and `(ρ ≫ α, β)` is coexact, then `ρ` is an epimorphism. -/
theorem epi_of_isLimit_kernel_of_isPreabelianCoexact [IsRightSemiAbelian C]
    {X Y Z W : C} {ρ : X ⟶ Y} {α : Y ⟶ Z} {β : Z ⟶ W}
    (w : α ≫ β = 0) (hα : IsLimit (KernelFork.ofι α w))
    (hco : IsPreabelianCoexact (ρ ≫ α) β) : Epi ρ := by
  obtain ⟨_, ⟨hl⟩⟩ := (isPreabelianExact_iff_isPreabelianCoexact (ρ ≫ α) β).mpr hco
  let e : Y ≅ Abelian.image (ρ ≫ α) := IsLimit.conePointUniqueUpToIso hα hl
  have he : e.hom ≫ Abelian.image.ι (ρ ≫ α) = α :=
    IsLimit.conePointUniqueUpToIso_hom_comp hα hl WalkingParallelPair.zero
  have hfac : ρ ≫ e.hom = Abelian.factorThruImage (ρ ≫ α) := by
    rw [← cancel_mono (Abelian.image.ι (ρ ≫ α)), Category.assoc, he, Abelian.image.fac]
  have : Epi (Abelian.factorThruImage (ρ ≫ α)) := epi_factorThruImage (ρ ≫ α)
  have : Epi (ρ ≫ e.hom) := hfac ▸ this
  have hρ : ρ = (ρ ≫ e.hom) ≫ e.inv := by simp
  rw [hρ]
  exact epi_comp _ _

/-- Kopylov--Wegner: in a right semi-abelian category, if `ρ` is a normal monomorphism and
`(β ≫ ρ, α)` is coexact, then `(β, ρ ≫ α)` is exact. -/
theorem isPreabelianExact_of_isPreabelianCoexact_comp_normalMono [IsRightSemiAbelian C]
    {X Y Z W : C} {β : X ⟶ Y} {ρ : Y ⟶ Z} {α : Z ⟶ W}
    (hρ : Nonempty (NormalMono ρ)) (hco : IsPreabelianCoexact (β ≫ ρ) α) :
    IsPreabelianExact β (ρ ≫ α) := by
  have := hρ.some
  obtain ⟨w₁, ⟨hl₁⟩⟩ := (isPreabelianExact_iff_isPreabelianCoexact (β ≫ ρ) α).mpr hco
  let e : Abelian.image β ≅ Abelian.image (β ≫ ρ) := imageCompNormalMonoIso β hρ
  have he : e.hom ≫ Abelian.image.ι (β ≫ ρ) = Abelian.image.ι β ≫ ρ :=
    imageCompNormalMonoIso_hom_comp_ι β hρ
  have w₂ : (Abelian.image.ι β ≫ ρ) ≫ α = 0 := by
    rw [← he, Category.assoc, w₁, comp_zero]
  have hl₂ : IsLimit (KernelFork.ofι (Abelian.image.ι β ≫ ρ) w₂) :=
    IsLimit.ofIsoLimit hl₁ (Fork.ext e.symm (by simp [← he]))
  have w₃ : Abelian.image.ι β ≫ (ρ ≫ α) = 0 := by simpa [Category.assoc] using w₂
  refine ⟨w₃, ⟨KernelFork.IsLimit.ofι _ _ (fun {T} s hs ↦
      (KernelFork.IsLimit.lift' hl₂ (s ≫ ρ) (by simpa [Category.assoc] using hs)).val)
    (fun {T} s hs ↦ by
      rw [← cancel_mono ρ, Category.assoc]
      exact (KernelFork.IsLimit.lift' hl₂ (s ≫ ρ)
        (by simpa [Category.assoc] using hs)).property)
    (fun {T} s hs m hm ↦ by
      rw [← cancel_mono (Abelian.image.ι β), hm, ← cancel_mono ρ, Category.assoc]
      exact ((KernelFork.IsLimit.lift' hl₂ (s ≫ ρ)
        (by simpa [Category.assoc] using hs)).property).symm)⟩⟩

/-- Dual to `isPreabelianExact_of_isPreabelianCoexact_comp_normalMono`: in a left semi-abelian
category, if `σ` is a normal epimorphism and `(α, σ ≫ γ)` is exact, then `(α ≫ σ, γ)` is
coexact. -/
theorem isPreabelianCoexact_of_isPreabelianExact_normalEpi_comp [IsLeftSemiAbelian C]
    {X Y Z W : C} {α : X ⟶ Y} {σ : Y ⟶ Z} {γ : Z ⟶ W}
    (hσ : Nonempty (NormalEpi σ)) (hex : IsPreabelianExact α (σ ≫ γ)) :
    IsPreabelianCoexact (α ≫ σ) γ := by
  rw [← isPreabelianExact_op_iff_isPreabelianCoexact, op_comp]
  have hco : IsPreabelianCoexact (γ.op ≫ σ.op) α.op := by
    rw [← op_comp, ← isPreabelianExact_iff_isPreabelianCoexact, isPreabelianExact_op_iff]
    exact hex
  exact isPreabelianExact_of_isPreabelianCoexact_comp_normalMono
    ((nonempty_normalMono_op_iff σ).mpr hσ) hco

end KopylovWegner

/-! ### Bimorphisms and calculus of fractions in integral semi-abelian categories -/

section Bimorphisms

/-- The class of bimorphisms (morphisms that are both monomorphisms and epimorphisms) in `C`. -/
def bimorphisms (C : Type u) [Category.{v} C] : MorphismProperty C :=
  fun _ _ f ↦ Mono f ∧ Epi f

/-- Characterization of `bimorphisms`. -/
@[grind =]
theorem bimorphisms_iff {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    bimorphisms C f ↔ Mono f ∧ Epi f := Iff.rfl

/-- Definitional equality for `bimorphisms`. -/
theorem bimorphisms_def (C : Type u) [Category.{v} C] :
    bimorphisms C = fun _ _ f ↦ Mono f ∧ Epi f := by
  funext _ _ f
  exact propext (bimorphisms_iff f)

/-- The opposite of the class of bimorphisms in `C` is the class of bimorphisms in `Cᵒᵖ`. -/
theorem bimorphisms_op (C : Type u) [Category.{v} C] :
    (bimorphisms C).op = bimorphisms Cᵒᵖ := by
  ext X Y f
  simp only [MorphismProperty.op, bimorphisms_iff, unop_mono_iff, unop_epi_iff, and_comm]

/-- Bimorphisms form a multiplicative morphism property. -/
instance instIsMultiplicativeBimorphisms (C : Type u) [Category.{v} C] :
    (bimorphisms C).IsMultiplicative where
  id_mem _ := ⟨inferInstance, inferInstance⟩
  comp_mem _ _ hf hg :=
    ⟨have := hf.1; have := hg.1; mono_comp _ _,
     have := hf.2; have := hg.2; epi_comp _ _⟩

/-- Bimorphisms respect isomorphisms. -/
instance instRespectsIsoBimorphisms (C : Type u) [Category.{v} C] :
    (bimorphisms C).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ _ _ ↦
    ⟨inferInstance, inferInstance⟩

private theorem isStableUnderBaseChange_op_iff {C : Type u} [Category.{v} C]
    (P : MorphismProperty C) :
    P.op.IsStableUnderBaseChange ↔ P.IsStableUnderCobaseChange :=
  ⟨fun h ↦ ⟨fun sq hf ↦ h.of_isPullback sq.op hf⟩,
   fun h ↦ ⟨fun sq hg ↦ h.of_isPushout sq.unop hg⟩⟩

private theorem hasRightCalculusOfFractions_bimorphisms_op_iff {C : Type u} [Category.{v} C] :
    (bimorphisms Cᵒᵖ).HasRightCalculusOfFractions ↔ (bimorphisms C).HasLeftCalculusOfFractions := by
  rw [← bimorphisms_op]
  exact ⟨fun _ ↦ inferInstanceAs ((bimorphisms C).op.unop.HasLeftCalculusOfFractions),
    fun _ ↦ inferInstance⟩

/-- In any category with pullbacks, bimorphisms are stable under base change if and only if they
admit a calculus of right fractions. -/
theorem isStableUnderBaseChange_bimorphisms_iff_hasRightCalculusOfFractions {C : Type u}
    [Category.{v} C] [HasPullbacks C] :
    (bimorphisms C).IsStableUnderBaseChange ↔ (bimorphisms C).HasRightCalculusOfFractions := by
  constructor
  · intro _
    refine {
      exists_rightFraction := fun {X Y} φ ↦ ?_
      ext := fun {X Y Y'} f₁ f₂ s hs h ↦ ?_ }
    · have sq := CategoryTheory.IsPullback.of_hasPullback φ.f φ.s
      have hp₁ : bimorphisms C (pullback.fst φ.f φ.s) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip φ.hs
      exact ⟨{ X' := pullback φ.f φ.s, s := pullback.fst φ.f φ.s,
               hs := hp₁, f := pullback.snd φ.f φ.s }, pullback.condition⟩
    · have := hs.1
      have hf : f₁ = f₂ := (cancel_mono s).mp h
      exact ⟨X, 𝟙 X, ⟨inferInstance, inferInstance⟩, by rw [hf]⟩
  · intro _
    refine ⟨fun {X Y Y' S f g f' g'} sq hg ↦ ?_⟩
    have := hg.1
    have hmono : Mono g' := sq.mono_snd_of_mono
    let φ : (bimorphisms C).LeftFraction X Y := { Y' := S, f := f, s := g, hs := hg }
    obtain ⟨ψ, hψ⟩ := φ.exists_rightFraction
    let u : ψ.X' ⟶ Y' := sq.lift ψ.f ψ.s hψ.symm
    have hu : u ≫ g' = ψ.s := sq.lift_snd ψ.f ψ.s hψ.symm
    have := ψ.hs.2
    have : Epi (u ≫ g') := hu.symm ▸ this
    exact ⟨hmono, epi_of_epi u g'⟩

/-- In any category with pushouts, bimorphisms are stable under cobase change if and only if they
admit a calculus of left fractions. -/
theorem isStableUnderCobaseChange_bimorphisms_iff_hasLeftCalculusOfFractions {C : Type u}
    [Category.{v} C] [HasPushouts C] :
    (bimorphisms C).IsStableUnderCobaseChange ↔ (bimorphisms C).HasLeftCalculusOfFractions := by
  rw [← isStableUnderBaseChange_op_iff, bimorphisms_op,
    ← hasRightCalculusOfFractions_bimorphisms_op_iff]
  exact isStableUnderBaseChange_bimorphisms_iff_hasRightCalculusOfFractions

section SemiAbelianIntegral

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsPreabelian C]

/-- A left semi-abelian preabelian category is left integral if and only if its bimorphisms are
stable under base change. -/
theorem isLeftIntegral_iff_isStableUnderBaseChange_bimorphisms [IsLeftSemiAbelian C] :
    IsLeftIntegral C ↔ (bimorphisms C).IsStableUnderBaseChange := by
  constructor
  · intro _
    refine ⟨fun {X Y Y' S f g f' g'} sq hg ↦ ?_⟩
    have := hg.1
    exact ⟨sq.mono_snd_of_mono, epi_snd_of_isPullback_of_epi sq hg.2⟩
  · intro _
    rw [isLeftIntegral_iff]
    intro A B D E a b c d sq hd
    let p : D ⟶ Abelian.coimage d := Abelian.coimage.π d
    let m : Abelian.coimage d ⟶ E := Abelian.factorThruCoimage d
    have hfac : p ≫ m = d := Abelian.coimage.fac d
    have hm_mono : Mono m := mono_factorThruCoimage d
    have hm_epi : Epi m := by
      have : Epi (p ≫ m) := by rwa [hfac]
      exact epi_of_epi p m
    have sq₂ := CategoryTheory.IsPullback.of_hasPullback c m
    have hq₁ : bimorphisms C (pullback.fst c m) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback sq₂.flip ⟨hm_mono, hm_epi⟩
    have sq_outer : CategoryTheory.IsPullback b a (p ≫ m) c := by
      simpa [hfac] using sq.flip
    have sq₁ := CategoryTheory.IsPullback.of_bot' sq_outer sq₂.flip
    have hk_epi : Epi (sq₂.flip.lift (b ≫ p) a (by rw [Category.assoc, hfac, ← sq.w])) :=
      epi_snd_of_isPullback_of_normalEpi sq₁ ⟨normalEpiCoimagePi d⟩
    have hcomp : sq₂.flip.lift (b ≫ p) a (by rw [Category.assoc, hfac, ← sq.w]) ≫
        pullback.fst c m = a :=
      sq₂.flip.lift_snd _ _ _
    have := hq₁.2
    rw [← hcomp]
    exact epi_comp _ _

/-- A right semi-abelian preabelian category is right integral if and only if its bimorphisms are
stable under cobase change. -/
theorem isRightIntegral_iff_isStableUnderCobaseChange_bimorphisms [IsRightSemiAbelian C] :
    IsRightIntegral C ↔ (bimorphisms C).IsStableUnderCobaseChange := by
  rw [← isLeftIntegral_opposite_iff, ← isStableUnderBaseChange_op_iff, bimorphisms_op]
  exact isLeftIntegral_iff_isStableUnderBaseChange_bimorphisms

/-- A left semi-abelian preabelian category is left integral if and only if its bimorphisms admit
a calculus of right fractions. -/
theorem isLeftIntegral_iff_hasRightCalculusOfFractions_bimorphisms [IsLeftSemiAbelian C] :
    IsLeftIntegral C ↔ (bimorphisms C).HasRightCalculusOfFractions :=
  isLeftIntegral_iff_isStableUnderBaseChange_bimorphisms.trans
    isStableUnderBaseChange_bimorphisms_iff_hasRightCalculusOfFractions

/-- A right semi-abelian preabelian category is right integral if and only if its bimorphisms admit
a calculus of left fractions. -/
theorem isRightIntegral_iff_hasLeftCalculusOfFractions_bimorphisms [IsRightSemiAbelian C] :
    IsRightIntegral C ↔ (bimorphisms C).HasLeftCalculusOfFractions :=
  isRightIntegral_iff_isStableUnderCobaseChange_bimorphisms.trans
    isStableUnderCobaseChange_bimorphisms_iff_hasLeftCalculusOfFractions

/-- A semi-abelian preabelian category is integral if and only if its bimorphisms are stable under
base change. -/
theorem isIntegral_iff_isStableUnderBaseChange_bimorphisms [IsSemiAbelian C] :
    IsIntegral C ↔ (bimorphisms C).IsStableUnderBaseChange :=
  isIntegral_iff_isLeftIntegral.trans isLeftIntegral_iff_isStableUnderBaseChange_bimorphisms

/-- A semi-abelian preabelian category is integral if and only if its bimorphisms are stable under
cobase change. -/
theorem isIntegral_iff_isStableUnderCobaseChange_bimorphisms [IsSemiAbelian C] :
    IsIntegral C ↔ (bimorphisms C).IsStableUnderCobaseChange :=
  isIntegral_iff_isRightIntegral.trans isRightIntegral_iff_isStableUnderCobaseChange_bimorphisms

/-- A semi-abelian preabelian category is integral if and only if its bimorphisms admit both a
calculus of left fractions and a calculus of right fractions. -/
theorem isIntegral_iff_hasCalculusOfFractions_bimorphisms [IsSemiAbelian C] :
    IsIntegral C ↔
      (bimorphisms C).HasLeftCalculusOfFractions ∧ (bimorphisms C).HasRightCalculusOfFractions :=
  ⟨fun h ↦
    ⟨isRightIntegral_iff_hasLeftCalculusOfFractions_bimorphisms.mp
        (isIntegral_iff_isRightIntegral.mp h),
     isLeftIntegral_iff_hasRightCalculusOfFractions_bimorphisms.mp
        (isIntegral_iff_isLeftIntegral.mp h)⟩,
   fun ⟨_, hr⟩ ↦
     isIntegral_iff_isLeftIntegral.mpr
       (isLeftIntegral_iff_hasRightCalculusOfFractions_bimorphisms.mpr hr)⟩

/-- In a semi-abelian preabelian category, bimorphisms admit a calculus of left fractions if and
only if they admit a calculus of right fractions. -/
theorem hasLeftCalculusOfFractions_bimorphisms_iff_hasRightCalculusOfFractions [IsSemiAbelian C] :
    (bimorphisms C).HasLeftCalculusOfFractions ↔ (bimorphisms C).HasRightCalculusOfFractions :=
  isRightIntegral_iff_hasLeftCalculusOfFractions_bimorphisms.symm.trans <|
    isLeftIntegral_iff_isRightIntegral.symm.trans
      isLeftIntegral_iff_hasRightCalculusOfFractions_bimorphisms

end SemiAbelianIntegral

end Bimorphisms

end CategoryTheory.Preabelian

end PaperLib
