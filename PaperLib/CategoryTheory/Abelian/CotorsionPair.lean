module

public import PaperLib.RepresentationTheory.Tilting.Defs.Coresolution
public import PaperLib.RepresentationTheory.Tilting.Defs.Examples
public import PaperLib.RepresentationTheory.Tilting.Defs.ExtOrthogonal
public import PaperLib.RepresentationTheory.Tilting.Defs.TiltingObject
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic

import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Salce Cotorsion Pairs and Special Approximations

This module develops Salce cotorsion pairs $(\mathcal{A}, \mathcal{B})$, special precovers, and
special preenvelopes in abelian categories admitting $\mathrm{Ext}$ groups, building on
`CategoryTheory.ObjectProperty.extLeftOrthogonal`, `extRightOrthogonal`,
`positiveExtLeftOrthogonal`, and `positiveExtRightOrthogonal`.

## Main declarations

* `CategoryTheory.Abelian.IsExtOrthogonal`: degree-$n$ $\mathrm{Ext}$-orthogonality predicate
  $\mathrm{Ext}^n_{\mathcal{C}}(X, Y) = 0$ on objects $X, Y \in \mathcal{C}$.
* `CategoryTheory.Abelian.SpecialPrecover`, `CategoryTheory.Abelian.HasSpecialPrecover`,
  `CategoryTheory.Abelian.SpecialPreenvelope`, `CategoryTheory.Abelian.HasSpecialPreenvelope`:
  bundled short-exact data and existence predicates for special $\mathcal{A}$-precovers
  $0 \to B_0 \to A_0 \to M \to 0$ and special $\mathcal{B}$-preenvelopes
  $0 \to M \to B^0 \to A^0 \to 0$ relative to $(\mathcal{A}, \mathcal{B})$.
* `CategoryTheory.ObjectProperty.IsClosedUnderKernelsOfEpi`,
  `CategoryTheory.ObjectProperty.IsClosedUnderCokernelsOfMono`: closure of an object property
  under kernels of epimorphisms and cokernels of monomorphisms.
* `CategoryTheory.Abelian.IsCotorsionPair`, `CategoryTheory.Abelian.IsCompleteCotorsionPair`,
  `CategoryTheory.Abelian.IsHereditaryCotorsionPair`: Salce cotorsion pairs
  $\mathcal{A} = {}^{\perp_1}\mathcal{B} \wedge \mathcal{B} = \mathcal{A}^{\perp_1}$ and their
  completeness and hereditariness predicates.
* `CategoryTheory.Abelian.intMod`, `CategoryTheory.Abelian.mulTwoIntHom`,
  `CategoryTheory.Abelian.modTwoIntCoker`, `CategoryTheory.Abelian.modTwoIntCokerIsoZMod`,
  `CategoryTheory.Abelian.not_isClosedUnderCokernelsOfMono_isProjective_ab`,
  `CategoryTheory.Abelian.not_isClosedUnderKernelsOfEpi_isInjective_ab`,
  `CategoryTheory.Abelian.not_isCompleteCotorsionPair_top_top_ab`,
  `CategoryTheory.Abelian.not_isHereditaryCotorsionPair_top_top_ab`:
  canonical $\mathbf{Ab} = \mathbb{Z}\text{-}\mathbf{Mod}$ witnesses separating projectivity,
  injectivity, closure properties, special approximations, and $\mathrm{Ext}^1$-orthogonality.
-/

@[expose] public section

universe w w' v v' u u'

namespace CategoryTheory

open Category Limits Abelian ZeroObject TauCeti

/-! ### Closure under retracts, kernels of epimorphisms, and cokernels of monomorphisms -/

namespace ObjectProperty

section ProjectiveInjectiveRetracts
variable {C : Type u} [Category.{v} C]

/-- Injective objects form a retract-stable object property (hence closed under isomorphisms). -/
instance instIsStableUnderRetractsIsInjective : (isInjective C).IsStableUnderRetracts where
  of_retract r hY := r.injective (i := hY)

end ProjectiveInjectiveRetracts

section KernelCokernelClosure
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- An object property `P` is closed under kernels of epimorphisms if every kernel of an
epimorphism between objects satisfying `P` again satisfies `P`. -/
@[mk_iff]
class IsClosedUnderKernelsOfEpi (P : ObjectProperty C) : Prop where
  /-- Every kernel of an epimorphism between objects in `P` lies in `P`. -/
  kernels_epimorphisms_le :
    (MorphismProperty.ofObjectProperty P P ⊓ MorphismProperty.epimorphisms C).kernels ≤ P

/-- If `P` is closed under kernels of epimorphisms and `k` is a limit kernel fork of an
epimorphism `g : X ⟶ Y` with `P X` and `P Y`, then `P k.pt`. -/
lemma prop_of_isLimit_kernelFork_of_epi (P : ObjectProperty C) [P.IsClosedUnderKernelsOfEpi]
    {X Y : C} {g : X ⟶ Y} [Epi g] {k : KernelFork g} (hk : IsLimit k) (hX : P X) (hY : P Y) :
    P k.pt :=
  IsClosedUnderKernelsOfEpi.kernels_epimorphisms_le _
    (.of_isLimit g k hk ⟨⟨hX, hY⟩, inferInstance⟩)

/-- If `P` is closed under kernels of epimorphisms and `g : X ⟶ Y` is an epimorphism between
objects in `P`, then `P (kernel g)`. -/
lemma prop_kernel_of_epi (P : ObjectProperty C) [P.IsClosedUnderKernelsOfEpi]
    {X Y : C} (g : X ⟶ Y) [Epi g] [HasKernel g] (hX : P X) (hY : P Y) : P (kernel g) :=
  (P.prop_of_isLimit_kernelFork_of_epi (kernelIsKernel g) hX hY :)

/-- Every object property closed under all kernels is closed under kernels of epimorphisms. -/
instance instIsClosedUnderKernelsOfEpiOfKernels (P : ObjectProperty C) [P.IsClosedUnderKernels] :
    P.IsClosedUnderKernelsOfEpi where
  kernels_epimorphisms_le _ h := match h with
    | .of_isLimit _ k hk hfg => P.prop_of_isLimit_kernelFork hk hfg.1.1 hfg.1.2

/-- The top object property `⊤` is closed under kernels of epimorphisms. -/
instance instIsClosedUnderKernelsOfEpiTop : (⊤ : ObjectProperty C).IsClosedUnderKernelsOfEpi :=
  ⟨fun _ _ ↦ trivial⟩

/-- An object property `P` is closed under cokernels of monomorphisms if every cokernel of a
monomorphism between objects satisfying `P` again satisfies `P`. -/
@[mk_iff]
class IsClosedUnderCokernelsOfMono (P : ObjectProperty C) : Prop where
  /-- Every cokernel of a monomorphism between objects in `P` lies in `P`. -/
  cokernels_monomorphisms_le :
    (MorphismProperty.ofObjectProperty P P ⊓ MorphismProperty.monomorphisms C).cokernels ≤ P

/-- If `P` is closed under cokernels of monomorphisms and `k` is a colimit cokernel cofork of a
monomorphism `f : X ⟶ Y` with `P X` and `P Y`, then `P k.pt`. -/
lemma prop_of_isColimit_cokernelCofork_of_mono (P : ObjectProperty C)
    [P.IsClosedUnderCokernelsOfMono] {X Y : C} {f : X ⟶ Y} [Mono f] {k : CokernelCofork f}
    (hk : IsColimit k) (hX : P X) (hY : P Y) : P k.pt :=
  IsClosedUnderCokernelsOfMono.cokernels_monomorphisms_le _
    (.of_isColimit f k hk ⟨⟨hX, hY⟩, inferInstance⟩)

/-- If `P` is closed under cokernels of monomorphisms and `f : X ⟶ Y` is a monomorphism between
objects in `P`, then `P (cokernel f)`. -/
lemma prop_cokernel_of_mono (P : ObjectProperty C) [P.IsClosedUnderCokernelsOfMono]
    {X Y : C} (f : X ⟶ Y) [Mono f] [HasCokernel f] (hX : P X) (hY : P Y) : P (cokernel f) :=
  (P.prop_of_isColimit_cokernelCofork_of_mono (cokernelIsCokernel f) hX hY :)

/-- Every object property closed under all cokernels is closed under cokernels of monomorphisms. -/
instance instIsClosedUnderCokernelsOfMonoOfCokernels (P : ObjectProperty C)
    [P.IsClosedUnderCokernels] : P.IsClosedUnderCokernelsOfMono where
  cokernels_monomorphisms_le _ h := match h with
    | .of_isColimit _ k hk hfg => P.prop_of_isColimit_cokernelCofork hk hfg.1.1 hfg.1.2

/-- The top object property `⊤` is closed under cokernels of monomorphisms. -/
instance instIsClosedUnderCokernelsOfMonoTop :
    (⊤ : ObjectProperty C).IsClosedUnderCokernelsOfMono := ⟨fun _ _ ↦ trivial⟩

end KernelCokernelClosure

section KernelCokernelClosureAbelian
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category, if `P` is closed under kernels of epimorphisms and `S` is short exact
with `P S.X₂` and `P S.X₃`, then `P S.X₁` holds. -/
theorem prop_X₁_of_shortExact_of_isClosedUnderKernelsOfEpi (P : ObjectProperty C)
    [P.IsClosedUnderKernelsOfEpi] {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : P S.X₂) (h₃ : P S.X₃) : P S.X₁ := by
  have := hS.epi_g
  exact P.prop_of_isLimit_kernelFork_of_epi hS.fIsKernel h₂ h₃

/-- In an abelian category, an isomorphism-closed object property `P` is closed under kernels of
epimorphisms iff `P S.X₂` and `P S.X₃` imply `P S.X₁` on every short exact sequence `S`. -/
theorem isClosedUnderKernelsOfEpi_iff_shortExact (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] :
    P.IsClosedUnderKernelsOfEpi ↔
      ∀ ⦃S : ShortComplex C⦄, S.ShortExact → P S.X₂ → P S.X₃ → P S.X₁ := by
  refine ⟨fun _ _ hS h₂ h₃ ↦ P.prop_X₁_of_shortExact_of_isClosedUnderKernelsOfEpi hS h₂ h₃,
    fun h ↦ ⟨?_⟩⟩
  rintro _ ⟨g, k, hk, ⟨hX, hY⟩, hg⟩
  have : Epi g := hg
  exact P.prop_of_iso ((kernelIsKernel g).conePointUniqueUpToIso hk)
    (h (kernelSequence_shortExact g) hX hY)

/-- In an abelian category, if `P` is closed under cokernels of monomorphisms and `S` is short
exact with `P S.X₁` and `P S.X₂`, then `P S.X₃` holds. -/
theorem prop_X₃_of_shortExact_of_isClosedUnderCokernelsOfMono (P : ObjectProperty C)
    [P.IsClosedUnderCokernelsOfMono] {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : P S.X₁) (h₂ : P S.X₂) : P S.X₃ := by
  have := hS.mono_f
  exact P.prop_of_isColimit_cokernelCofork_of_mono hS.gIsCokernel h₁ h₂

/-- In an abelian category, an isomorphism-closed object property `P` is closed under cokernels of
monomorphisms iff `P S.X₁` and `P S.X₂` imply `P S.X₃` on every short exact sequence `S`. -/
theorem isClosedUnderCokernelsOfMono_iff_shortExact (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] :
    P.IsClosedUnderCokernelsOfMono ↔
      ∀ ⦃S : ShortComplex C⦄, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃ := by
  refine ⟨fun _ _ hS h₁ h₂ ↦ P.prop_X₃_of_shortExact_of_isClosedUnderCokernelsOfMono hS h₁ h₂,
    fun h ↦ ⟨?_⟩⟩
  rintro _ ⟨f, k, hk, ⟨hX, hY⟩, hf⟩
  have : Mono f := hf
  exact P.prop_of_iso ((cokernelIsCokernel f).coconePointUniqueUpToIso hk)
    (h (cokernelSequence_shortExact f) hX hY)

/-- In an abelian category, `isProjective C` is closed under kernels of epimorphisms. -/
instance instIsClosedUnderKernelsOfEpiIsProjective :
    (isProjective C).IsClosedUnderKernelsOfEpi := by
  rw [isClosedUnderKernelsOfEpi_iff_shortExact]
  intro S hS h₂ h₃
  have : Projective S.X₂ := h₂; have : Projective S.X₃ := h₃
  let s := hS.splittingOfProjective
  exact ({ i := S.f, r := s.r, retract := s.f_r } : Retract S.X₁ S.X₂).projective

/-- In an abelian category, `isInjective C` is closed under cokernels of monomorphisms. -/
instance instIsClosedUnderCokernelsOfMonoIsInjective :
    (isInjective C).IsClosedUnderCokernelsOfMono := by
  rw [isClosedUnderCokernelsOfMono_iff_shortExact]
  intro S hS h₁ h₂
  have : Injective S.X₁ := h₁; have : Injective S.X₂ := h₂
  let s := hS.splittingOfInjective
  exact ({ i := s.s, r := S.g, retract := s.s_g } : Retract S.X₃ S.X₂).injective

end KernelCokernelClosureAbelian

end ObjectProperty

/-! ### `Ext^n`-orthogonality, special approximations, and Salce cotorsion pairs -/

namespace Abelian

section Definitions
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A bundled special `A`-precover of `M` relative to `(A, B)`: a short exact sequence
`0 ⟶ B₀ ⟶ A₀ ⟶ M ⟶ 0` with `A A₀` and `B B₀`. -/
structure SpecialPrecover (A B : ObjectProperty C) (M : C) where
  /-- Kernel object `B₀` belonging to `B`. -/
  B₀ : C
  /-- Covering object `A₀` belonging to `A`. -/
  A₀ : C
  /-- Kernel monomorphism `f : B₀ ⟶ A₀`. -/
  f : B₀ ⟶ A₀
  /-- Covering epimorphism `g : A₀ ⟶ M`. -/
  g : A₀ ⟶ M
  /-- Vanishing of the composite `f ≫ g = 0`. -/
  zero : f ≫ g = 0
  /-- Exactness witnessing that `0 ⟶ B₀ ⟶ A₀ ⟶ M ⟶ 0` is short exact. -/
  shortExact : (ShortComplex.mk f g zero).ShortExact
  /-- Membership `A A₀` of the covering object. -/
  prop_A₀ : A A₀
  /-- Membership `B B₀` of the kernel object. -/
  prop_B₀ : B B₀

/-- The underlying `ShortComplex C` of a `SpecialPrecover`. -/
abbrev SpecialPrecover.shortComplex {A B : ObjectProperty C} {M : C}
    (p : SpecialPrecover A B M) : ShortComplex C := ShortComplex.mk p.f p.g p.zero

/-- An object `M` admits a special `A`-precover relative to `(A, B)` if there exists a short exact
sequence `0 ⟶ B₀ ⟶ A₀ ⟶ M ⟶ 0` with `A A₀` and `B B₀`. -/
def HasSpecialPrecover (A B : ObjectProperty C) (M : C) : Prop := Nonempty (SpecialPrecover A B M)

/-- Definitional equality for `HasSpecialPrecover A B M`. -/
lemma hasSpecialPrecover_def (A B : ObjectProperty C) (M : C) :
    HasSpecialPrecover A B M = Nonempty (SpecialPrecover A B M) := rfl

/-- Existential characterization of `HasSpecialPrecover A B M`. -/
@[grind =]
theorem hasSpecialPrecover_iff {A B : ObjectProperty C} {M : C} :
    HasSpecialPrecover A B M ↔
      ∃ (B₀ A₀ : C) (f : B₀ ⟶ A₀) (g : A₀ ⟶ M) (h : f ≫ g = 0),
        (ShortComplex.mk f g h).ShortExact ∧ A A₀ ∧ B B₀ :=
  ⟨fun ⟨p⟩ ↦ ⟨p.B₀, p.A₀, p.f, p.g, p.zero, p.shortExact, p.prop_A₀, p.prop_B₀⟩,
    fun ⟨B₀, A₀, f, g, h, hS, hA, hB⟩ ↦ ⟨⟨B₀, A₀, f, g, h, hS, hA, hB⟩⟩⟩

/-- Constructing `HasSpecialPrecover A B S.X₃` directly from a short exact complex `S`. -/
theorem HasSpecialPrecover.of_shortExact {A B : ObjectProperty C} {S : ShortComplex C}
    (hS : S.ShortExact) (hA : A S.X₂) (hB : B S.X₁) : HasSpecialPrecover A B S.X₃ :=
  ⟨⟨S.X₁, S.X₂, S.f, S.g, S.zero, hS, hA, hB⟩⟩

/-- A bundled special `B`-preenvelope of `M` relative to `(A, B)`: a short exact sequence
`0 ⟶ M ⟶ B₀ ⟶ A₀ ⟶ 0` ($0 \to M \to B^0 \to A^0 \to 0$) with `B B₀` and `A A₀`. -/
structure SpecialPreenvelope (A B : ObjectProperty C) (M : C) where
  /-- Enveloping object `B₀` ($B^0$) belonging to `B`. -/
  B₀ : C
  /-- Cokernel object `A₀` ($A^0$) belonging to `A`. -/
  A₀ : C
  /-- Enveloping monomorphism `f : M ⟶ B₀`. -/
  f : M ⟶ B₀
  /-- Cokernel epimorphism `g : B₀ ⟶ A₀`. -/
  g : B₀ ⟶ A₀
  /-- Vanishing of the composite `f ≫ g = 0`. -/
  zero : f ≫ g = 0
  /-- Exactness witnessing that `0 ⟶ M ⟶ B₀ ⟶ A₀ ⟶ 0` is short exact. -/
  shortExact : (ShortComplex.mk f g zero).ShortExact
  /-- Membership `B B₀` of the enveloping object. -/
  prop_B₀ : B B₀
  /-- Membership `A A₀` of the cokernel object. -/
  prop_A₀ : A A₀

/-- The underlying `ShortComplex C` of a `SpecialPreenvelope`. -/
abbrev SpecialPreenvelope.shortComplex {A B : ObjectProperty C} {M : C}
    (p : SpecialPreenvelope A B M) : ShortComplex C := ShortComplex.mk p.f p.g p.zero

/-- An object `M` admits a special `B`-preenvelope relative to `(A, B)` if there exists a short
exact sequence `0 ⟶ M ⟶ B₀ ⟶ A₀ ⟶ 0` with `B B₀` and `A A₀`. -/
def HasSpecialPreenvelope (A B : ObjectProperty C) (M : C) : Prop :=
  Nonempty (SpecialPreenvelope A B M)

/-- Definitional equality for `HasSpecialPreenvelope A B M`. -/
lemma hasSpecialPreenvelope_def (A B : ObjectProperty C) (M : C) :
    HasSpecialPreenvelope A B M = Nonempty (SpecialPreenvelope A B M) := rfl

/-- Existential characterization of `HasSpecialPreenvelope A B M`. -/
@[grind =]
theorem hasSpecialPreenvelope_iff {A B : ObjectProperty C} {M : C} :
    HasSpecialPreenvelope A B M ↔
      ∃ (B₀ A₀ : C) (f : M ⟶ B₀) (g : B₀ ⟶ A₀) (h : f ≫ g = 0),
        (ShortComplex.mk f g h).ShortExact ∧ B B₀ ∧ A A₀ :=
  ⟨fun ⟨p⟩ ↦ ⟨p.B₀, p.A₀, p.f, p.g, p.zero, p.shortExact, p.prop_B₀, p.prop_A₀⟩,
    fun ⟨B₀, A₀, f, g, h, hS, hB, hA⟩ ↦ ⟨⟨B₀, A₀, f, g, h, hS, hB, hA⟩⟩⟩

/-- Constructing `HasSpecialPreenvelope A B S.X₁` directly from a short exact complex `S`. -/
theorem HasSpecialPreenvelope.of_shortExact {A B : ObjectProperty C} {S : ShortComplex C}
    (hS : S.ShortExact) (hB : B S.X₂) (hA : A S.X₃) : HasSpecialPreenvelope A B S.X₁ :=
  ⟨⟨S.X₂, S.X₃, S.f, S.g, S.zero, hS, hB, hA⟩⟩

section WithExt
variable [HasExt.{w} C]

/-- Objects `X, Y : C` are `Ext^n`-orthogonal ($\mathrm{Ext}^n_{\mathcal{C}}(X, Y) = 0$) if every
extension class `e : Ext X Y n` vanishes. -/
def IsExtOrthogonal (X Y : C) (n : ℕ) : Prop := ∀ e : Ext.{w} X Y n, e = 0

/-- Definitional equality for `IsExtOrthogonal X Y n`. -/
lemma isExtOrthogonal_def (X Y : C) (n : ℕ) :
    IsExtOrthogonal.{w} X Y n = ∀ e : Ext.{w} X Y n, e = 0 := rfl

/-- Characterization of `IsExtOrthogonal X Y n` as vanishing of every `Ext X Y n` class. -/
@[grind =]
theorem isExtOrthogonal_iff {X Y : C} {n : ℕ} :
    IsExtOrthogonal.{w} X Y n ↔ ∀ e : Ext.{w} X Y n, e = 0 := Iff.rfl

/-- Because `Ext X Y n` is an additive group, `IsExtOrthogonal X Y n` holds iff `Ext X Y n` is a
subsingleton. -/
theorem isExtOrthogonal_iff_subsingleton {X Y : C} {n : ℕ} :
    IsExtOrthogonal.{w} X Y n ↔ Subsingleton (Ext.{w} X Y n) :=
  ⟨fun h ↦ subsingleton_of_forall_eq 0 h, fun _ _ ↦ Subsingleton.elim _ 0⟩

/-- A pair `(A, B)` of object properties in `C` is a Salce cotorsion pair if
`A = B.extLeftOrthogonal 1` ($\mathcal{A} = {}^{\perp_1}\mathcal{B}$) and
`B = A.extRightOrthogonal 1` ($\mathcal{B} = \mathcal{A}^{\perp_1}$). -/
def IsCotorsionPair (A B : ObjectProperty C) : Prop :=
  A = B.extLeftOrthogonal 1 ∧ B = A.extRightOrthogonal 1

/-- Definitional equality for `IsCotorsionPair A B`. -/
lemma isCotorsionPair_def (A B : ObjectProperty C) :
    IsCotorsionPair.{w} A B = (A = B.extLeftOrthogonal 1 ∧ B = A.extRightOrthogonal 1) := rfl

/-- Characterization of `IsCotorsionPair A B` by mutual `Ext¹`-orthogonality equalities. -/
@[grind =]
theorem isCotorsionPair_iff {A B : ObjectProperty C} :
    IsCotorsionPair.{w} A B ↔ A = B.extLeftOrthogonal 1 ∧ B = A.extRightOrthogonal 1 := Iff.rfl

/-- Left orthogonal equality `A = B.extLeftOrthogonal 1` of a Salce cotorsion pair `(A, B)`. -/
lemma IsCotorsionPair.eq_extLeftOrthogonal {A B : ObjectProperty C}
    (h : IsCotorsionPair.{w} A B) : A = B.extLeftOrthogonal 1 := h.1

/-- Right orthogonal equality `B = A.extRightOrthogonal 1` of a Salce cotorsion pair `(A, B)`. -/
lemma IsCotorsionPair.eq_extRightOrthogonal {A B : ObjectProperty C}
    (h : IsCotorsionPair.{w} A B) : B = A.extRightOrthogonal 1 := h.2

/-- Mutual `Ext¹`-orthogonality of objects in a Salce cotorsion pair `(A, B)`. -/
theorem IsCotorsionPair.ext_one_eq_zero {A B : ObjectProperty C}
    (h : IsCotorsionPair.{w} A B) {X Y : C} (hX : A X) (hY : B Y) (e : Ext.{w} X Y 1) : e = 0 := by
  rw [h.1, ObjectProperty.extLeftOrthogonal_iff] at hX; exact hX hY e

/-- A pair `(A, B)` is a complete Salce cotorsion pair if it is a Salce cotorsion pair and every
object `M : C` admits both a special `A`-precover and a special `B`-preenvelope. -/
def IsCompleteCotorsionPair (A B : ObjectProperty C) : Prop :=
  IsCotorsionPair.{w} A B ∧ ∀ M : C, HasSpecialPrecover A B M ∧ HasSpecialPreenvelope A B M

/-- Definitional equality for `IsCompleteCotorsionPair A B`. -/
lemma isCompleteCotorsionPair_def (A B : ObjectProperty C) :
    IsCompleteCotorsionPair.{w} A B = (IsCotorsionPair.{w} A B ∧
      ∀ M : C, HasSpecialPrecover A B M ∧ HasSpecialPreenvelope A B M) := rfl

/-- Characterization of `IsCompleteCotorsionPair A B`. -/
@[grind =]
theorem isCompleteCotorsionPair_iff {A B : ObjectProperty C} :
    IsCompleteCotorsionPair.{w} A B ↔ IsCotorsionPair.{w} A B ∧
      ∀ M : C, HasSpecialPrecover A B M ∧ HasSpecialPreenvelope A B M := Iff.rfl

/-- Every complete Salce cotorsion pair is a Salce cotorsion pair. -/
lemma IsCompleteCotorsionPair.isCotorsionPair {A B : ObjectProperty C}
    (h : IsCompleteCotorsionPair.{w} A B) : IsCotorsionPair.{w} A B := h.1

/-- Every object `M` admits a special `A`-precover in a complete Salce cotorsion pair `(A, B)`. -/
lemma IsCompleteCotorsionPair.hasSpecialPrecover {A B : ObjectProperty C}
    (h : IsCompleteCotorsionPair.{w} A B) (M : C) : HasSpecialPrecover A B M := (h.2 M).1

/-- Every object `M` admits a special `B`-preenvelope in a complete Salce cotorsion pair
`(A, B)`. -/
lemma IsCompleteCotorsionPair.hasSpecialPreenvelope {A B : ObjectProperty C}
    (h : IsCompleteCotorsionPair.{w} A B) (M : C) : HasSpecialPreenvelope A B M := (h.2 M).2

/-- A pair `(A, B)` is a hereditary Salce cotorsion pair if it is a Salce cotorsion pair, `A` is
closed under kernels of epimorphisms, `B` is closed under cokernels of monomorphisms, and
`Ext^{n+1}(X, Y) = 0` for all `X ∈ A`, `Y ∈ B`, and `n : ℕ`. -/
def IsHereditaryCotorsionPair (A B : ObjectProperty C) : Prop :=
  IsCotorsionPair.{w} A B ∧ A.IsClosedUnderKernelsOfEpi ∧ B.IsClosedUnderCokernelsOfMono ∧
    ∀ ⦃X Y : C⦄ (n : ℕ), A X → B Y → IsExtOrthogonal.{w} X Y (n + 1)

/-- Definitional equality for `IsHereditaryCotorsionPair A B`. -/
lemma isHereditaryCotorsionPair_def (A B : ObjectProperty C) :
    IsHereditaryCotorsionPair.{w} A B =
      (IsCotorsionPair.{w} A B ∧ A.IsClosedUnderKernelsOfEpi ∧ B.IsClosedUnderCokernelsOfMono ∧
        ∀ ⦃X Y : C⦄ (n : ℕ), A X → B Y → IsExtOrthogonal.{w} X Y (n + 1)) := rfl

/-- Characterization of `IsHereditaryCotorsionPair A B`. -/
@[grind =]
theorem isHereditaryCotorsionPair_iff {A B : ObjectProperty C} :
    IsHereditaryCotorsionPair.{w} A B ↔
      IsCotorsionPair.{w} A B ∧ A.IsClosedUnderKernelsOfEpi ∧ B.IsClosedUnderCokernelsOfMono ∧
        ∀ ⦃X Y : C⦄ (n : ℕ), A X → B Y → IsExtOrthogonal.{w} X Y (n + 1) := Iff.rfl

/-- Every hereditary Salce cotorsion pair is a Salce cotorsion pair. -/
lemma IsHereditaryCotorsionPair.isCotorsionPair {A B : ObjectProperty C}
    (h : IsHereditaryCotorsionPair.{w} A B) : IsCotorsionPair.{w} A B := h.1

/-- In a hereditary Salce cotorsion pair `(A, B)`, `A` is closed under kernels of epimorphisms. -/
lemma IsHereditaryCotorsionPair.isClosedUnderKernelsOfEpi {A B : ObjectProperty C}
    (h : IsHereditaryCotorsionPair.{w} A B) : A.IsClosedUnderKernelsOfEpi := h.2.1

/-- In a hereditary Salce cotorsion pair `(A, B)`, `B` is closed under cokernels of
monomorphisms. -/
lemma IsHereditaryCotorsionPair.isClosedUnderCokernelsOfMono {A B : ObjectProperty C}
    (h : IsHereditaryCotorsionPair.{w} A B) : B.IsClosedUnderCokernelsOfMono := h.2.2.1

/-- Higher `Ext`-vanishing `Ext^{n+1}(X, Y) = 0` in a hereditary Salce cotorsion pair. -/
theorem IsHereditaryCotorsionPair.ext_succ_eq_zero {A B : ObjectProperty C}
    (h : IsHereditaryCotorsionPair.{w} A B) {X Y : C} (n : ℕ) (hX : A X) (hY : B Y)
    (e : Ext.{w} X Y (n + 1)) : e = 0 := h.2.2.2 n hX hY e

/-- In a hereditary Salce cotorsion pair `(A, B)`, `A = B.positiveExtLeftOrthogonal` and
`B = A.positiveExtRightOrthogonal`. -/
theorem IsHereditaryCotorsionPair.eq_positiveExtOrthogonal {A B : ObjectProperty C}
    (h : IsHereditaryCotorsionPair.{w} A B) :
    A = B.positiveExtLeftOrthogonal ∧ B = A.positiveExtRightOrthogonal := by
  refine ⟨le_antisymm (fun X hX ↦ ObjectProperty.positiveExtLeftOrthogonal_iff.mpr fun k ↦
      ObjectProperty.extLeftOrthogonal_iff.mpr fun Y hY e ↦ h.ext_succ_eq_zero k hX hY e) ?_,
    le_antisymm (fun Y hY ↦ ObjectProperty.positiveExtRightOrthogonal_iff.mpr fun k ↦
      ObjectProperty.extRightOrthogonal_iff.mpr fun X hX e ↦ h.ext_succ_eq_zero k hX hY e) ?_⟩
  · rw [h.1.1]; exact fun X hX ↦ (ObjectProperty.positiveExtLeftOrthogonal_iff.mp hX) 0
  · rw [h.1.2]; exact fun Y hY ↦ (ObjectProperty.positiveExtRightOrthogonal_iff.mp hY) 0

end WithExt

/-- Universe invariance of `IsExtOrthogonal` across any two `[HasExt C]` instances. -/
theorem isExtOrthogonal_iff_chgUniv [h₁ : HasExt.{w} C] [h₂ : HasExt.{w'} C] {X Y : C} {n : ℕ} :
    @IsExtOrthogonal C _ _ h₁ X Y n ↔ @IsExtOrthogonal C _ _ h₂ X Y n := by
  rw [@isExtOrthogonal_iff_subsingleton C _ _ h₁, @isExtOrthogonal_iff_subsingleton C _ _ h₂]
  exact (@Ext.chgUniv C _ _ h₁ h₂ X Y n).subsingleton_congr

end Definitions

/-! ### Part (1): Trivial special approximations -/

section TrivialApproximations
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- When `B` contains all zero objects (`[B.ContainsZero] [B.IsClosedUnderIsomorphisms]`), every
`M` satisfying `A M` admits the trivial special `A`-precover `0 ⟶ kernel (𝟙 M) ⟶ M ⟶ M ⟶ 0`. -/
noncomputable def SpecialPrecover.trivial {A B : ObjectProperty C}
    [B.ContainsZero] [B.IsClosedUnderIsomorphisms] {M : C} (hM : A M) :
    SpecialPrecover A B M :=
  ⟨kernel (𝟙 M), M, kernel.ι (𝟙 M), 𝟙 M, kernel.condition (𝟙 M),
    kernelSequence_shortExact (𝟙 M), hM, B.prop_of_isZero (isZero_kernel_of_mono (𝟙 M))⟩

/-- Every `M ∈ A` admits a special `A`-precover `0 ⟶ kernel (𝟙 M) ⟶ M ⟶ M ⟶ 0` whenever `B`
contains all zero objects. -/
theorem hasSpecialPrecover_of_containsZero {A B : ObjectProperty C}
    (hB : ∀ Z : C, IsZero Z → B Z) {M : C} (hM : A M) : HasSpecialPrecover A B M :=
  ⟨⟨kernel (𝟙 M), M, kernel.ι (𝟙 M), 𝟙 M, kernel.condition (𝟙 M),
    kernelSequence_shortExact (𝟙 M), hM, hB _ (isZero_kernel_of_mono (𝟙 M))⟩⟩

/-- Dually, when `A` contains all zero objects (`[A.ContainsZero] [A.IsClosedUnderIsomorphisms]`),
every `M` satisfying `B M` admits the trivial special `B`-preenvelope
`0 ⟶ M ⟶ M ⟶ cokernel (𝟙 M) ⟶ 0`. -/
noncomputable def SpecialPreenvelope.trivial {A B : ObjectProperty C}
    [A.ContainsZero] [A.IsClosedUnderIsomorphisms] {M : C} (hM : B M) :
    SpecialPreenvelope A B M :=
  ⟨M, cokernel (𝟙 M), 𝟙 M, cokernel.π (𝟙 M), cokernel.condition (𝟙 M),
    cokernelSequence_shortExact (𝟙 M), hM, A.prop_of_isZero (isZero_cokernel_of_epi (𝟙 M))⟩

/-- Every `M ∈ B` admits a special `B`-preenvelope `0 ⟶ M ⟶ M ⟶ cokernel (𝟙 M) ⟶ 0` whenever
`A` contains all zero objects. -/
theorem hasSpecialPreenvelope_of_containsZero {A B : ObjectProperty C}
    (hA : ∀ Z : C, IsZero Z → A Z) {M : C} (hM : B M) : HasSpecialPreenvelope A B M :=
  ⟨⟨M, cokernel (𝟙 M), 𝟙 M, cokernel.π (𝟙 M), cokernel.condition (𝟙 M),
    cokernelSequence_shortExact (𝟙 M), hM, hA _ (isZero_cokernel_of_epi (𝟙 M))⟩⟩

end TrivialApproximations

end Abelian

/-! ### Parts (2) & (3): Antitone Galois connection and projective/injective inclusions -/

namespace ObjectProperty

section GaloisAndProjectiveInjective
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- Characterization of `B.extLeftOrthogonal n` via `Abelian.IsExtOrthogonal`. -/
theorem extLeftOrthogonal_iff_isExtOrthogonal (B : ObjectProperty C) (n : ℕ) (X : C) :
    B.extLeftOrthogonal n X ↔ ∀ ⦃Y : C⦄, B Y → IsExtOrthogonal.{w} X Y n := extLeftOrthogonal_iff

/-- Characterization of `A.extRightOrthogonal n` via `Abelian.IsExtOrthogonal`. -/
theorem extRightOrthogonal_iff_isExtOrthogonal (A : ObjectProperty C) (n : ℕ) (Y : C) :
    A.extRightOrthogonal n Y ↔ ∀ ⦃X : C⦄, A X → IsExtOrthogonal.{w} X Y n := extRightOrthogonal_iff

/-- In each degree `n : ℕ`, `(extRightOrthogonal · n, extLeftOrthogonal · n)` forms an antitone
Galois connection between `ObjectProperty C` and `(ObjectProperty C)ᵒᵈ`. -/
theorem gc_extRightOrthogonal_extLeftOrthogonal (n : ℕ) :
    GaloisConnection (OrderDual.toDual (α := ObjectProperty C) ∘ fun A ↦ A.extRightOrthogonal n)
      ((fun B : ObjectProperty C ↦ B.extLeftOrthogonal n) ∘ OrderDual.ofDual) :=
  fun _ _ ↦
    ⟨fun h _ hAX ↦ extLeftOrthogonal_iff.mpr fun Y hBY e ↦
        (extRightOrthogonal_iff.mp (h Y hBY)) hAX e,
     fun h _ hBY ↦ extRightOrthogonal_iff.mpr fun X hAX e ↦
        (extLeftOrthogonal_iff.mp (h X hAX)) hBY e⟩

/-- Antitone Galois equivalence `A ≤ B.extLeftOrthogonal n ↔ B ≤ A.extRightOrthogonal n` (for
`n = 1`, $\mathcal{A} \subseteq {}^{\perp_1}\mathcal{B} \iff
\mathcal{B} \subseteq \mathcal{A}^{\perp_1}$). -/
theorem le_extLeftOrthogonal_iff_le_extRightOrthogonal (A B : ObjectProperty C) (n : ℕ) :
    A ≤ B.extLeftOrthogonal n ↔ B ≤ A.extRightOrthogonal n :=
  (gc_extRightOrthogonal_extLeftOrthogonal (C := C) n A (OrderDual.toDual B)).symm

/-- Inflationary law `A ≤ (A.extRightOrthogonal n).extLeftOrthogonal n` (for `n = 1`,
$\mathcal{A} \subseteq {}^{\perp_1}(\mathcal{A}^{\perp_1})$). -/
theorem le_extLeftOrthogonal_extRightOrthogonal (A : ObjectProperty C) (n : ℕ) :
    A ≤ (A.extRightOrthogonal n).extLeftOrthogonal n :=
  (gc_extRightOrthogonal_extLeftOrthogonal (C := C) n).le_u_l A

/-- Inflationary law `B ≤ (B.extLeftOrthogonal n).extRightOrthogonal n` (for `n = 1`,
$\mathcal{B} \subseteq ({}^{\perp_1}\mathcal{B})^{\perp_1}$). -/
theorem le_extRightOrthogonal_extLeftOrthogonal (B : ObjectProperty C) (n : ℕ) :
    B ≤ (B.extLeftOrthogonal n).extRightOrthogonal n :=
  (gc_extRightOrthogonal_extLeftOrthogonal (C := C) n).dual.le_u_l B

/-- Triple-orthogonal identity
`((A.extRightOrthogonal n).extLeftOrthogonal n).extRightOrthogonal n = A.extRightOrthogonal n`. -/
@[simp] theorem extRightOrthogonal_extLeftOrthogonal_extRightOrthogonal
    (A : ObjectProperty C) (n : ℕ) :
    ((A.extRightOrthogonal n).extLeftOrthogonal n).extRightOrthogonal n = A.extRightOrthogonal n :=
  (gc_extRightOrthogonal_extLeftOrthogonal (C := C) n).l_u_l_eq_l A

/-- Triple-orthogonal identity
`((B.extLeftOrthogonal n).extRightOrthogonal n).extLeftOrthogonal n = B.extLeftOrthogonal n`. -/
@[simp] theorem extLeftOrthogonal_extRightOrthogonal_extLeftOrthogonal
    (B : ObjectProperty C) (n : ℕ) :
    ((B.extLeftOrthogonal n).extRightOrthogonal n).extLeftOrthogonal n = B.extLeftOrthogonal n :=
  (gc_extRightOrthogonal_extLeftOrthogonal (C := C) n).dual.l_u_l_eq_l B

/-- Positive-degree left `Ext`-orthogonality implies degree-`n + 1` left `Ext`-orthogonality. -/
lemma positiveExtLeftOrthogonal_le_extLeftOrthogonal_succ (B : ObjectProperty C) (n : ℕ) :
    B.positiveExtLeftOrthogonal ≤ B.extLeftOrthogonal (n + 1) :=
  fun _ hX ↦ (positiveExtLeftOrthogonal_iff.mp hX) n

/-- Positive-degree right `Ext`-orthogonality implies degree-`n + 1` right `Ext`-orthogonality. -/
lemma positiveExtRightOrthogonal_le_extRightOrthogonal_succ (A : ObjectProperty C) (n : ℕ) :
    A.positiveExtRightOrthogonal ≤ A.extRightOrthogonal (n + 1) :=
  fun _ hY ↦ (positiveExtRightOrthogonal_iff.mp hY) n

/-- Every projective object belongs to `B.extLeftOrthogonal (n + 1)`:
`isProjective C ≤ B.extLeftOrthogonal (n + 1)`. -/
theorem isProjective_le_extLeftOrthogonal_succ (B : ObjectProperty C) (n : ℕ) :
    isProjective C ≤ B.extLeftOrthogonal (n + 1) :=
  fun X hX ↦ by have : Projective X := hX; exact B.extLeftOrthogonal_of_projective X n

/-- In particular, $\mathcal{P}_{\mathrm{proj}} \subseteq {}^{\perp_1}\mathcal{B}$:
`isProjective C ≤ B.extLeftOrthogonal 1`. -/
theorem isProjective_le_extLeftOrthogonal_one (B : ObjectProperty C) :
    isProjective C ≤ B.extLeftOrthogonal 1 :=
  B.isProjective_le_extLeftOrthogonal_succ 0

/-- Every injective object belongs to `A.extRightOrthogonal (n + 1)`:
`isInjective C ≤ A.extRightOrthogonal (n + 1)`. -/
theorem isInjective_le_extRightOrthogonal_succ (A : ObjectProperty C) (n : ℕ) :
    isInjective C ≤ A.extRightOrthogonal (n + 1) :=
  fun I hI ↦ by have : Injective I := hI; exact A.extRightOrthogonal_of_injective I n

/-- In particular, $\mathcal{I}_{\mathrm{inj}} \subseteq \mathcal{A}^{\perp_1}$:
`isInjective C ≤ A.extRightOrthogonal 1`. -/
theorem isInjective_le_extRightOrthogonal_one (A : ObjectProperty C) :
    isInjective C ≤ A.extRightOrthogonal 1 :=
  A.isInjective_le_extRightOrthogonal_succ 0

end GaloisAndProjectiveInjective

end ObjectProperty

/-! ### Part (4): Splitting of short exact sequences and Salce's retract characterization -/

namespace ShortComplex.ShortExact
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {S : ShortComplex C} (hS : S.ShortExact)

include hS in
/-- The extension class `hS.extClass : Ext S.X₃ S.X₁ 1` of a short exact sequence `S` vanishes if
and only if `S.f` is a split monomorphism. -/
theorem extClass_eq_zero_iff_isSplitMono :
    hS.extClass = (0 : Ext.{w} S.X₃ S.X₁ 1) ↔ IsSplitMono S.f := by
  constructor
  · intro hzero
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS S.X₁ (Ext.mk₀ (𝟙 S.X₁))
      (n₁ := 1) rfl (by simp [hzero])
    refine IsSplitMono.mk' ⟨Ext.addEquiv₀ x, Ext.homEquiv₀.symm.injective ?_⟩
    rw [← Ext.mk₀_addEquiv₀_apply x, Ext.mk₀_comp_mk₀] at hx
    exact hx
  · intro hf
    have hcomp := hS.extClass_comp_assoc (Ext.mk₀ (retraction S.f)) (h := add_zero 1)
    rw [Ext.mk₀_comp_mk₀, IsSplitMono.id S.f, Ext.comp_mk₀_id] at hcomp
    exact hcomp

include hS in
/-- The extension class `hS.extClass : Ext S.X₃ S.X₁ 1` of a short exact sequence `S` vanishes if
and only if `S.g` is a split epimorphism. -/
theorem extClass_eq_zero_iff_isSplitEpi :
    hS.extClass = (0 : Ext.{w} S.X₃ S.X₁ 1) ↔ IsSplitEpi S.g :=
  hS.extClass_eq_zero_iff_isSplitMono.trans hS.isSplitMono_f_iff_isSplitEpi_g

include hS in
/-- If `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is short exact and `Ext¹(X₃, X₁) = 0`, then `S.f` is a split
monomorphism. -/
theorem isSplitMono_f_of_isExtOrthogonal_one (h : IsExtOrthogonal.{w} S.X₃ S.X₁ 1) :
    IsSplitMono S.f :=
  hS.extClass_eq_zero_iff_isSplitMono.mp (h hS.extClass)

include hS in
/-- If `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is short exact and `Ext¹(X₃, X₁) = 0`, then `S.g` is a split
epimorphism. -/
theorem isSplitEpi_g_of_isExtOrthogonal_one (h : IsExtOrthogonal.{w} S.X₃ S.X₁ 1) :
    IsSplitEpi S.g :=
  hS.extClass_eq_zero_iff_isSplitEpi.mp (h hS.extClass)

include hS in
/-- If `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is short exact and `Ext¹(X₃, X₁) = 0`, then `S.g` admits a
section `s : X₃ ⟶ X₂` satisfying `s ≫ S.g = 𝟙 X₃`. -/
theorem exists_section_of_isExtOrthogonal_one (h : IsExtOrthogonal.{w} S.X₃ S.X₁ 1) :
    ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  have := hS.isSplitEpi_g_of_isExtOrthogonal_one h
  exact ⟨section_ S.g, IsSplitEpi.id S.g⟩

include hS in
/-- If `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is short exact and `Ext¹(X₃, X₁) = 0`, then `S.f` admits a
retraction `r : X₂ ⟶ X₁` satisfying `S.f ≫ r = 𝟙 X₁`. -/
theorem exists_retraction_of_isExtOrthogonal_one (h : IsExtOrthogonal.{w} S.X₃ S.X₁ 1) :
    ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ :=
  hS.exists_f_comp_eq_of_ext_eq_zero h (𝟙 S.X₁)

end ShortComplex.ShortExact

namespace ObjectProperty

section SalceRetractCriterion
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- **Salce's retract criterion (left class)**: in a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with `X₂ ∈ B.extLeftOrthogonal 1` and `X₁ ∈ B`, one has
`X₃ ∈ B.extLeftOrthogonal 1` if and only if `X₃` is a retract of `X₂`. -/
theorem extLeftOrthogonal_one_X₃_iff_retract {B : ObjectProperty C} {S : ShortComplex C}
    (hS : S.ShortExact) (h₂ : B.extLeftOrthogonal 1 S.X₂) (h₁ : B S.X₁) :
    B.extLeftOrthogonal 1 S.X₃ ↔ _root_.Nonempty (Retract S.X₃ S.X₂) := by
  refine ⟨fun h₃ ↦ ?_, fun ⟨r⟩ ↦ (B.extLeftOrthogonal 1).prop_of_retract r h₂⟩
  obtain ⟨s, hs⟩ := hS.exists_section_of_isExtOrthogonal_one
    (fun e ↦ (extLeftOrthogonal_iff.mp h₃) h₁ e)
  exact ⟨{ i := s, r := S.g, retract := hs }⟩

/-- **Salce's retract criterion (right class)**: in a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with `X₂ ∈ A.extRightOrthogonal 1` and `X₃ ∈ A`, one has
`X₁ ∈ A.extRightOrthogonal 1` if and only if `X₁` is a retract of `X₂`. -/
theorem extRightOrthogonal_one_X₁_iff_retract {A : ObjectProperty C} {S : ShortComplex C}
    (hS : S.ShortExact) (h₂ : A.extRightOrthogonal 1 S.X₂) (h₃ : A S.X₃) :
    A.extRightOrthogonal 1 S.X₁ ↔ _root_.Nonempty (Retract S.X₁ S.X₂) := by
  refine ⟨fun h₁ ↦ ?_, fun ⟨r⟩ ↦ (A.extRightOrthogonal 1).prop_of_retract r h₂⟩
  obtain ⟨r, hr⟩ := hS.exists_retraction_of_isExtOrthogonal_one
    (fun e ↦ (extRightOrthogonal_iff.mp h₁) h₃ e)
  exact ⟨{ i := S.f, r := r, retract := hr }⟩

end SalceRetractCriterion

end ObjectProperty

/-! ### Part (5): Exact adjunction transfer -/

namespace Adjunction
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Under an adjunction `adj : F ⊣ G` between exact additive functors, `F.obj X` and `Y` are
`Ext^n`-orthogonal in `D` if and only if `X` and `G.obj Y` are `Ext^n`-orthogonal in `C`. -/
theorem isExtOrthogonal_iff (adj : F ⊣ G) (X : C) (Y : D) (n : ℕ) :
    IsExtOrthogonal.{w'} (F.obj X) Y n ↔ IsExtOrthogonal.{w} X (G.obj Y) n :=
  ⟨fun h e ↦ adj.extEquiv.symm.injective (by rw [map_zero]; exact h _),
   fun h e ↦ adj.extEquiv.injective (by rw [map_zero]; exact h _)⟩

/-- Subsingleton form of `Adjunction.isExtOrthogonal_iff`:
`Subsingleton (Ext (F.obj X) Y n) ↔ Subsingleton (Ext X (G.obj Y) n)`. -/
theorem subsingleton_ext_iff (adj : F ⊣ G) (X : C) (Y : D) (n : ℕ) :
    Subsingleton (Ext.{w'} (F.obj X) Y n) ↔ Subsingleton (Ext.{w} X (G.obj Y) n) :=
  adj.extEquiv.toEquiv.subsingleton_congr

/-- Under an exact additive adjunction `adj : F ⊣ G`, for every `n : ℕ`,
`A.strictMap F ≤ B.extLeftOrthogonal n ↔ B.strictMap G ≤ A.extRightOrthogonal n`
(for `n = 1`, $F(\mathcal{A}) \subseteq {}^{\perp_1}\mathcal{B} \iff
G(\mathcal{B}) \subseteq \mathcal{A}^{\perp_1}$). -/
theorem strictMap_le_extLeftOrthogonal_iff (adj : F ⊣ G)
    (A : ObjectProperty C) (B : ObjectProperty D) (n : ℕ) :
    A.strictMap F ≤ B.extLeftOrthogonal n ↔ B.strictMap G ≤ A.extRightOrthogonal n := by
  constructor
  · rintro h _ ⟨Y, hBY⟩
    refine ObjectProperty.extRightOrthogonal_iff.mpr fun X hAX ↦ ?_
    exact (adj.isExtOrthogonal_iff X Y n).mp
      ((ObjectProperty.extLeftOrthogonal_iff.mp (h (F.obj X) (A.strictMap_obj F hAX))) hBY)
  · rintro h _ ⟨X, hAX⟩
    refine ObjectProperty.extLeftOrthogonal_iff.mpr fun Y hBY ↦ ?_
    exact (adj.isExtOrthogonal_iff X Y n).mpr
      ((ObjectProperty.extRightOrthogonal_iff.mp (h (G.obj Y) (B.strictMap_obj G hBY))) hAX)

/-- Essential-image form of exact adjunction transfer: for every `n : ℕ`,
`A.map F ≤ B.extLeftOrthogonal n ↔ B.map G ≤ A.extRightOrthogonal n`. -/
theorem map_le_extLeftOrthogonal_iff (adj : F ⊣ G)
    (A : ObjectProperty C) (B : ObjectProperty D) (n : ℕ) :
    A.map F ≤ B.extLeftOrthogonal n ↔ B.map G ≤ A.extRightOrthogonal n := by
  rw [← ObjectProperty.isoClosure_strictMap A F, ← ObjectProperty.isoClosure_strictMap B G,
    ObjectProperty.isoClosure_le_iff, ObjectProperty.isoClosure_le_iff]
  exact adj.strictMap_le_extLeftOrthogonal_iff A B n

end Adjunction

/-! ### Part (6): Canonical projective and injective Salce cotorsion pairs -/

namespace ObjectProperty

section CanonicalProjectiveInjectiveOrthogonals
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- For every `n : ℕ`, `(isProjective C).extRightOrthogonal (n + 1) = ⊤`. -/
@[simp]
theorem extRightOrthogonal_isProjective_succ_eq_top (n : ℕ) :
    (isProjective C).extRightOrthogonal (n + 1) = ⊤ :=
  top_unique fun _ _ ↦ extRightOrthogonal_iff.mpr fun X hX e ↦ by
    have : Projective X := hX; exact Ext.eq_zero_of_projective e

/-- For every `n : ℕ`, `(isInjective C).extLeftOrthogonal (n + 1) = ⊤`. -/
@[simp]
theorem extLeftOrthogonal_isInjective_succ_eq_top (n : ℕ) :
    (isInjective C).extLeftOrthogonal (n + 1) = ⊤ :=
  top_unique fun _ _ ↦ extLeftOrthogonal_iff.mpr fun Y hY e ↦ by
    have : Injective Y := hY; exact Ext.eq_zero_of_injective e

/-- If `C` has enough projectives, `(⊤ : ObjectProperty C).extLeftOrthogonal 1 = isProjective C`. -/
@[simp] theorem extLeftOrthogonal_top_one_eq_isProjective [EnoughProjectives C] :
    (⊤ : ObjectProperty C).extLeftOrthogonal 1 = isProjective C := by
  refine le_antisymm (fun X hX ↦ ?_) ((⊤ : ObjectProperty C).isProjective_le_extLeftOrthogonal_one)
  obtain ⟨s, hs⟩ :=
    (kernelSequence_shortExact (Projective.π X)).exists_section_of_isExtOrthogonal_one
      (fun e ↦ (extLeftOrthogonal_iff.mp hX) trivial e)
  exact ({ i := s, r := Projective.π X, retract := hs } : Retract X (Projective.over X)).projective

/-- If `C` has enough injectives, `(⊤ : ObjectProperty C).extRightOrthogonal 1 = isInjective C`. -/
@[simp] theorem extRightOrthogonal_top_one_eq_isInjective [EnoughInjectives C] :
    (⊤ : ObjectProperty C).extRightOrthogonal 1 = isInjective C := by
  refine le_antisymm (fun Y hY ↦ ?_) ((⊤ : ObjectProperty C).isInjective_le_extRightOrthogonal_one)
  obtain ⟨r, hr⟩ :=
    (cokernelSequence_shortExact (Injective.ι Y)).exists_retraction_of_isExtOrthogonal_one
      (fun e ↦ (extRightOrthogonal_iff.mp hY) trivial e)
  exact ({ i := Injective.ι Y, r := r, retract := hr } : Retract Y (Injective.under Y)).injective

end CanonicalProjectiveInjectiveOrthogonals

end ObjectProperty

namespace Abelian

section CanonicalPairs
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- When `C` has enough projectives, `(isProjective C, ⊤)` is a Salce cotorsion pair on `C`. -/
theorem isCotorsionPair_isProjective_top [EnoughProjectives C] :
    IsCotorsionPair.{w} (isProjective C) ⊤ :=
  ⟨ObjectProperty.extLeftOrthogonal_top_one_eq_isProjective.symm,
    (ObjectProperty.extRightOrthogonal_isProjective_succ_eq_top 0).symm⟩

/-- Canonical projective special precover `0 ⟶ kernel (Projective.π M) ⟶ Projective.over M ⟶ M ⟶ 0`
of an object `M` in an abelian category with enough projectives. -/
noncomputable def SpecialPrecover.projective [EnoughProjectives C] (M : C) :
    SpecialPrecover (isProjective C) ⊤ M :=
  ⟨kernel (Projective.π M), Projective.over M, kernel.ι (Projective.π M), Projective.π M,
    kernel.condition (Projective.π M), kernelSequence_shortExact (Projective.π M),
    inferInstance, True.intro⟩

/-- When `C` has enough projectives, `(isProjective C, ⊤)` is a complete Salce cotorsion pair. -/
theorem isCompleteCotorsionPair_isProjective_top [EnoughProjectives C] :
    IsCompleteCotorsionPair.{w} (isProjective C) ⊤ :=
  ⟨isCotorsionPair_isProjective_top, fun M ↦
    ⟨⟨SpecialPrecover.projective M⟩,
     hasSpecialPreenvelope_of_containsZero (fun _ hZ ↦ hZ.projective) True.intro⟩⟩

/-- When `C` has enough projectives, `(isProjective C, ⊤)` is a hereditary Salce cotorsion pair. -/
theorem isHereditaryCotorsionPair_isProjective_top [EnoughProjectives C] :
    IsHereditaryCotorsionPair.{w} (isProjective C) ⊤ :=
  ⟨isCotorsionPair_isProjective_top, inferInstance, inferInstance,
    fun X _ _ hX _ e ↦ by have : Projective X := hX; exact Ext.eq_zero_of_projective e⟩

/-- When `C` has enough injectives, `(⊤, isInjective C)` is a Salce cotorsion pair on `C`. -/
theorem isCotorsionPair_top_isInjective [EnoughInjectives C] :
    IsCotorsionPair.{w} ⊤ (isInjective C) :=
  ⟨(ObjectProperty.extLeftOrthogonal_isInjective_succ_eq_top 0).symm,
    ObjectProperty.extRightOrthogonal_top_one_eq_isInjective.symm⟩

/-- Canonical injective special preenvelope
`0 ⟶ M ⟶ Injective.under M ⟶ cokernel (Injective.ι M) ⟶ 0` of an object `M` in an abelian category
with enough injectives. -/
noncomputable def SpecialPreenvelope.injective [EnoughInjectives C] (M : C) :
    SpecialPreenvelope ⊤ (isInjective C) M :=
  ⟨Injective.under M, cokernel (Injective.ι M), Injective.ι M, cokernel.π (Injective.ι M),
    cokernel.condition (Injective.ι M), cokernelSequence_shortExact (Injective.ι M),
    inferInstance, True.intro⟩

/-- When `C` has enough injectives, `(⊤, isInjective C)` is a complete Salce cotorsion pair. -/
theorem isCompleteCotorsionPair_top_isInjective [EnoughInjectives C] :
    IsCompleteCotorsionPair.{w} ⊤ (isInjective C) :=
  ⟨isCotorsionPair_top_isInjective, fun M ↦
    ⟨hasSpecialPrecover_of_containsZero (fun _ hZ ↦ hZ.injective) True.intro,
     ⟨SpecialPreenvelope.injective M⟩⟩⟩

/-- When `C` has enough injectives, `(⊤, isInjective C)` is a hereditary Salce cotorsion pair. -/
theorem isHereditaryCotorsionPair_top_isInjective [EnoughInjectives C] :
    IsHereditaryCotorsionPair.{w} ⊤ (isInjective C) :=
  ⟨isCotorsionPair_top_isInjective, inferInstance, inferInstance,
    fun _ Y _ _ hY e ↦ by have : Injective Y := hY; exact Ext.eq_zero_of_injective e⟩

end CanonicalPairs

/-! ### Cotorsion pair and `Ext¹`-orthogonality witnesses in `Ab = ModuleCat ℤ` -/

section AbWitnesses

/-- The regular rank-`1` abelian group $\mathbb{Z}$ as an object of $\mathbf{Ab} =
\mathbb{Z}\text{-}\mathbf{Mod}$. -/
abbrev intMod : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- Multiplication by `2` on $\mathbb{Z}$ in $\mathbf{Ab} = \mathbb{Z}\text{-}\mathbf{Mod}$. -/
noncomputable def mulTwoIntHom : intMod ⟶ intMod := (2 : ℤ) • 𝟙 intMod

/-- Definitional formula for `mulTwoIntHom`. -/
lemma mulTwoIntHom_def : mulTwoIntHom = (2 : ℤ) • 𝟙 intMod := rfl

/-- Applying `mulTwoIntHom` to `x : ℤ` yields `(2 : ℤ) • x`. -/
@[simp, grind =]
lemma mulTwoIntHom_apply (x : intMod) : mulTwoIntHom.hom x = (2 : ℤ) • x := rfl

/-- The cokernel $Q = \mathrm{coker}(2 \cdot \mathrm{id}_{\mathbb{Z}})$ in $\mathbf{Ab}$. -/
noncomputable def modTwoIntCoker : ModuleCat.{0} ℤ := cokernel mulTwoIntHom

/-- Definitional formula for `modTwoIntCoker`. -/
lemma modTwoIntCoker_def : modTwoIntCoker = cokernel mulTwoIntHom := rfl

/-- Multiplication by `2` on $\mathbb{Z}$ is a monomorphism in $\mathbf{Ab}$. -/
scoped instance instMonoMulTwoIntHom : Mono mulTwoIntHom := by
  rw [ModuleCat.mono_iff_injective]; intro a b hab
  have h : (2 : ℤ) • a = (2 : ℤ) • b := hab; simpa [zsmul_eq_mul] using h

/-- Canonical isomorphism $Q = \mathrm{coker}(2 \cdot \mathrm{id}_{\mathbb{Z}}) \cong
\mathbb{Z}/2\mathbb{Z}$ in $\mathbf{Ab}$. -/
noncomputable def modTwoIntCokerIsoZMod : modTwoIntCoker ≅ ModuleCat.of ℤ (ZMod 2) := by
  rw [modTwoIntCoker_def]
  have hrange : LinearMap.range mulTwoIntHom.hom = Ideal.span {(2 : ℤ)} := by
    ext x
    simp only [LinearMap.mem_range, Ideal.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha, mulTwoIntHom_apply, zsmul_eq_mul]; norm_num⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, by rw [ha, mulTwoIntHom_apply, zsmul_eq_mul]; norm_num⟩⟩
  exact ModuleCat.cokernelIsoRangeQuotient mulTwoIntHom ≪≫ LinearEquiv.toModuleIso
    ((Submodule.quotEquivOfEq _ _ hrange).trans
      (Int.quotientSpanNatEquivZMod 2).toAddEquiv.toIntLinearEquiv)

/-- $\mathbb{Z}$ is a projective object of $\mathbf{Ab}$. -/
theorem projective_intMod : Projective intMod := inferInstance

/-- $\mathrm{Ext}^1_{\mathbb{Z}}(\mathbb{Z}, \mathbb{Z}) = 0$ in $\mathbf{Ab}$. -/
theorem isExtOrthogonal_intMod_intMod_one : IsExtOrthogonal.{0} intMod intMod 1 :=
  fun e ↦ Ext.eq_zero_of_projective e

/-- $\mathrm{Ext}^1_{\mathbb{Z}}(\mathbb{Z}, Q) = 0$ in $\mathbf{Ab}$. -/
theorem isExtOrthogonal_intMod_modTwoIntCoker_one : IsExtOrthogonal.{0} intMod modTwoIntCoker 1 :=
  fun e ↦ Ext.eq_zero_of_projective e

/-- Multiplication by `2` on $\mathbb{Z}$ is not a split monomorphism in $\mathbf{Ab}$. -/
theorem not_isSplitMono_mulTwoIntHom : ¬ IsSplitMono mulTwoIntHom := fun _ ↦ by
  have h1 := congrArg (fun f : intMod ⟶ intMod ↦ f.hom (1 : ℤ)) (IsSplitMono.id mulTwoIntHom)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, mulTwoIntHom_apply, map_zsmul] at h1
  change (2 : ℤ) * (retraction mulTwoIntHom).hom (1 : ℤ) = 1 at h1; omega

/-- $\mathrm{Ext}^1_{\mathbb{Z}}(Q, \mathbb{Z}) \neq 0$: `modTwoIntCoker` and `intMod` are not
`Ext¹`-orthogonal. -/
theorem not_isExtOrthogonal_modTwoIntCoker_intMod_one :
    ¬ IsExtOrthogonal.{0} modTwoIntCoker intMod 1 := fun horth ↦
  not_isSplitMono_mulTwoIntHom
    ((cokernelSequence_shortExact mulTwoIntHom).isSplitMono_f_of_isExtOrthogonal_one
      (by simpa [modTwoIntCoker_def] using horth))

/-- `Ext.{0} modTwoIntCoker intMod 1` is nontrivial ($\mathrm{Ext}^1_{\mathbb{Z}}(Q, \mathbb{Z})
\neq 0$). -/
theorem nontrivial_ext_modTwoIntCoker_intMod_one :
    Nontrivial (Ext.{0} modTwoIntCoker intMod 1) := by
  by_contra h; rw [not_nontrivial_iff_subsingleton, ← isExtOrthogonal_iff_subsingleton] at h
  exact not_isExtOrthogonal_modTwoIntCoker_intMod_one h

/-- $Q \not\cong \mathbb{Z}$ in $\mathbf{Ab}$. -/
theorem isEmpty_iso_modTwoIntCoker_intMod : IsEmpty (modTwoIntCoker ≅ intMod) :=
  ⟨fun e ↦ not_isExtOrthogonal_modTwoIntCoker_intMod_one fun x ↦
    ext_eq_zero_of_iso e isExtOrthogonal_intMod_intMod_one x⟩

/-- $Q \notin \mathcal{P}_{\mathrm{proj}}$ in $\mathbf{Ab}$. -/
theorem not_projective_modTwoIntCoker : ¬ Projective modTwoIntCoker :=
  fun hP ↦ not_isExtOrthogonal_modTwoIntCoker_intMod_one fun e ↦
    @Ext.eq_zero_of_projective _ _ _ _ modTwoIntCoker intMod 0 hP e

/-- $\mathbb{Z} \notin \mathcal{I}_{\mathrm{inj}}$ in $\mathbf{Ab}$. -/
theorem not_injective_intMod : ¬ Injective intMod :=
  fun hI ↦ not_isExtOrthogonal_modTwoIntCoker_intMod_one fun e ↦
    @Ext.eq_zero_of_injective _ _ _ _ modTwoIntCoker intMod 0 hI e

/-- $(\mathcal{P}_{\mathrm{proj}}, \mathrm{Ob}(\mathbf{Ab}))$ is a complete Salce cotorsion pair. -/
theorem isCompleteCotorsionPair_isProjective_top_ab :
    IsCompleteCotorsionPair.{0} (isProjective (ModuleCat.{0} ℤ)) ⊤ :=
  isCompleteCotorsionPair_isProjective_top

/-- $(\mathcal{P}_{\mathrm{proj}}, \mathrm{Ob}(\mathbf{Ab}))$ is a hereditary Salce cotorsion pair.
-/
theorem isHereditaryCotorsionPair_isProjective_top_ab :
    IsHereditaryCotorsionPair.{0} (isProjective (ModuleCat.{0} ℤ)) ⊤ :=
  isHereditaryCotorsionPair_isProjective_top

/-- $(\mathrm{Ob}(\mathbf{Ab}), \mathcal{I}_{\mathrm{inj}})$ is a complete Salce cotorsion pair. -/
theorem isCompleteCotorsionPair_top_isInjective_ab :
    IsCompleteCotorsionPair.{0} ⊤ (isInjective (ModuleCat.{0} ℤ)) :=
  isCompleteCotorsionPair_top_isInjective

/-- $(\mathrm{Ob}(\mathbf{Ab}), \mathcal{I}_{\mathrm{inj}})$ is a hereditary Salce cotorsion pair.
-/
theorem isHereditaryCotorsionPair_top_isInjective_ab :
    IsHereditaryCotorsionPair.{0} ⊤ (isInjective (ModuleCat.{0} ℤ)) :=
  isHereditaryCotorsionPair_top_isInjective

/-- $\mathbb{Z}$ admits a special projective precover in $\mathbf{Ab}$. -/
theorem hasSpecialPrecover_isProjective_top_intMod :
    HasSpecialPrecover (isProjective (ModuleCat.{0} ℤ)) ⊤ intMod :=
  isCompleteCotorsionPair_isProjective_top_ab.hasSpecialPrecover intMod

/-- $\mathbb{Z}$ admits a special injective preenvelope in $\mathbf{Ab}$. -/
theorem hasSpecialPreenvelope_top_isInjective_intMod :
    HasSpecialPreenvelope ⊤ (isInjective (ModuleCat.{0} ℤ)) intMod :=
  isCompleteCotorsionPair_top_isInjective_ab.hasSpecialPreenvelope intMod

/-- $\mathbb{Z}$ is not a zero object in $\mathbf{Ab}$. -/
theorem not_isZero_intMod : ¬ IsZero intMod := fun hz ↦
  not_subsingleton ℤ (ModuleCat.isZero_iff_subsingleton.mp hz)

/-- $\mathbb{Z}$ admits no special $(\mathrm{IsZero}, \mathrm{IsZero})$-precover. -/
theorem not_hasSpecialPrecover_isZero_intMod :
    ¬ HasSpecialPrecover (IsZero (C := ModuleCat.{0} ℤ))
      (IsZero (C := ModuleCat.{0} ℤ)) intMod := by
  rintro ⟨p⟩; have := p.shortExact.epi_g; exact not_isZero_intMod (p.prop_A₀.of_epi p.g)

/-- $\mathbb{Z}$ admits no special $(\mathrm{IsZero}, \mathrm{IsZero})$-preenvelope. -/
theorem not_hasSpecialPreenvelope_isZero_intMod :
    ¬ HasSpecialPreenvelope (IsZero (C := ModuleCat.{0} ℤ))
      (IsZero (C := ModuleCat.{0} ℤ)) intMod := by
  rintro ⟨p⟩; have := p.shortExact.mono_f; exact not_isZero_intMod (p.prop_B₀.of_mono p.f)

/-- $(\mathrm{Ob}(\mathbf{Ab}), \mathrm{Ob}(\mathbf{Ab}))$ is not a Salce cotorsion pair. -/
theorem not_isCotorsionPair_top_top_ab :
    ¬ IsCotorsionPair.{0} (⊤ : ObjectProperty (ModuleCat.{0} ℤ)) ⊤ :=
  fun h ↦ not_isExtOrthogonal_modTwoIntCoker_intMod_one
    (fun e ↦ h.ext_one_eq_zero trivial trivial e)

/-- $(\mathrm{Ob}(\mathbf{Ab}), \mathrm{Ob}(\mathbf{Ab}))$ is not a complete Salce cotorsion
pair. -/
theorem not_isCompleteCotorsionPair_top_top_ab :
    ¬ IsCompleteCotorsionPair.{0} (⊤ : ObjectProperty (ModuleCat.{0} ℤ)) ⊤ :=
  fun h ↦ not_isCotorsionPair_top_top_ab h.isCotorsionPair

/-- $(\mathrm{Ob}(\mathbf{Ab}), \mathrm{Ob}(\mathbf{Ab}))$ is not a hereditary Salce cotorsion
pair. -/
theorem not_isHereditaryCotorsionPair_top_top_ab :
    ¬ IsHereditaryCotorsionPair.{0} (⊤ : ObjectProperty (ModuleCat.{0} ℤ)) ⊤ :=
  fun h ↦ not_isCotorsionPair_top_top_ab h.isCotorsionPair

/-- $\mathcal{P}_{\mathrm{proj}}$ is not closed under cokernels of monomorphisms in
$\mathbf{Ab}$: $2 \cdot \mathrm{id}_{\mathbb{Z}} : \mathbb{Z} \to \mathbb{Z}$ is a monomorphism
between projective objects with non-projective cokernel $Q$. -/
theorem not_isClosedUnderCokernelsOfMono_isProjective_ab :
    ¬ (isProjective (ModuleCat.{0} ℤ)).IsClosedUnderCokernelsOfMono := fun _ ↦
  not_projective_modTwoIntCoker
    ((isProjective (ModuleCat.{0} ℤ)).prop_cokernel_of_mono mulTwoIntHom
      projective_intMod projective_intMod)

/-- $\mathcal{I}_{\mathrm{inj}}$ is not closed under kernels of epimorphisms in $\mathbf{Ab}$:
the canonical injective presentation $0 \to \mathbb{Z} \to I \to I / \mathbb{Z} \to 0$ has
epimorphism between injective objects with non-injective kernel $\mathbb{Z}$. -/
theorem not_isClosedUnderKernelsOfEpi_isInjective_ab :
    ¬ (isInjective (ModuleCat.{0} ℤ)).IsClosedUnderKernelsOfEpi := fun _ ↦ by
  set Q := cokernel (Injective.ι intMod)
  set π := cokernel.π (Injective.ι intMod)
  have hQ_baer : Module.Baer ℤ Q := fun I g ↦ by
    rcases IsPrincipalIdealRing.principal I with ⟨m, rfl⟩
    obtain rfl | hm := eq_or_ne m 0
    · refine ⟨0, fun n hn ↦ ?_⟩
      rw [Submodule.span_zero_singleton] at hn
      subst hn; exact (map_zero g).symm
    obtain ⟨e, he⟩ := ((ModuleCat.epi_iff_surjective π).mp inferInstance)
      (g ⟨m, Submodule.subset_span (Set.mem_singleton m)⟩)
    let μ : intMod ⟶ intMod := m • 𝟙 intMod
    have : Mono μ := by
      rw [ModuleCat.mono_iff_injective]; intro a b hab
      have h : m * a = m * b := by simpa [μ, zsmul_eq_mul] using hab
      exact mul_left_cancel₀ hm h
    let φ : intMod ⟶ Injective.under intMod :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ↥(Injective.under intMod) e)
    let q : Q := π.hom ((Injective.factorThru φ μ).hom (1 : ℤ))
    have hmq : LinearMap.toSpanSingleton ℤ ↥Q q m =
        g ⟨m, Submodule.subset_span (Set.mem_singleton m)⟩ := by
      have hfac := congrArg (fun f : intMod ⟶ Injective.under intMod ↦ π.hom (f.hom (1 : ℤ)))
        (Injective.comp_factorThru φ μ)
      have hlhs : π.hom ((μ ≫ Injective.factorThru φ μ).hom (1 : ℤ)) =
          LinearMap.toSpanSingleton ℤ ↥Q q m := by
        rw [LinearMap.toSpanSingleton_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
        change π.hom ((Injective.factorThru φ μ).hom (m • (1 : ℤ))) = _
        rw [LinearMap.map_smul, LinearMap.map_smul]
      have hrhs : π.hom (φ.hom (1 : ℤ)) = π.hom e := by
        change π.hom (LinearMap.toSpanSingleton ℤ ↥(Injective.under intMod) e 1) = π.hom e
        rw [LinearMap.toSpanSingleton_apply_one]
      exact hlhs.symm.trans (hfac.trans (hrhs.trans he))
    refine ⟨LinearMap.toSpanSingleton ℤ ↥Q q, fun n hn ↦ ?_⟩
    rcases Submodule.mem_span_singleton.mp hn with ⟨k, rfl⟩
    rw [LinearMap.map_smul, hmq, ← g.map_smul, SetLike.mk_smul_mk]
  have hQ_inj : Injective Q :=
    Module.injective_object_of_injective_module (inj := hQ_baer.injective)
  exact not_injective_intMod
    ((isInjective (ModuleCat.{0} ℤ)).prop_X₁_of_shortExact_of_isClosedUnderKernelsOfEpi
      (cokernelSequence_shortExact (Injective.ι intMod)) inferInstance hQ_inj)

end AbWitnesses

end Abelian

end CategoryTheory
