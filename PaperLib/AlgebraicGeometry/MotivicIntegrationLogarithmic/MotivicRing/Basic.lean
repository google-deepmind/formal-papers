module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The Grothendieck Ring of Finite-Type Schemes and Motivic Invariants

This module constructs the category of schemes of finite type over an arbitrary base scheme $S$,
the predicate of ring-valued motivic invariants, and the Grothendieck ring $K_0(\mathrm{Var}_S)$
together with its universal property:

- **Finite-type $S$-schemes and motivic invariants**: the category `FiniteTypeOver S` of morphisms
  `X ⟶ S` that are locally of finite type and quasi-compact (`MorphismProperty.Over`), equipped
  with canonical base, empty, and fiber-product objects, together with the predicate
  `IsMotivicInvariant` axiomatizing base normalization, empty-scheme vanishing, $S$-isomorphism
  invariance, closed-open scissor additivity, and fiber-product multiplicativity, plus negative
  witnesses over any nontrivial commutative ring.
- **Grothendieck ring and universal property**: the quotient ring `GrothendieckRing S` of
  `MvPolynomial (FiniteTypeOver S) ℤ` by `grothendieckIdeal S`, the class map `grothendieckClass`,
  and the equivalence `grothendieckRingLiftEquiv` identifying ring homomorphisms
  `GrothendieckRing S →+* R` with $R$-valued motivic invariants.

## Main declarations

- `AlgebraicGeometry.isFiniteTypeMorphism`, `AlgebraicGeometry.FiniteTypeOver`,
  `AlgebraicGeometry.FiniteTypeOver.mk'`,
  `AlgebraicGeometry.FiniteTypeOver.base`, `AlgebraicGeometry.FiniteTypeOver.empty`,
  `AlgebraicGeometry.FiniteTypeOver.pullbackObj`:
  schemes of finite type over `S` and their standard constructors.
- `AlgebraicGeometry.IsMotivicInvariant`, `RingHom.comp_isMotivicInvariant`,
  `AlgebraicGeometry.not_isMotivicInvariant_zero`,
  `AlgebraicGeometry.not_isMotivicInvariant_const_one`,
  `AlgebraicGeometry.exists_not_isMotivicInvariant`: motivic invariants on `FiniteTypeOver S`
  valued in a commutative ring, functoriality along ring homomorphisms, and negative witnesses.
- `AlgebraicGeometry.grothendieckRelSet`, `AlgebraicGeometry.grothendieckIdeal`,
  `AlgebraicGeometry.GrothendieckRing`, `AlgebraicGeometry.grothendieckClass`,
  `AlgebraicGeometry.grothendieckRingLiftEquiv`: the Grothendieck ring $K_0(\mathrm{Var}_S)$ and its
  universal property.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-! ### Finite-Type $S$-Schemes and Motivic Invariants -/

/-- The morphism property of schemes of finite type: locally of finite type and quasi-compact. -/
def isFiniteTypeMorphism : MorphismProperty Scheme.{u} :=
  @LocallyOfFiniteType ⊓ @QuasiCompact

/-- The category of schemes of finite type over a base scheme $S$, modeled as the full subcategory
of `Over S` spanned by morphisms $f : X \longrightarrow S$ satisfying `isFiniteTypeMorphism`. -/
abbrev FiniteTypeOver (S : Scheme.{u}) : Type (u + 1) :=
  isFiniteTypeMorphism.Over ⊤ S

/-- Every object of `FiniteTypeOver S` has structure morphism locally of finite type. -/
instance instLocallyOfFiniteTypeHom (S : Scheme.{u}) (X : FiniteTypeOver S) :
    LocallyOfFiniteType X.hom :=
  X.prop.1

/-- Every object of `FiniteTypeOver S` has quasi-compact structure morphism. -/
instance instQuasiCompactHom (S : Scheme.{u}) (X : FiniteTypeOver S) :
    QuasiCompact X.hom :=
  X.prop.2

namespace FiniteTypeOver

/-- Constructs an object of `FiniteTypeOver S` from a morphism $f : X \longrightarrow S$ equipped
with `LocallyOfFiniteType` and `QuasiCompact` typeclass instances. -/
def mk' {S X : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] :
    FiniteTypeOver S :=
  MorphismProperty.Over.mk ⊤ f ⟨inferInstance, inferInstance⟩

/-- Explicit `MorphismProperty.Over.mk` unfolding of `FiniteTypeOver.mk'`. -/
lemma mk'_def {S X : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] :
    mk' f = MorphismProperty.Over.mk ⊤ f ⟨inferInstance, inferInstance⟩ :=
  rfl

/-- The underlying scheme of `FiniteTypeOver.mk' f` is the domain scheme $X$. -/
@[simp, grind =]
lemma mk'_left {S X : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] :
    (mk' f).left = X :=
  rfl

/-- The structure morphism of `FiniteTypeOver.mk' f` is `f`. -/
@[simp, grind =]
lemma mk'_hom {S X : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] :
    (mk' f).hom = f :=
  rfl

/-- The base scheme $S$ viewed as a finite-type $S$-scheme via the identity morphism
$\mathrm{id}_S : S \longrightarrow S$. -/
noncomputable def base (S : Scheme.{u}) : FiniteTypeOver S :=
  mk' (𝟙 S)

/-- Definitional unfolding of `FiniteTypeOver.base` as `mk' (𝟙 S)`. -/
lemma base_def (S : Scheme.{u}) : base S = mk' (𝟙 S) :=
  rfl

/-- The underlying scheme of `FiniteTypeOver.base S` is the base scheme $S$. -/
@[simp, grind =]
lemma base_left (S : Scheme.{u}) : (base S).left = S :=
  rfl

/-- The structure morphism of `FiniteTypeOver.base S` is the identity $\mathrm{id}_S$. -/
@[simp, grind =]
lemma base_hom (S : Scheme.{u}) : (base S).hom = 𝟙 S :=
  rfl

/-- The initial empty scheme $\varnothing$ viewed as a finite-type $S$-scheme via the unique
morphism $\perp \longrightarrow S$. -/
noncomputable def empty (S : Scheme.{u}) : FiniteTypeOver S :=
  have : QuasiCompact (initial.to S) :=
    ⟨fun U _ _ ↦ by
      rw [Set.eq_empty_of_isEmpty (initial.to S ⁻¹' U)]
      exact isCompact_empty⟩
  mk' (initial.to S)

/-- Definitional unfolding of `FiniteTypeOver.empty` via `initial.to S`. -/
lemma empty_def (S : Scheme.{u}) :
    empty S =
      (have : QuasiCompact (initial.to S) :=
        ⟨fun U _ _ ↦ by
          rw [Set.eq_empty_of_isEmpty (initial.to S ⁻¹' U)]
          exact isCompact_empty⟩
      mk' (initial.to S)) :=
  rfl

/-- The underlying scheme of `FiniteTypeOver.empty S` is the initial scheme $\perp$. -/
@[simp, grind =]
lemma empty_left (S : Scheme.{u}) : (empty S).left = ⊥_ Scheme.{u} :=
  rfl

/-- The structure morphism of `FiniteTypeOver.empty S` is `initial.to S`. -/
@[simp, grind =]
lemma empty_hom (S : Scheme.{u}) : (empty S).hom = initial.to S :=
  rfl

/-- The underlying scheme of `FiniteTypeOver.empty S` is empty. -/
instance instIsEmptyLeftEmpty (S : Scheme.{u}) : IsEmpty (empty S).left :=
  inferInstanceAs (IsEmpty (⊥_ Scheme.{u}))

/-- The fiber product $X \times_S Y$ of two finite-type $S$-schemes, equipped with the composite
structure morphism $\mathrm{pr}_1 \circ f_X : X \times_S Y \longrightarrow S$. -/
noncomputable def pullbackObj {S : Scheme.{u}} (X Y : FiniteTypeOver S) : FiniteTypeOver S :=
  mk' (pullback.fst X.hom Y.hom ≫ X.hom)

/-- Definitional unfolding of `FiniteTypeOver.pullbackObj` via the composite morphism
`pullback.fst X.hom Y.hom ≫ X.hom`. -/
lemma pullbackObj_def {S : Scheme.{u}} (X Y : FiniteTypeOver S) :
    pullbackObj X Y = mk' (pullback.fst X.hom Y.hom ≫ X.hom) :=
  rfl

/-- The underlying scheme of `FiniteTypeOver.pullbackObj X Y` is `pullback X.hom Y.hom`. -/
@[simp, grind =]
lemma pullbackObj_left {S : Scheme.{u}} (X Y : FiniteTypeOver S) :
    (pullbackObj X Y).left = pullback X.hom Y.hom :=
  rfl

/-- The structure morphism of `FiniteTypeOver.pullbackObj X Y` is
`pullback.fst X.hom Y.hom ≫ X.hom`. -/
@[simp, grind =]
lemma pullbackObj_hom {S : Scheme.{u}} (X Y : FiniteTypeOver S) :
    (pullbackObj X Y).hom = pullback.fst X.hom Y.hom ≫ X.hom :=
  rfl

/-- First projection $X \times_S Y \longrightarrow X$ in `FiniteTypeOver S`. -/
noncomputable def pullbackFst {S : Scheme.{u}} (X Y : FiniteTypeOver S) :
    pullbackObj X Y ⟶ X :=
  MorphismProperty.Over.homMk (pullback.fst X.hom Y.hom) rfl

/-- Definitional unfolding of `FiniteTypeOver.pullbackFst` via `MorphismProperty.Over.homMk`. -/
lemma pullbackFst_def {S : Scheme.{u}} (X Y : FiniteTypeOver S) :
    pullbackFst X Y = MorphismProperty.Over.homMk (pullback.fst X.hom Y.hom) rfl :=
  rfl

/-- The underlying scheme morphism of `FiniteTypeOver.pullbackFst X Y` is
`pullback.fst X.hom Y.hom`. -/
@[simp, grind =]
lemma pullbackFst_left {S : Scheme.{u}} (X Y : FiniteTypeOver S) :
    (pullbackFst X Y).left = pullback.fst X.hom Y.hom :=
  rfl

/-- Second projection $X \times_S Y \longrightarrow Y$ in `FiniteTypeOver S`. -/
noncomputable def pullbackSnd {S : Scheme.{u}} (X Y : FiniteTypeOver S) :
    pullbackObj X Y ⟶ Y :=
  MorphismProperty.Over.homMk (pullback.snd X.hom Y.hom) pullback.condition.symm

/-- Definitional unfolding of `FiniteTypeOver.pullbackSnd` via `MorphismProperty.Over.homMk`. -/
lemma pullbackSnd_def {S : Scheme.{u}} (X Y : FiniteTypeOver S) :
    pullbackSnd X Y =
      MorphismProperty.Over.homMk (pullback.snd X.hom Y.hom) pullback.condition.symm :=
  rfl

/-- The underlying scheme morphism of `FiniteTypeOver.pullbackSnd X Y` is
`pullback.snd X.hom Y.hom`. -/
@[simp, grind =]
lemma pullbackSnd_left {S : Scheme.{u}} (X Y : FiniteTypeOver S) :
    (pullbackSnd X Y).left = pullback.snd X.hom Y.hom :=
  rfl

/-- The projections `pullbackFst X Y` and `pullbackSnd X Y` exhibit `pullbackObj X Y` as a pullback
of `X.hom` and `Y.hom` in `Scheme`. -/
theorem isPullback_pullbackObj {S : Scheme.{u}} (X Y : FiniteTypeOver S) :
    IsPullback (pullbackFst X Y).left (pullbackSnd X Y).left X.hom Y.hom :=
  IsPullback.of_hasPullback X.hom Y.hom

end FiniteTypeOver

section MotivicInvariant

variable {S : Scheme.{u}} {R : Type*} [CommRing R]

/-- A function $\mu : \mathrm{FiniteTypeOver}\,S \to R$ into a commutative ring $R$ is a motivic
invariant if it normalizes the base $[S] \mapsto 1$, vanishes on empty schemes, depends only on the
$S$-isomorphism class, is additive across complementary closed-open immersions over $S$, and is
multiplicative on fiber products over $S$. -/
def IsMotivicInvariant (μ : FiniteTypeOver S → R) : Prop :=
  μ (FiniteTypeOver.base S) = 1 ∧
    (∀ E : FiniteTypeOver S, IsEmpty E.left → μ E = 0) ∧
    (∀ {X Y : FiniteTypeOver S}, Nonempty (X ≅ Y) → μ X = μ Y) ∧
    (∀ {X Z U : FiniteTypeOver S} (i : Z ⟶ X) (j : U ⟶ X),
      IsClosedImmersion i.left → IsOpenImmersion j.left →
      Disjoint (Set.range i.left) (Set.range j.left) →
      Set.range i.left ∪ Set.range j.left = Set.univ →
      μ X = μ Z + μ U) ∧
    (∀ {P X Y : FiniteTypeOver S} (p₁ : P ⟶ X) (p₂ : P ⟶ Y),
      IsPullback p₁.left p₂.left X.hom Y.hom → μ P = μ X * μ Y)

/-- Explicit propositional unfolding of `IsMotivicInvariant`. -/
lemma isMotivicInvariant_def (μ : FiniteTypeOver S → R) :
    IsMotivicInvariant μ =
      (μ (FiniteTypeOver.base S) = 1 ∧
        (∀ E : FiniteTypeOver S, IsEmpty E.left → μ E = 0) ∧
        (∀ {X Y : FiniteTypeOver S}, Nonempty (X ≅ Y) → μ X = μ Y) ∧
        (∀ {X Z U : FiniteTypeOver S} (i : Z ⟶ X) (j : U ⟶ X),
          IsClosedImmersion i.left → IsOpenImmersion j.left →
          Disjoint (Set.range i.left) (Set.range j.left) →
          Set.range i.left ∪ Set.range j.left = Set.univ →
          μ X = μ Z + μ U) ∧
        (∀ {P X Y : FiniteTypeOver S} (p₁ : P ⟶ X) (p₂ : P ⟶ Y),
          IsPullback p₁.left p₂.left X.hom Y.hom → μ P = μ X * μ Y)) :=
  rfl

/-- Equivalence characterization of `IsMotivicInvariant` in terms of its five axioms. -/
@[grind =]
lemma isMotivicInvariant_iff {μ : FiniteTypeOver S → R} :
    IsMotivicInvariant μ ↔
      μ (FiniteTypeOver.base S) = 1 ∧
        (∀ E : FiniteTypeOver S, IsEmpty E.left → μ E = 0) ∧
        (∀ {X Y : FiniteTypeOver S}, Nonempty (X ≅ Y) → μ X = μ Y) ∧
        (∀ {X Z U : FiniteTypeOver S} (i : Z ⟶ X) (j : U ⟶ X),
          IsClosedImmersion i.left → IsOpenImmersion j.left →
          Disjoint (Set.range i.left) (Set.range j.left) →
          Set.range i.left ∪ Set.range j.left = Set.univ →
          μ X = μ Z + μ U) ∧
        (∀ {P X Y : FiniteTypeOver S} (p₁ : P ⟶ X) (p₂ : P ⟶ Y),
          IsPullback p₁.left p₂.left X.hom Y.hom → μ P = μ X * μ Y) :=
  Iff.rfl

/-- A motivic invariant sends `FiniteTypeOver.base S` to $1$. -/
theorem IsMotivicInvariant.map_base {μ : FiniteTypeOver S → R} (hμ : IsMotivicInvariant μ) :
    μ (FiniteTypeOver.base S) = 1 :=
  hμ.1

/-- A motivic invariant vanishes on any finite-type $S$-scheme whose underlying scheme is empty. -/
theorem IsMotivicInvariant.map_of_isEmpty {μ : FiniteTypeOver S → R} (hμ : IsMotivicInvariant μ)
    (E : FiniteTypeOver S) (hE : IsEmpty E.left) : μ E = 0 :=
  hμ.2.1 E hE

/-- A motivic invariant vanishes on `FiniteTypeOver.empty S`. -/
theorem IsMotivicInvariant.map_empty {μ : FiniteTypeOver S → R} (hμ : IsMotivicInvariant μ) :
    μ (FiniteTypeOver.empty S) = 0 :=
  hμ.map_of_isEmpty (FiniteTypeOver.empty S) inferInstance

/-- A motivic invariant assigns equal values to $S$-isomorphic finite-type $S$-schemes. -/
theorem IsMotivicInvariant.map_of_iso {μ : FiniteTypeOver S → R} (hμ : IsMotivicInvariant μ)
    {X Y : FiniteTypeOver S} (e : X ≅ Y) : μ X = μ Y :=
  hμ.2.2.1 ⟨e⟩

/-- Scissor additivity of a motivic invariant across complementary closed and open immersions over
$S$. -/
theorem IsMotivicInvariant.map_eq_add_of_scissor {μ : FiniteTypeOver S → R}
    (hμ : IsMotivicInvariant μ) {X Z U : FiniteTypeOver S} (i : Z ⟶ X) (j : U ⟶ X)
    (hi : IsClosedImmersion i.left) (hj : IsOpenImmersion j.left)
    (hdisj : Disjoint (Set.range i.left) (Set.range j.left))
    (hcov : Set.range i.left ∪ Set.range j.left = Set.univ) :
    μ X = μ Z + μ U :=
  hμ.2.2.2.1 i j hi hj hdisj hcov

/-- Multiplicativity of a motivic invariant on pullback squares over $S$. -/
theorem IsMotivicInvariant.map_eq_mul_of_isPullback {μ : FiniteTypeOver S → R}
    (hμ : IsMotivicInvariant μ) {P X Y : FiniteTypeOver S} (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
    (hp : IsPullback p₁.left p₂.left X.hom Y.hom) :
    μ P = μ X * μ Y :=
  hμ.2.2.2.2 p₁ p₂ hp

/-- Multiplicativity of a motivic invariant on `FiniteTypeOver.pullbackObj`. -/
theorem IsMotivicInvariant.map_pullbackObj {μ : FiniteTypeOver S → R} (hμ : IsMotivicInvariant μ)
    (X Y : FiniteTypeOver S) :
    μ (FiniteTypeOver.pullbackObj X Y) = μ X * μ Y :=
  hμ.map_eq_mul_of_isPullback (FiniteTypeOver.pullbackFst X Y) (FiniteTypeOver.pullbackSnd X Y)
    (FiniteTypeOver.isPullback_pullbackObj X Y)

/-- Post-composing a motivic invariant with a ring homomorphism yields a motivic invariant. -/
theorem _root_.RingHom.comp_isMotivicInvariant {R' : Type*} [CommRing R'] (φ : R →+* R')
    {μ : FiniteTypeOver S → R} (hμ : IsMotivicInvariant μ) :
    IsMotivicInvariant (φ ∘ μ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hμ.map_base]
  · intro E hE
    simp [hμ.map_of_isEmpty E hE]
  · intro X Y ⟨e⟩
    simp [hμ.map_of_iso e]
  · intro X Z U i j hi hj hdisj hcov
    simp [hμ.map_eq_add_of_scissor i j hi hj hdisj hcov]
  · intro P X Y p₁ p₂ hp
    simp [hμ.map_eq_mul_of_isPullback p₁ p₂ hp]

/-- Over a nontrivial commutative ring $R$, the identically zero function on `FiniteTypeOver S` is
not a motivic invariant because it violates base normalization $\mu(S) = 1$. -/
theorem not_isMotivicInvariant_zero [Nontrivial R] :
    ¬ IsMotivicInvariant (fun _ : FiniteTypeOver S ↦ (0 : R)) := by
  intro hμ
  exact zero_ne_one hμ.map_base

/-- Over a nontrivial commutative ring $R$, the constant $1$ function on `FiniteTypeOver S` is not
a motivic invariant because it violates empty-scheme vanishing $\mu(\varnothing) = 0$. -/
theorem not_isMotivicInvariant_const_one [Nontrivial R] :
    ¬ IsMotivicInvariant (fun _ : FiniteTypeOver S ↦ (1 : R)) := by
  intro hμ
  exact one_ne_zero hμ.map_empty

variable (S R) in
/-- Over any nontrivial commutative ring $R$, there exist functions `FiniteTypeOver S → R` that are
not motivic invariants. -/
theorem exists_not_isMotivicInvariant [Nontrivial R] :
    ∃ μ : FiniteTypeOver S → R, ¬ IsMotivicInvariant μ :=
  ⟨fun _ ↦ 1, not_isMotivicInvariant_const_one⟩

end MotivicInvariant

/-! ### Grothendieck Ring $K_0(\mathrm{Var}_S)$ and Universal Property -/

/-- The generating set of polynomial relations in $\mathbb{Z}[\mathrm{FiniteTypeOver}\,S]$ cutting
out the Grothendieck ring $K_0(\mathrm{Var}_S)$: base normalization, empty-scheme vanishing,
$S$-isomorphism invariance, closed-open scissor additivity, and fiber-product multiplicativity. -/
def grothendieckRelSet (S : Scheme.{u}) : Set (MvPolynomial (FiniteTypeOver S) ℤ) :=
  {p | p = MvPolynomial.X (FiniteTypeOver.base S) - 1 ∨
    (∃ E : FiniteTypeOver S, IsEmpty E.left ∧ p = MvPolynomial.X E) ∨
    (∃ X Y : FiniteTypeOver S, Nonempty (X ≅ Y) ∧
      p = MvPolynomial.X X - MvPolynomial.X Y) ∨
    (∃ (X Z U : FiniteTypeOver S) (i : Z ⟶ X) (j : U ⟶ X),
      IsClosedImmersion i.left ∧ IsOpenImmersion j.left ∧
      Disjoint (Set.range i.left) (Set.range j.left) ∧
      Set.range i.left ∪ Set.range j.left = Set.univ ∧
      p = MvPolynomial.X X - MvPolynomial.X Z - MvPolynomial.X U) ∨
    (∃ (P X Y : FiniteTypeOver S) (p₁ : P ⟶ X) (p₂ : P ⟶ Y),
      IsPullback p₁.left p₂.left X.hom Y.hom ∧
      p = MvPolynomial.X P - MvPolynomial.X X * MvPolynomial.X Y)}

/-- Explicit set-builder unfolding of `grothendieckRelSet`. -/
lemma grothendieckRelSet_def (S : Scheme.{u}) :
    grothendieckRelSet S =
      {p | p = MvPolynomial.X (FiniteTypeOver.base S) - 1 ∨
        (∃ E : FiniteTypeOver S, IsEmpty E.left ∧ p = MvPolynomial.X E) ∨
        (∃ X Y : FiniteTypeOver S, Nonempty (X ≅ Y) ∧
          p = MvPolynomial.X X - MvPolynomial.X Y) ∨
        (∃ (X Z U : FiniteTypeOver S) (i : Z ⟶ X) (j : U ⟶ X),
          IsClosedImmersion i.left ∧ IsOpenImmersion j.left ∧
          Disjoint (Set.range i.left) (Set.range j.left) ∧
          Set.range i.left ∪ Set.range j.left = Set.univ ∧
          p = MvPolynomial.X X - MvPolynomial.X Z - MvPolynomial.X U) ∨
        (∃ (P X Y : FiniteTypeOver S) (p₁ : P ⟶ X) (p₂ : P ⟶ Y),
          IsPullback p₁.left p₂.left X.hom Y.hom ∧
          p = MvPolynomial.X P - MvPolynomial.X X * MvPolynomial.X Y)} :=
  rfl

/-- Membership characterization of `grothendieckRelSet S` in terms of the five defining
Grothendieck-ring relation families. -/
@[grind =]
lemma mem_grothendieckRelSet_iff {S : Scheme.{u}} {p : MvPolynomial (FiniteTypeOver S) ℤ} :
    p ∈ grothendieckRelSet S ↔
      p = MvPolynomial.X (FiniteTypeOver.base S) - 1 ∨
        (∃ E : FiniteTypeOver S, IsEmpty E.left ∧ p = MvPolynomial.X E) ∨
        (∃ X Y : FiniteTypeOver S, Nonempty (X ≅ Y) ∧
          p = MvPolynomial.X X - MvPolynomial.X Y) ∨
        (∃ (X Z U : FiniteTypeOver S) (i : Z ⟶ X) (j : U ⟶ X),
          IsClosedImmersion i.left ∧ IsOpenImmersion j.left ∧
          Disjoint (Set.range i.left) (Set.range j.left) ∧
          Set.range i.left ∪ Set.range j.left = Set.univ ∧
          p = MvPolynomial.X X - MvPolynomial.X Z - MvPolynomial.X U) ∨
        (∃ (P X Y : FiniteTypeOver S) (p₁ : P ⟶ X) (p₂ : P ⟶ Y),
          IsPullback p₁.left p₂.left X.hom Y.hom ∧
          p = MvPolynomial.X P - MvPolynomial.X X * MvPolynomial.X Y) :=
  Iff.rfl

/-- The ideal of $\mathbb{Z}[\mathrm{FiniteTypeOver}\,S]$ generated by `grothendieckRelSet S`. -/
noncomputable def grothendieckIdeal (S : Scheme.{u}) : Ideal (MvPolynomial (FiniteTypeOver S) ℤ) :=
  Ideal.span (grothendieckRelSet S)

/-- Definitional unfolding of `grothendieckIdeal` as `Ideal.span (grothendieckRelSet S)`. -/
lemma grothendieckIdeal_def (S : Scheme.{u}) :
    grothendieckIdeal S = Ideal.span (grothendieckRelSet S) :=
  rfl

/-- The Grothendieck ring $K_0(\mathrm{Var}_S)$ of schemes of finite type over $S$, defined as the
quotient of $\mathbb{Z}[\mathrm{FiniteTypeOver}\,S]$ by `grothendieckIdeal S`. -/
def GrothendieckRing (S : Scheme.{u}) : Type (u + 1) :=
  MvPolynomial (FiniteTypeOver S) ℤ ⧸ grothendieckIdeal S

/-- Commutative ring structure on `GrothendieckRing S`. -/
noncomputable instance instCommRingGrothendieckRing (S : Scheme.{u}) :
    CommRing (GrothendieckRing S) :=
  Ideal.Quotient.commRing (grothendieckIdeal S)

/-- The Grothendieck class $[X] \in K_0(\mathrm{Var}_S)$ of a finite-type $S$-scheme $X$. -/
noncomputable def grothendieckClass {S : Scheme.{u}} (X : FiniteTypeOver S) :
    GrothendieckRing S :=
  Ideal.Quotient.mk (grothendieckIdeal S) (MvPolynomial.X X)

/-- Definitional unfolding of `grothendieckClass` as the quotient class of `MvPolynomial.X X`. -/
lemma grothendieckClass_def {S : Scheme.{u}} (X : FiniteTypeOver S) :
    grothendieckClass X = Ideal.Quotient.mk (grothendieckIdeal S) (MvPolynomial.X X) :=
  rfl

private lemma mk_eq_zero_of_mem_grothendieckRelSet {S : Scheme.{u}}
    {p : MvPolynomial (FiniteTypeOver S) ℤ} (hp : p ∈ grothendieckRelSet S) :
    (Ideal.Quotient.mk (grothendieckIdeal S) p : GrothendieckRing S) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)

/-- The class of the base scheme $S$ in $K_0(\mathrm{Var}_S)$ is $1$. -/
@[simp, grind =]
theorem grothendieckClass_base (S : Scheme.{u}) :
    grothendieckClass (FiniteTypeOver.base S) = 1 := by
  have h0 :
      (Ideal.Quotient.mk (grothendieckIdeal S)
        (MvPolynomial.X (FiniteTypeOver.base S) - 1) : GrothendieckRing S) = 0 :=
    mk_eq_zero_of_mem_grothendieckRelSet ((mem_grothendieckRelSet_iff).mpr (Or.inl rfl))
  rw [map_sub, map_one] at h0
  exact sub_eq_zero.mp h0

/-- The class in $K_0(\mathrm{Var}_S)$ of any finite-type $S$-scheme whose underlying scheme is
empty vanishes. -/
theorem grothendieckClass_of_isEmpty {S : Scheme.{u}} (E : FiniteTypeOver S)
    (hE : IsEmpty E.left) : grothendieckClass E = 0 :=
  mk_eq_zero_of_mem_grothendieckRelSet
    ((mem_grothendieckRelSet_iff).mpr (Or.inr (Or.inl ⟨E, hE, rfl⟩)))

/-- The class of `FiniteTypeOver.empty S` in $K_0(\mathrm{Var}_S)$ is $0$. -/
@[simp, grind =]
theorem grothendieckClass_empty (S : Scheme.{u}) :
    grothendieckClass (FiniteTypeOver.empty S) = 0 :=
  grothendieckClass_of_isEmpty (FiniteTypeOver.empty S) inferInstance

/-- Isomorphic finite-type $S$-schemes have equal classes in $K_0(\mathrm{Var}_S)$. -/
theorem grothendieckClass_of_iso {S : Scheme.{u}} {X Y : FiniteTypeOver S} (e : X ≅ Y) :
    grothendieckClass X = grothendieckClass Y := by
  have h0 :
      (Ideal.Quotient.mk (grothendieckIdeal S)
        (MvPolynomial.X X - MvPolynomial.X Y) : GrothendieckRing S) = 0 :=
    mk_eq_zero_of_mem_grothendieckRelSet
      ((mem_grothendieckRelSet_iff).mpr (Or.inr (Or.inr (Or.inl ⟨X, Y, ⟨e⟩, rfl⟩))))
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

/-- Scissor relation in $K_0(\mathrm{Var}_S)$: if $i : Z \hookrightarrow X$ is a closed immersion
and $j : U \hookrightarrow X$ is a complementary open immersion over $S$, then
$[X] = [Z] + [U]$. -/
theorem grothendieckClass_eq_add_of_scissor {S : Scheme.{u}} {X Z U : FiniteTypeOver S}
    (i : Z ⟶ X) (j : U ⟶ X) (hi : IsClosedImmersion i.left) (hj : IsOpenImmersion j.left)
    (hdisj : Disjoint (Set.range i.left) (Set.range j.left))
    (hcov : Set.range i.left ∪ Set.range j.left = Set.univ) :
    grothendieckClass X = grothendieckClass Z + grothendieckClass U := by
  have h0 :
      (Ideal.Quotient.mk (grothendieckIdeal S)
        (MvPolynomial.X X - MvPolynomial.X Z - MvPolynomial.X U) : GrothendieckRing S) = 0 :=
    mk_eq_zero_of_mem_grothendieckRelSet ((mem_grothendieckRelSet_iff).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨X, Z, U, i, j, hi, hj, hdisj, hcov, rfl⟩)))))
  rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add, add_comm] at h0
  exact h0

/-- Fiber-product multiplicativity in $K_0(\mathrm{Var}_S)$: any pullback square over $S$ satisfies
$[P] = [X] \cdot [Y]$. -/
theorem grothendieckClass_eq_mul_of_isPullback {S : Scheme.{u}} {P X Y : FiniteTypeOver S}
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hp : IsPullback p₁.left p₂.left X.hom Y.hom) :
    grothendieckClass P = grothendieckClass X * grothendieckClass Y := by
  have h0 :
      (Ideal.Quotient.mk (grothendieckIdeal S)
        (MvPolynomial.X P - MvPolynomial.X X * MvPolynomial.X Y) : GrothendieckRing S) = 0 :=
    mk_eq_zero_of_mem_grothendieckRelSet ((mem_grothendieckRelSet_iff).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨P, X, Y, p₁, p₂, hp, rfl⟩)))))
  rw [map_sub, map_mul] at h0
  exact sub_eq_zero.mp h0

/-- The class of the canonical fiber product `FiniteTypeOver.pullbackObj X Y` in
$K_0(\mathrm{Var}_S)$ is the product $[X] \cdot [Y]$. -/
@[simp, grind =]
theorem grothendieckClass_pullbackObj {S : Scheme.{u}} (X Y : FiniteTypeOver S) :
    grothendieckClass (FiniteTypeOver.pullbackObj X Y) =
      grothendieckClass X * grothendieckClass Y :=
  grothendieckClass_eq_mul_of_isPullback
    (FiniteTypeOver.pullbackFst X Y) (FiniteTypeOver.pullbackSnd X Y)
    (FiniteTypeOver.isPullback_pullbackObj X Y)

/-- The universal Grothendieck class map `grothendieckClass : FiniteTypeOver S → GrothendieckRing S`
is a motivic invariant. -/
theorem isMotivicInvariant_grothendieckClass (S : Scheme.{u}) :
    IsMotivicInvariant (grothendieckClass (S := S)) :=
  ⟨grothendieckClass_base S,
    fun E hE ↦ grothendieckClass_of_isEmpty E hE,
    fun ⟨e⟩ ↦ grothendieckClass_of_iso e,
    fun i j hi hj hdisj hcov ↦ grothendieckClass_eq_add_of_scissor i j hi hj hdisj hcov,
    fun p₁ p₂ hp ↦ grothendieckClass_eq_mul_of_isPullback p₁ p₂ hp⟩

/-- Ring homomorphisms out of `GrothendieckRing S` are uniquely determined by their values on
`grothendieckClass X` for $X : \mathrm{FiniteTypeOver}\,S$. -/
@[ext]
theorem grothendieckRing_hom_ext {S : Scheme.{u}} {R : Type*} [CommRing R]
    {f g : GrothendieckRing S →+* R}
    (h : ∀ X : FiniteTypeOver S, f (grothendieckClass X) = g (grothendieckClass X)) :
    f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext'
  · exact RingHom.ext_int _ _
  · intro X
    exact h X

/-- Universal property of the Grothendieck ring $K_0(\mathrm{Var}_S)$: ring homomorphisms
$K_0(\mathrm{Var}_S) \longrightarrow R$ correspond bijectively to $R$-valued motivic invariants on
`FiniteTypeOver S`. -/
noncomputable def grothendieckRingLiftEquiv (S : Scheme.{u}) (R : Type*) [CommRing R] :
    (GrothendieckRing S →+* R) ≃ {μ : FiniteTypeOver S → R // IsMotivicInvariant μ} where
  toFun φ := ⟨fun X ↦ φ (grothendieckClass X),
    φ.comp_isMotivicInvariant (isMotivicInvariant_grothendieckClass S)⟩
  invFun μ := Ideal.Quotient.lift (grothendieckIdeal S)
    (MvPolynomial.eval₂Hom (Int.castRingHom R) μ.val) <| by
      intro p hp
      refine Submodule.span_induction ?_ ?_ (fun _ _ _ _ hx hy ↦ ?_) (fun a _ _ hx ↦ ?_) hp
      · intro q hq
        rw [mem_grothendieckRelSet_iff] at hq
        rcases hq with rfl | ⟨E, hE, rfl⟩ | ⟨X, Y, ⟨e⟩, rfl⟩ |
            ⟨X, Z, U, i, j, hi, hj, hdisj, hcov, rfl⟩ | ⟨P, X, Y, p₁, p₂, hp, rfl⟩
        · simp [μ.property.map_base]
        · simp [μ.property.map_of_isEmpty E hE]
        · simp [μ.property.map_of_iso e]
        · simp [μ.property.map_eq_add_of_scissor i j hi hj hdisj hcov, sub_sub]
        · simp [μ.property.map_eq_mul_of_isPullback p₁ p₂ hp]
      · exact map_zero _
      · rw [map_add, hx, hy, add_zero]
      · rw [smul_eq_mul, map_mul, hx, mul_zero]
  left_inv φ :=
    grothendieckRing_hom_ext fun X ↦ by
      change Ideal.Quotient.lift (grothendieckIdeal S)
        (MvPolynomial.eval₂Hom (Int.castRingHom R) (fun Y ↦ φ (grothendieckClass Y))) _
        (grothendieckClass X) = φ (grothendieckClass X)
      rw [grothendieckClass_def, Ideal.Quotient.lift_mk, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, ← grothendieckClass_def]
  right_inv μ :=
    Subtype.ext <| funext fun X ↦ by
      change Ideal.Quotient.lift (grothendieckIdeal S)
        (MvPolynomial.eval₂Hom (Int.castRingHom R) μ.val) _ (grothendieckClass X) = μ.val X
      rw [grothendieckClass_def, Ideal.Quotient.lift_mk, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X]

/-- Underlying motivic invariant of `grothendieckRingLiftEquiv S R φ` as precomposition with
`grothendieckClass`. -/
lemma grothendieckRingLiftEquiv_def (S : Scheme.{u}) (R : Type*) [CommRing R]
    (φ : GrothendieckRing S →+* R) :
    (grothendieckRingLiftEquiv S R φ).val = fun X ↦ φ (grothendieckClass X) :=
  rfl

/-- Applying the motivic invariant associated to $\varphi : K_0(\mathrm{Var}_S) \longrightarrow R$
at $X$ evaluates $\varphi([X])$. -/
@[simp, grind =]
theorem grothendieckRingLiftEquiv_apply {S : Scheme.{u}} {R : Type*} [CommRing R]
    (φ : GrothendieckRing S →+* R) (X : FiniteTypeOver S) :
    (grothendieckRingLiftEquiv S R φ).val X = φ (grothendieckClass X) :=
  rfl

/-- Evaluating the induced ring homomorphism `(grothendieckRingLiftEquiv S R).symm μ` on $[X]$
recovers $\mu(X)$. -/
@[simp, grind =]
theorem grothendieckRingLiftEquiv_symm_apply_grothendieckClass {S : Scheme.{u}} {R : Type*}
    [CommRing R] (μ : {μ : FiniteTypeOver S → R // IsMotivicInvariant μ})
    (X : FiniteTypeOver S) :
    (grothendieckRingLiftEquiv S R).symm μ (grothendieckClass X) = μ.val X := by
  change Ideal.Quotient.lift (grothendieckIdeal S)
    (MvPolynomial.eval₂Hom (Int.castRingHom R) μ.val) _ (grothendieckClass X) = μ.val X
  rw [grothendieckClass_def, Ideal.Quotient.lift_mk, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_X]

/-- `grothendieckRingLiftEquiv` maps the identity ring homomorphism on `GrothendieckRing S` to
`grothendieckClass`. -/
@[simp, grind =]
theorem grothendieckRingLiftEquiv_id (S : Scheme.{u}) :
    grothendieckRingLiftEquiv S (GrothendieckRing S) (RingHom.id (GrothendieckRing S)) =
      ⟨grothendieckClass, isMotivicInvariant_grothendieckClass S⟩ :=
  rfl

/-- Lifting the universal motivic invariant `grothendieckClass` yields the identity ring
homomorphism on `GrothendieckRing S`. -/
@[simp, grind =]
theorem grothendieckRingLiftEquiv_symm_grothendieckClass (S : Scheme.{u}) :
    (grothendieckRingLiftEquiv S (GrothendieckRing S)).symm
        ⟨grothendieckClass, isMotivicInvariant_grothendieckClass S⟩ =
      RingHom.id (GrothendieckRing S) := by
  ext X
  simp

/-- Naturality of `(grothendieckRingLiftEquiv S _).symm` under post-composition with a ring
homomorphism $\psi : R \longrightarrow R'$. -/
theorem grothendieckRingLiftEquiv_symm_comp {S : Scheme.{u}} {R R' : Type*} [CommRing R]
    [CommRing R'] (ψ : R →+* R') (μ : {μ : FiniteTypeOver S → R // IsMotivicInvariant μ}) :
    (grothendieckRingLiftEquiv S R').symm ⟨ψ ∘ μ.val, ψ.comp_isMotivicInvariant μ.property⟩ =
      ψ.comp ((grothendieckRingLiftEquiv S R).symm μ) := by
  ext X
  simp

end AlgebraicGeometry
