module

public import Mathlib.Algebra.RingQuot
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Star.StarPolynomial

/-!
# Star-Relation Quotients and Universal Quotient $*$-Algebras

This module develops star-relation closures, quotient $*$-algebras, universal quotient
$*$-algebras presented by generators and relations over `TauCeti.StarPolynomial R ι`, the
universal representation property for conjugate-linear unital $R$-linear $*$-algebras, and
generator-range surjectivity:

1. **Star-relation closure (`StarRelClosure`)**: the smallest binary relation on a type equipped
   with `Star` containing `r` and closed under simultaneous application of `star`, together with
   monotonicity, involution invariance (`StarRelClosure.star_iff`), idempotence, and preservation
   under `StarHomClass` morphisms.
2. **General quotient $*$-algebras (`StarQuot`)**: for a unital $R$-algebra $A$ equipped with
   `Star`, `StarQuot R A r := RingQuot (StarRelClosure r)` inherits canonical `Semiring`, `Ring`,
   `Algebra R`, `StarRing` (when `[StarRing A]`), and `StarModule R` (when
   `[StarRing R] [StarRing A] [StarModule R A]`) instances, the surjective quotient $*$-algebra
   homomorphism `StarQuot.mk`, and the universal factorization equivalence `StarQuot.liftEquiv`.
3. **Universal quotient $*$-algebras (`UniversalStarQuot`)**: specializing `StarQuot` to
   `TauCeti.StarPolynomial R ι` yields `UniversalStarQuot R ι r` with canonical quotient map
   `UniversalStarQuot.mk`, generator family `UniversalStarQuot.gen`, and generator-lifting
   equivalence `UniversalStarQuot.liftEquiv`.
4. **Universal representation property & generator-range surjectivity
   (`StarAlgebra.IsUniversalStarAlgebra`)**: characterizes pairs `(U, g)` universal for a
   representation predicate `P` on conjugate-linear unital $R$-linear $*$-algebras, proves that
   `(UniversalStarQuot R ι r, UniversalStarQuot.gen r)` is universal for any predicate equivalent
   to annihilating `r`, establishes `StarAlgebra.IsUniversalStarAlgebra.surjective_of_range_mem`
   for predicates reflected along injective unital $R$-linear $*$-algebra homomorphisms, and
   exhibits nontrivial positive and negative witnesses over `ℂ`.

## Main declarations

* `StarRelClosure`, `StarRelClosure.star_iff`, `StarRelClosure.mono`, `StarRelClosure.idempotent`,
  `StarRelClosure.map_eq`, `StarRelClosure.map_rel`: star-closure of binary relations.
* `StarQuot`, `StarQuot.mk`, `StarQuot.mk_surjective`, `StarQuot.mk_rel`, `StarQuot.star_mk`,
  `StarQuot.hom_ext`, `StarQuot.liftEquiv`, `StarQuot.liftEquiv_mk`,
  `StarQuot.liftEquiv_symm_apply`, `StarQuot.lift_unique`: quotient $*$-algebras and their
  universal factorization equivalence.
* `UniversalStarQuot`, `UniversalStarQuot.mk`, `UniversalStarQuot.mk_surjective`,
  `UniversalStarQuot.mk_rel`, `UniversalStarQuot.gen`, `UniversalStarQuot.mk_X`,
  `UniversalStarQuot.hom_ext`, `UniversalStarQuot.liftEquiv`, `UniversalStarQuot.liftEquiv_gen`,
  `UniversalStarQuot.liftEquiv_symm_apply`, `UniversalStarQuot.lift_unique`: universal quotient
  $*$-algebras over `TauCeti.StarPolynomial R ι`.
* `StarAlgebra.IsUniversalStarAlgebra`, `StarAlgebra.isUniversalStarAlgebra_iff`,
  `StarAlgebra.IsUniversalStarAlgebra.lift`,
  `StarAlgebra.IsUniversalStarAlgebra.surjective_of_range_mem`,
  `UniversalStarQuot.isUniversalStarAlgebra_mk`, `UniversalStarQuot.isUniversalStarAlgebra`,
  `StarAlgebra.exists_isUniversalStarAlgebra`, `StarAlgebra.exists_not_isUniversalStarAlgebra`:
  universal $*$-algebra representations, generator-range surjectivity, and nontrivial witnesses
  over `ℂ`.

## References

* Biswarup Das, Uwe Franz, Anna Kula, Adam Skalski, *Second cohomology groups of the
  Hopf$^*$-algebras associated to universal unitary quantum groups*, arXiv:2104.07933 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Star-Relation Closure -/

/-- The smallest binary relation on a type `A` equipped with `Star` containing `r` and closed under
simultaneous application of `star`. -/
inductive StarRelClosure {A : Type*} [Star A] (r : A → A → Prop) : A → A → Prop
  | /-- Every pair related by `r` is related by `StarRelClosure r`. -/
    of {a b : A} : r a b → StarRelClosure r a b
  | /-- Simultaneous application of `star` preserves `StarRelClosure r`. -/
    star {a b : A} : StarRelClosure r a b → StarRelClosure r (star a) (star b)

namespace StarRelClosure

/-- `StarRelClosure` is monotone in the underlying relation `r`. -/
theorem mono {A : Type*} [Star A] {r s : A → A → Prop} (hrs : ∀ ⦃a b⦄, r a b → s a b)
    {a b : A} (h : StarRelClosure r a b) : StarRelClosure s a b := by
  induction h with
  | of hab => exact of (hrs hab)
  | star _ ih => exact star ih

/-- Under `InvolutiveStar`, `StarRelClosure r (star a) (star b)` holds if and only if
`StarRelClosure r a b` holds. -/
@[simp, grind =]
theorem star_iff {A : Type*} [InvolutiveStar A] {r : A → A → Prop} {a b : A} :
    StarRelClosure r (Star.star a) (Star.star b) ↔ StarRelClosure r a b :=
  ⟨fun h ↦ by simpa only [star_star] using h.star, StarRelClosure.star⟩

/-- Idempotence of `StarRelClosure`: closing `StarRelClosure r` under `star` adds no new pairs. -/
@[simp, grind =]
theorem idempotent {A : Type*} [Star A] {r : A → A → Prop} {a b : A} :
    StarRelClosure (StarRelClosure r) a b ↔ StarRelClosure r a b := by
  refine ⟨fun h ↦ ?_, StarRelClosure.of⟩
  induction h with
  | of hab => exact hab
  | star _ ih => exact ih.star

/-- Any `Star`-preserving map annihilating `r` also annihilates `StarRelClosure r`. -/
theorem map_eq {A B F : Type*} [Star A] [Star B] [FunLike F A B] [StarHomClass F A B]
    {r : A → A → Prop} (φ : F) (hφ : ∀ a b, r a b → φ a = φ b)
    {a b : A} (hab : StarRelClosure r a b) : φ a = φ b := by
  induction hab with
  | of h => exact hφ _ _ h
  | star _ ih => rw [map_star, map_star, ih]

/-- Pushing `StarRelClosure r` forward along a `StarHomClass` map lands in the star-closure of the
pushed-forward relation. -/
theorem map_rel {A B F : Type*} [Star A] [Star B] [FunLike F A B] [StarHomClass F A B]
    {r : A → A → Prop} {s : B → B → Prop} (φ : F) (hφ : ∀ a b, r a b → s (φ a) (φ b))
    {a b : A} (hab : StarRelClosure r a b) : StarRelClosure s (φ a) (φ b) := by
  induction hab with
  | of h => exact of (hφ _ _ h)
  | star _ ih =>
    rw [map_star, map_star]
    exact ih.star

end StarRelClosure

/-! ### General Quotient Star-Algebras -/

/-- The quotient of a unital `R`-algebra `A` equipped with `Star` by the two-sided ideal congruence
generated by `StarRelClosure r`. -/
@[nolint unusedArguments]
def StarQuot (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Star A]
    (r : A → A → Prop) : Type _ :=
  RingQuot (StarRelClosure r)

namespace StarQuot

/-- Semiring structure on `StarQuot R A r` inherited from `RingQuot`. -/
instance instSemiring (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Star A]
    (r : A → A → Prop) : Semiring (StarQuot R A r) :=
  inferInstanceAs (Semiring (RingQuot (StarRelClosure r)))

/-- Ring structure on `StarQuot R A r` when `A` is a ring, inherited from `RingQuot`. -/
instance instRing (R A : Type*) [CommSemiring R] [Ring A] [Algebra R A] [Star A]
    (r : A → A → Prop) : Ring (StarQuot R A r) :=
  inferInstanceAs (Ring (RingQuot (StarRelClosure r)))

/-- Default `0` inhabitant on `StarQuot R A r`. -/
instance instInhabited (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Star A]
    (r : A → A → Prop) : Inhabited (StarQuot R A r) :=
  inferInstanceAs (Inhabited (RingQuot (StarRelClosure r)))

/-- Scalar action on `StarQuot R A r` inherited from `RingQuot`. -/
instance instSMul (S R A : Type*) [CommSemiring S] [CommSemiring R] [Semiring A]
    [Algebra S A] [Algebra R A] [Star A] (r : A → A → Prop) :
    SMul S (StarQuot R A r) :=
  inferInstanceAs (SMul S (RingQuot (StarRelClosure r)))

/-- Scalar tower algebra structure on `StarQuot R A r` inherited from `RingQuot`. -/
instance (priority := 900) instAlgebraTower (S R A : Type*) [CommSemiring S] [CommSemiring R]
    [Semiring A] [Algebra S A] [Algebra R A] [Star A] (r : A → A → Prop) :
    Algebra S (StarQuot R A r) :=
  inferInstanceAs (Algebra S (RingQuot (StarRelClosure r)))

/-- Canonical `R`-algebra structure on `StarQuot R A r`. -/
instance instAlgebra (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Star A]
    (r : A → A → Prop) : Algebra R (StarQuot R A r) :=
  inferInstance

/-- Scalar tower compatibility on `StarQuot R A r`. -/
instance instIsScalarTower (S T R A : Type*) [CommSemiring S] [CommSemiring T] [CommSemiring R]
    [SMul S T] [Semiring A] [Algebra S A] [Algebra T A] [Algebra R A] [IsScalarTower S T A]
    [Star A] (r : A → A → Prop) :
    IsScalarTower S T (StarQuot R A r) :=
  inferInstanceAs (IsScalarTower S T (RingQuot (StarRelClosure r)))

/-- Commuting scalar actions on `StarQuot R A r`. -/
instance instSMulCommClass (S T R A : Type*) [CommSemiring S] [CommSemiring T] [CommSemiring R]
    [Semiring A] [Algebra S A] [Algebra T A] [Algebra R A] [SMulCommClass S T A]
    [Star A] (r : A → A → Prop) :
    SMulCommClass S T (StarQuot R A r) :=
  inferInstanceAs (SMulCommClass S T (RingQuot (StarRelClosure r)))

/-- Canonical `StarRing` structure on `StarQuot R A r`, constructed by lifting `starRingEquiv`
into the opposite quotient via `RingQuot.lift` so `star` reduces transparently under `module`. -/
instance instStarRing (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
    (r : A → A → Prop) : StarRing (StarQuot R A r) :=
  let φ : RingQuot (StarRelClosure r) →+* (RingQuot (StarRelClosure r))ᵐᵒᵖ :=
    RingQuot.lift ⟨(RingQuot.mkRingHom (StarRelClosure r)).op.comp
        (starRingEquiv : A ≃+* Aᵐᵒᵖ).toRingHom,
      fun _ _ hab ↦ congrArg MulOpposite.op (RingQuot.mkRingHom_rel hab.star)⟩
  { star x := (φ x).unop
    star_involutive x := by
      obtain ⟨a, ha⟩ := RingQuot.mkRingHom_surjective (StarRelClosure r) x
      have hφ : ∀ b, (φ (RingQuot.mkRingHom (StarRelClosure r) b)).unop =
          RingQuot.mkRingHom (StarRelClosure r) (star b) := fun b ↦
        congrArg MulOpposite.unop (RingQuot.lift_mkRingHom_apply _ _ b)
      exact (congrArg (fun y ↦ (φ (φ y).unop).unop) ha.symm).trans
        ((congrArg (fun y ↦ (φ y).unop) (hφ a)).trans
          ((hφ (star a)).trans ((congrArg _ (star_star a)).trans ha)))
    star_mul x y := congrArg MulOpposite.unop (map_mul φ x y)
    star_add x y := congrArg MulOpposite.unop (map_add φ x y) }

/-- On `StarQuot R A r`, the induced `star` operation commutes with `RingQuot.mkAlgHom`. -/
@[simp, grind =]
theorem star_mkAlgHom (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [StarRing A] (r : A → A → Prop) (a : A) :
    Star.star (R := StarQuot R A r) (RingQuot.mkAlgHom R (StarRelClosure r) a) =
      RingQuot.mkAlgHom R (StarRelClosure r) (star a) := by
  have hmk : ∀ b, RingQuot.mkAlgHom R (StarRelClosure r) b =
      RingQuot.mkRingHom (StarRelClosure r) b :=
    fun b ↦ DFunLike.congr_fun (RingQuot.mkAlgHom_coe R (StarRelClosure r)) b
  rw [hmk a, hmk (star a)]
  exact congrArg MulOpposite.unop (RingQuot.lift_mkRingHom_apply _ _ a)

/-- Canonical unital `R`-linear star-algebra quotient homomorphism `A →⋆ₐ[R] StarQuot R A r`. -/
def mk (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
    (r : A → A → Prop) : A →⋆ₐ[R] StarQuot R A r :=
  { RingQuot.mkAlgHom R (StarRelClosure r) with
    map_star' a := (star_mkAlgHom R r a).symm }

/-- Explicit `AlgHom` projection formula for `StarQuot.mk`. -/
theorem toAlgHom_mk (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [StarRing A] (r : A → A → Prop) :
    (mk R r).toAlgHom = RingQuot.mkAlgHom R (StarRelClosure r) :=
  rfl

/-- Pointwise `RingQuot.mkAlgHom` formula for `StarQuot.mk`. -/
theorem mk_def (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
    (r : A → A → Prop) (a : A) :
    mk R r a = RingQuot.mkAlgHom R (StarRelClosure r) a :=
  rfl

/-- Applying `star` to a quotient class `StarQuot.mk R r a` equals `StarQuot.mk R r (star a)`. -/
@[simp, grind =]
theorem star_mk (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
    (r : A → A → Prop) (a : A) :
    star (mk R r a) = mk R r (star a) :=
  star_mkAlgHom R r a

/-- The canonical quotient homomorphism `StarQuot.mk R r` is surjective. -/
theorem mk_surjective (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [StarRing A] (r : A → A → Prop) : Function.Surjective (mk R r) :=
  RingQuot.mkAlgHom_surjective R (StarRelClosure r)

/-- Elements related by `StarRelClosure r` have equal images under `StarQuot.mk R r`. -/
theorem mk_rel_starRelClosure (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [StarRing A] {r : A → A → Prop} {a b : A} (hab : StarRelClosure r a b) :
    mk R r a = mk R r b :=
  RingQuot.mkAlgHom_rel R hab

/-- Elements related by `r` have equal images under `StarQuot.mk R r`. -/
theorem mk_rel (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
    {r : A → A → Prop} {a b : A} (hab : r a b) :
    mk R r a = mk R r b :=
  mk_rel_starRelClosure R (.of hab)

/-- Canonical `StarModule R` structure on `StarQuot R A r` when `A` is a `StarModule` over `R`. -/
instance instStarModule (R A : Type*) [CommSemiring R] [StarRing R] [Semiring A] [Algebra R A]
    [StarRing A] [StarModule R A] (r : A → A → Prop) : StarModule R (StarQuot R A r) where
  star_smul c x := by
    obtain ⟨a, rfl⟩ := mk_surjective R r x
    rw [← map_smul, ← map_star, star_smul, map_smul, map_star]

/-- Two star-algebra homomorphisms out of `StarQuot R A r` agree whenever their precompositions
with `StarQuot.mk R r` agree. -/
@[ext]
theorem hom_ext {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
    [Semiring B] [Algebra R B] [Star B] {r : A → A → Prop}
    {f g : StarQuot R A r →⋆ₐ[R] B} (h : ∀ a, f (mk R r a) = g (mk R r a)) : f = g := by
  ext x
  obtain ⟨a, rfl⟩ := mk_surjective R r x
  exact h a

/-- Universal factorization equivalence for `StarQuot R A r`: unital `R`-linear star-algebra
homomorphisms `StarQuot R A r →⋆ₐ[R] B` correspond bijectively via precomposition with
`StarQuot.mk R r` to unital `R`-linear star-algebra homomorphisms `φ : A →⋆ₐ[R] B` annihilating
`r`. -/
def liftEquiv {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
    [Semiring B] [Algebra R B] [Star B] {r : A → A → Prop} :
    {φ : A →⋆ₐ[R] B // ∀ a b, r a b → φ a = φ b} ≃ (StarQuot R A r →⋆ₐ[R] B) where
  toFun φ :=
    let hφ : ∀ ⦃x y : A⦄, StarRelClosure r x y → φ.val.toAlgHom x = φ.val.toAlgHom y :=
      fun _ _ hxy ↦ StarRelClosure.map_eq φ.val φ.property hxy
    let ψ : StarQuot R A r →ₐ[R] B := RingQuot.liftAlgHom R ⟨φ.val.toAlgHom, hφ⟩
    { toAlgHom := ψ
      map_star' := fun y ↦ by
        obtain ⟨x, rfl⟩ := mk_surjective R r y
        have hmk : ∀ z, ψ (mk R r z) = φ.val z :=
          fun z ↦ RingQuot.liftAlgHom_mkAlgHom_apply R φ.val.toAlgHom hφ z
        rw [← map_star]
        exact (hmk (star x)).trans ((map_star φ.val x).trans (congrArg star (hmk x).symm)) }
  invFun Φ := ⟨Φ.comp (mk R r), fun _ _ hab ↦ congrArg Φ (mk_rel R hab)⟩
  left_inv φ := Subtype.ext <| StarAlgHom.ext fun x ↦
    RingQuot.liftAlgHom_mkAlgHom_apply R φ.val.toAlgHom
      (fun _ _ hxy ↦ StarRelClosure.map_eq φ.val φ.property hxy) x
  right_inv Φ := hom_ext fun x ↦
    RingQuot.liftAlgHom_mkAlgHom_apply R (Φ.comp (mk R r)).toAlgHom _ x

/-- Evaluating `StarQuot.liftEquiv φ` on `StarQuot.mk R r a` returns `φ.1 a`. -/
@[simp, grind =]
theorem liftEquiv_mk {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
    [Semiring B] [Algebra R B] [Star B] {r : A → A → Prop}
    (φ : {φ : A →⋆ₐ[R] B // ∀ a b, r a b → φ a = φ b}) (a : A) :
    liftEquiv φ (mk R r a) = φ.val a :=
  RingQuot.liftAlgHom_mkAlgHom_apply R φ.val.toAlgHom
    (fun _ _ hxy ↦ StarRelClosure.map_eq φ.val φ.property hxy) a

/-- Precomposing `StarQuot.liftEquiv φ` with `StarQuot.mk R r` recovers `φ.1`. -/
@[simp, grind =]
theorem liftEquiv_comp_mk {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
    [Semiring B] [Algebra R B] [Star B] {r : A → A → Prop}
    (φ : {φ : A →⋆ₐ[R] B // ∀ a b, r a b → φ a = φ b}) :
    (liftEquiv φ).comp (mk R r) = φ.val :=
  StarAlgHom.ext (liftEquiv_mk φ)

/-- The inverse of `StarQuot.liftEquiv` sends `Φ` to its precomposition `Φ.comp (StarQuot.mk R r)`.
-/
@[simp, grind =]
theorem liftEquiv_symm_apply {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [StarRing A] [Semiring B] [Algebra R B] [Star B] {r : A → A → Prop}
    (Φ : StarQuot R A r →⋆ₐ[R] B) :
    (liftEquiv.symm Φ).val = Φ.comp (mk R r) :=
  rfl

/-- Uniqueness of the universal quotient factorization through `StarQuot.mk R r`. -/
theorem lift_unique {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
    [Semiring B] [Algebra R B] [Star B] {r : A → A → Prop}
    (φ : {φ : A →⋆ₐ[R] B // ∀ a b, r a b → φ a = φ b})
    (Φ : StarQuot R A r →⋆ₐ[R] B) (hΦ : ∀ a, Φ (mk R r a) = φ.val a) :
    Φ = liftEquiv φ :=
  hom_ext fun a ↦ (hΦ a).trans (liftEquiv_mk φ a).symm

end StarQuot

/-! ### Universal Quotient Star-Algebras over `TauCeti.StarPolynomial` -/

noncomputable section

/-- The universal quotient star-algebra `Q_R(ι, r)` over `R` presented by formal generators
indexed by `ι` and a binary relation `r` on `TauCeti.StarPolynomial R ι`. -/
def UniversalStarQuot (R ι : Type*) [CommSemiring R] [StarRing R]
    (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) : Type _ :=
  StarQuot R (TauCeti.StarPolynomial R ι) r

namespace UniversalStarQuot

/-- Semiring structure on `UniversalStarQuot R ι r`. -/
instance instSemiring (R ι : Type*) [CommSemiring R] [StarRing R]
    (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    Semiring (UniversalStarQuot R ι r) :=
  inferInstanceAs (Semiring (StarQuot R (TauCeti.StarPolynomial R ι) r))

/-- Ring structure on `UniversalStarQuot R ι r` when `R` is a commutative star-ring. -/
instance instRing (R ι : Type*) [CommRing R] [StarRing R]
    (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    Ring (UniversalStarQuot R ι r) :=
  inferInstanceAs (Ring (StarQuot R (TauCeti.StarPolynomial R ι) r))

/-- Default `0` inhabitant on `UniversalStarQuot R ι r`. -/
instance instInhabited (R ι : Type*) [CommSemiring R] [StarRing R]
    (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    Inhabited (UniversalStarQuot R ι r) :=
  inferInstanceAs (Inhabited (StarQuot R (TauCeti.StarPolynomial R ι) r))

/-- Scalar action on `UniversalStarQuot R ι r` inherited from `StarQuot`. -/
instance instSMul (S R ι : Type*) [CommSemiring S] [CommSemiring R] [StarRing R]
    [Algebra S (TauCeti.StarPolynomial R ι)]
    (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    SMul S (UniversalStarQuot R ι r) :=
  inferInstanceAs (SMul S (StarQuot R (TauCeti.StarPolynomial R ι) r))

/-- Scalar tower algebra structure on `UniversalStarQuot R ι r` inherited from `StarQuot`. -/
instance (priority := 900) instAlgebraTower (S R ι : Type*) [CommSemiring S] [CommSemiring R]
    [StarRing R] [Algebra S (TauCeti.StarPolynomial R ι)]
    (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    Algebra S (UniversalStarQuot R ι r) :=
  inferInstanceAs (Algebra S (StarQuot R (TauCeti.StarPolynomial R ι) r))

/-- Canonical `R`-algebra structure on `UniversalStarQuot R ι r`. -/
instance instAlgebra (R ι : Type*) [CommSemiring R] [StarRing R]
    (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    Algebra R (UniversalStarQuot R ι r) :=
  inferInstance

/-- Scalar tower compatibility on `UniversalStarQuot R ι r`. -/
instance instIsScalarTower (S T R ι : Type*) [CommSemiring S] [CommSemiring T] [CommSemiring R]
    [StarRing R] [SMul S T] [Algebra S (TauCeti.StarPolynomial R ι)]
    [Algebra T (TauCeti.StarPolynomial R ι)]
    [IsScalarTower S T (TauCeti.StarPolynomial R ι)]
    (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    IsScalarTower S T (UniversalStarQuot R ι r) :=
  inferInstanceAs (IsScalarTower S T (StarQuot R (TauCeti.StarPolynomial R ι) r))

/-- Commuting scalar actions on `UniversalStarQuot R ι r`. -/
instance instSMulCommClass (S T R ι : Type*) [CommSemiring S] [CommSemiring T] [CommSemiring R]
    [StarRing R] [Algebra S (TauCeti.StarPolynomial R ι)]
    [Algebra T (TauCeti.StarPolynomial R ι)]
    [SMulCommClass S T (TauCeti.StarPolynomial R ι)]
    (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    SMulCommClass S T (UniversalStarQuot R ι r) :=
  inferInstanceAs (SMulCommClass S T (StarQuot R (TauCeti.StarPolynomial R ι) r))

/-- Canonical `StarRing` structure on `UniversalStarQuot R ι r`. -/
instance instStarRing (R ι : Type*) [CommSemiring R] [StarRing R]
    (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    StarRing (UniversalStarQuot R ι r) :=
  inferInstanceAs (StarRing (StarQuot R (TauCeti.StarPolynomial R ι) r))

/-- Canonical `StarModule R` structure on `UniversalStarQuot R ι r`. -/
instance instStarModule (R ι : Type*) [CommSemiring R] [StarRing R]
    (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    StarModule R (UniversalStarQuot R ι r) :=
  inferInstanceAs (StarModule R (StarQuot R (TauCeti.StarPolynomial R ι) r))

section Basic

variable {R ι : Type*} [CommSemiring R] [StarRing R]

/-- Canonical surjective star-algebra quotient homomorphism
`TauCeti.StarPolynomial R ι →⋆ₐ[R] UniversalStarQuot R ι r`. -/
def mk (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    TauCeti.StarPolynomial R ι →⋆ₐ[R] UniversalStarQuot R ι r :=
  StarQuot.mk R r

/-- Explicit `StarQuot.mk` formula for `UniversalStarQuot.mk`. -/
theorem mk_def (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    mk r = StarQuot.mk R r :=
  rfl

/-- The canonical quotient homomorphism `UniversalStarQuot.mk r` is surjective. -/
theorem mk_surjective (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    Function.Surjective (mk r) :=
  StarQuot.mk_surjective R r

/-- Elements of `TauCeti.StarPolynomial R ι` related by `r` have equal images under
`UniversalStarQuot.mk r`. -/
theorem mk_rel {r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop}
    {a b : TauCeti.StarPolynomial R ι} (hab : r a b) :
    mk r a = mk r b :=
  StarQuot.mk_rel R hab

/-- Canonical `ι`-indexed generator family in `UniversalStarQuot R ι r`, sending `i` to the
quotient class of `TauCeti.StarPolynomial.X i`. -/
def gen (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) (i : ι) :
    UniversalStarQuot R ι r :=
  mk r (TauCeti.StarPolynomial.X i)

/-- Explicit formula unfolding `UniversalStarQuot.gen`. -/
theorem gen_def (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) (i : ι) :
    gen r i = mk r (TauCeti.StarPolynomial.X i) :=
  rfl

/-- The quotient map `UniversalStarQuot.mk r` sends each indeterminate `TauCeti.StarPolynomial.X i`
to the generator `UniversalStarQuot.gen r i`. -/
@[simp, grind =]
theorem mk_X (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) (i : ι) :
    mk r (TauCeti.StarPolynomial.X i) = gen r i :=
  rfl

/-- Lifting the generator family `UniversalStarQuot.gen r` from `TauCeti.StarPolynomial R ι`
recovers the quotient map `UniversalStarQuot.mk r`. -/
@[simp, grind =]
theorem lift_gen (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    TauCeti.StarPolynomial.lift (gen r) = mk r :=
  TauCeti.StarPolynomial.hom_ext fun i ↦ by simp

/-- The generators `UniversalStarQuot.gen r` generate `UniversalStarQuot R ι r` as an `R`-linear
star-algebra. -/
@[simp]
theorem adjoin_range_gen (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    StarAlgebra.adjoin R (Set.range (gen r)) = ⊤ := by
  rw [← TauCeti.StarPolynomial.range_lift, lift_gen, StarSubalgebra.eq_top_iff]
  intro y
  obtain ⟨x, rfl⟩ := mk_surjective r y
  exact ⟨x, rfl⟩

/-- Two star-algebra homomorphisms out of `UniversalStarQuot R ι r` agree once they agree on all
generators `UniversalStarQuot.gen r i`. -/
@[ext]
theorem hom_ext {B : Type*} [Semiring B] [Algebra R B] [StarRing B]
    {r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop}
    {f g : UniversalStarQuot R ι r →⋆ₐ[R] B} (h : ∀ i, f (gen r i) = g (gen r i)) : f = g := by
  refine StarQuot.hom_ext fun p ↦ ?_
  have hcomp : f.comp (mk r) = g.comp (mk r) :=
    TauCeti.StarPolynomial.hom_ext fun i ↦ by simpa using h i
  exact DFunLike.congr_fun hcomp p

/-- Universal generator-lifting equivalence for `UniversalStarQuot R ι r`: unital `R`-linear
star-algebra homomorphisms `UniversalStarQuot R ι r →⋆ₐ[R] B` correspond bijectively via
restriction along `UniversalStarQuot.gen r` to families `f : ι → B` whose star-polynomial
evaluation `TauCeti.StarPolynomial.lift f` annihilates `r`. -/
def liftEquiv {B : Type*} [Semiring B] [Algebra R B] [StarRing B] [StarModule R B]
    {r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop} :
    {f : ι → B // ∀ a b, r a b →
      TauCeti.StarPolynomial.lift f a = TauCeti.StarPolynomial.lift f b} ≃
      (UniversalStarQuot R ι r →⋆ₐ[R] B) where
  toFun f :=
    (StarQuot.liftEquiv ⟨TauCeti.StarPolynomial.lift f.val, f.property⟩ :
      UniversalStarQuot R ι r →⋆ₐ[R] B)
  invFun Φ :=
    ⟨fun i ↦ Φ (gen r i), fun a b hab ↦ by
      have hcomp : TauCeti.StarPolynomial.lift (fun i ↦ Φ (gen r i)) = Φ.comp (mk r) :=
        TauCeti.StarPolynomial.hom_ext fun i ↦ TauCeti.StarPolynomial.lift_X _ i
      simpa only [hcomp, StarAlgHom.comp_apply] using congrArg Φ (mk_rel hab)⟩
  left_inv f := Subtype.ext <| funext fun i ↦
    (StarQuot.liftEquiv_mk ⟨TauCeti.StarPolynomial.lift f.val, f.property⟩
      (TauCeti.StarPolynomial.X i)).trans (TauCeti.StarPolynomial.lift_X f.val i)
  right_inv Φ := hom_ext fun i ↦
    (StarQuot.liftEquiv_mk ⟨TauCeti.StarPolynomial.lift (fun j ↦ Φ (gen r j)), _⟩
      (TauCeti.StarPolynomial.X i)).trans
      (TauCeti.StarPolynomial.lift_X (fun j ↦ Φ (gen r j)) i)

/-- Evaluating `UniversalStarQuot.liftEquiv f` on `UniversalStarQuot.mk r p` equals
`TauCeti.StarPolynomial.lift f.1 p`. -/
@[simp, grind =]
theorem liftEquiv_mk {B : Type*} [Semiring B] [Algebra R B] [StarRing B] [StarModule R B]
    {r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop}
    (f : {f : ι → B // ∀ a b, r a b →
      TauCeti.StarPolynomial.lift f a = TauCeti.StarPolynomial.lift f b})
    (p : TauCeti.StarPolynomial R ι) :
    liftEquiv f (mk r p) = TauCeti.StarPolynomial.lift f.val p :=
  StarQuot.liftEquiv_mk ⟨TauCeti.StarPolynomial.lift f.val, f.property⟩ p

/-- Evaluating `UniversalStarQuot.liftEquiv f` on the generator `UniversalStarQuot.gen r i` returns
`f.1 i`. -/
@[simp, grind =]
theorem liftEquiv_gen {B : Type*} [Semiring B] [Algebra R B] [StarRing B] [StarModule R B]
    {r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop}
    (f : {f : ι → B // ∀ a b, r a b →
      TauCeti.StarPolynomial.lift f a = TauCeti.StarPolynomial.lift f b})
    (i : ι) :
    liftEquiv f (gen r i) = f.val i := by
  rw [← mk_X, liftEquiv_mk, TauCeti.StarPolynomial.lift_X]

/-- The inverse of `UniversalStarQuot.liftEquiv` evaluates `Φ` on the generators
`UniversalStarQuot.gen r i`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply {B : Type*} [Semiring B] [Algebra R B] [StarRing B] [StarModule R B]
    {r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop}
    (Φ : UniversalStarQuot R ι r →⋆ₐ[R] B) (i : ι) :
    (liftEquiv.symm Φ).val i = Φ (gen r i) :=
  rfl

/-- Uniqueness of the universal generator lift out of `UniversalStarQuot R ι r`. -/
theorem lift_unique {B : Type*} [Semiring B] [Algebra R B] [StarRing B] [StarModule R B]
    {r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop}
    (f : {f : ι → B // ∀ a b, r a b →
      TauCeti.StarPolynomial.lift f a = TauCeti.StarPolynomial.lift f b})
    (Φ : UniversalStarQuot R ι r →⋆ₐ[R] B) (hΦ : ∀ i, Φ (gen r i) = f.val i) :
    Φ = liftEquiv f :=
  hom_ext fun i ↦ (hΦ i).trans (liftEquiv_gen f i).symm

end Basic

end UniversalStarQuot

end

/-! ### Universal Representation Property & Generator-Range Surjectivity -/

namespace StarAlgebra

section UniversalProperty

universe u v w

variable (R : Type u) [CommRing R] [StarRing R] {ι : Type v}

/-- Given a representation predicate `P` on `ι`-indexed families `f : ι → D` in conjugate-linear
unital `R`-linear star-algebras `D`, a pair `(U, g)` is universal for `P` if `P g` holds and every
`f : ι → D` satisfying `P f` extends uniquely along `g` to a unital `R`-linear star-algebra
homomorphism `Φ : U →⋆ₐ[R] D`. -/
def IsUniversalStarAlgebra
    (P : ∀ {D : Type w} [Ring D] [StarRing D] [Algebra R D] [StarModule R D], (ι → D) → Prop)
    (U : Type w) [Ring U] [StarRing U] [Algebra R U] [StarModule R U] (g : ι → U) : Prop :=
  P g ∧ ∀ {D : Type w} [Ring D] [StarRing D] [Algebra R D] [StarModule R D] (f : ι → D), P f →
    ∃! Φ : U →⋆ₐ[R] D, ∀ i : ι, Φ (g i) = f i

variable {R}

/-- Explicit definitional equality for `StarAlgebra.IsUniversalStarAlgebra`. -/
theorem isUniversalStarAlgebra_def
    {P : ∀ {D : Type w} [Ring D] [StarRing D] [Algebra R D] [StarModule R D], (ι → D) → Prop}
    {U : Type w} [Ring U] [StarRing U] [Algebra R U] [StarModule R U] {g : ι → U} :
    IsUniversalStarAlgebra R P U g =
      (P g ∧ ∀ {D : Type w} [Ring D] [StarRing D] [Algebra R D] [StarModule R D] (f : ι → D),
        P f → ∃! Φ : U →⋆ₐ[R] D, ∀ i : ι, Φ (g i) = f i) :=
  rfl

/-- Characterization of `StarAlgebra.IsUniversalStarAlgebra` by `P g` and unique factorization of
every `P`-representation along `g`. -/
@[simp, grind =]
theorem isUniversalStarAlgebra_iff
    {P : ∀ {D : Type w} [Ring D] [StarRing D] [Algebra R D] [StarModule R D], (ι → D) → Prop}
    {U : Type w} [Ring U] [StarRing U] [Algebra R U] [StarModule R U] {g : ι → U} :
    IsUniversalStarAlgebra R P U g ↔
      P g ∧ ∀ {D : Type w} [Ring D] [StarRing D] [Algebra R D] [StarModule R D] (f : ι → D),
        P f → ∃! Φ : U →⋆ₐ[R] D, ∀ i : ι, Φ (g i) = f i :=
  Iff.rfl

namespace IsUniversalStarAlgebra

variable {P : ∀ {D : Type w} [Ring D] [StarRing D] [Algebra R D] [StarModule R D], (ι → D) → Prop}
  {U : Type w} [Ring U] [StarRing U] [Algebra R U] [StarModule R U] {g : ι → U}

/-- The universal generator map `g : ι → U` satisfies the representation predicate `P`. -/
theorem rep_mem (hU : IsUniversalStarAlgebra R P U g) : P g :=
  hU.1

/-- Every representation `f : ι → D` satisfying `P f` admits a unique unital `R`-linear
star-algebra homomorphism `Φ : U →⋆ₐ[R] D` sending `g i ↦ f i`. -/
theorem existsUnique_lift (hU : IsUniversalStarAlgebra R P U g)
    {D : Type w} [Ring D] [StarRing D] [Algebra R D] [StarModule R D]
    (f : ι → D) (hf : P f) :
    ∃! Φ : U →⋆ₐ[R] D, ∀ i : ι, Φ (g i) = f i :=
  hU.2 f hf

/-- The canonical unital `R`-linear star-algebra homomorphism `U →⋆ₐ[R] D` induced by a
representation `f : ι → D` satisfying `P f`. -/
noncomputable def lift {g : ι → U} (hU : IsUniversalStarAlgebra R P U g)
    {D : Type w} [Ring D] [StarRing D] [Algebra R D] [StarModule R D]
    (f : ι → D) (hf : P f) : U →⋆ₐ[R] D :=
  (hU.existsUnique_lift f hf).choose

/-- Evaluating `StarAlgebra.IsUniversalStarAlgebra.lift` on each generator `g i` returns `f i`. -/
@[simp]
theorem lift_gen {g : ι → U} (hU : IsUniversalStarAlgebra R P U g)
    {D : Type w} [Ring D] [StarRing D] [Algebra R D] [StarModule R D]
    (f : ι → D) (hf : P f) (i : ι) :
    hU.lift f hf (g i) = f i :=
  (hU.existsUnique_lift f hf).choose_spec.1 i

/-- Uniqueness of `StarAlgebra.IsUniversalStarAlgebra.lift`. -/
theorem lift_unique {g : ι → U} (hU : IsUniversalStarAlgebra R P U g)
    {D : Type w} [Ring D] [StarRing D] [Algebra R D] [StarModule R D]
    {f : ι → D} (hf : P f) (Φ : U →⋆ₐ[R] D) (hΦ : ∀ i : ι, Φ (g i) = f i) :
    Φ = hU.lift (g := g) f hf :=
  (hU.existsUnique_lift f hf).choose_spec.2 Φ hΦ

/-- Two unital `R`-linear star-algebra homomorphisms out of a universal star-algebra `(U, g)` whose
pushforward `Φ₁ ∘ g` satisfies `P` coincide whenever they agree on `g`. -/
theorem hom_ext (hU : IsUniversalStarAlgebra R P U g)
    {D : Type w} [Ring D] [StarRing D] [Algebra R D] [StarModule R D]
    {Φ₁ Φ₂ : U →⋆ₐ[R] D} (hP : P (Φ₁ ∘ g)) (h : ∀ i : ι, Φ₁ (g i) = Φ₂ (g i)) :
    Φ₁ = Φ₂ :=
  (hU.lift_unique hP Φ₁ (fun _ ↦ rfl)).trans
    (hU.lift_unique hP Φ₂ (fun i ↦ (h i).symm)).symm

/-- Any unital `R`-linear star-algebra endomorphism of `U` fixing every generator `g i` is the
identity homomorphism `StarAlgHom.id R U`. -/
theorem hom_eq_id (hU : IsUniversalStarAlgebra R P U g)
    {Φ : U →⋆ₐ[R] U} (hΦ : ∀ i : ι, Φ (g i) = g i) :
    Φ = StarAlgHom.id R U :=
  (hU.lift_unique hU.rep_mem Φ hΦ).trans
    (hU.lift_unique hU.rep_mem (StarAlgHom.id R U) (fun _ ↦ rfl)).symm

/-- Generator-range surjectivity: if `(U₂, g₂)` is universal for a predicate `P` reflected along
injective unital `R`-linear star-algebra homomorphisms into `U₂`, then any unital `R`-linear
star-algebra homomorphism `Φ : U₁ →⋆ₐ[R] U₂` whose range contains every `g₂ i` is surjective. -/
theorem surjective_of_range_mem
    {U₁ U₂ : Type w} [Ring U₁] [StarRing U₁] [Algebra R U₁]
    [Ring U₂] [StarRing U₂] [Algebra R U₂] [StarModule R U₂] {g₂ : ι → U₂}
    (hU₂ : IsUniversalStarAlgebra R P U₂ g₂) (Φ : U₁ →⋆ₐ[R] U₂)
    (hgen : ∀ i : ι, g₂ i ∈ Set.range Φ)
    (hP : ∀ {D : Type w} [Ring D] [StarRing D] [Algebra R D] [StarModule R D]
      (Ψ : D →⋆ₐ[R] U₂), Function.Injective Ψ → ∀ f : ι → D, (∀ i, Ψ (f i) = g₂ i) → P f) :
    Function.Surjective Φ := by
  let f : ι → Φ.range := fun i ↦ ⟨g₂ i, hgen i⟩
  have hf : P f := hP Φ.range.subtype Subtype.val_injective f (fun _ ↦ rfl)
  let Ψ : U₂ →⋆ₐ[R] Φ.range := hU₂.lift f hf
  have hid : Φ.range.subtype.comp Ψ = StarAlgHom.id R U₂ :=
    hU₂.hom_eq_id fun i ↦ congrArg Subtype.val (hU₂.lift_gen f hf i)
  intro y
  have hy : (Ψ y : U₂) = y := DFunLike.congr_fun hid y
  obtain ⟨x, hx⟩ := (Ψ y).property
  exact ⟨x, hx.trans hy⟩

end IsUniversalStarAlgebra

end UniversalProperty

end StarAlgebra

namespace UniversalStarQuot

universe u v

variable {R : Type u} [CommRing R] [StarRing R] {ι : Type v}

/-- For every relation `r` on `TauCeti.StarPolynomial R ι`, `(UniversalStarQuot R ι r, gen r)`
satisfies `StarAlgebra.IsUniversalStarAlgebra` for representations `f : ι → D` whose
star-polynomial evaluation `TauCeti.StarPolynomial.lift f` annihilates `r`. -/
theorem isUniversalStarAlgebra_mk
    (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop) :
    StarAlgebra.IsUniversalStarAlgebra R
      (fun {D : Type (max u v)} [Ring D] [StarRing D] [Algebra R D] [StarModule R D]
        (f : ι → D) ↦
        ∀ a b, r a b → TauCeti.StarPolynomial.lift f a = TauCeti.StarPolynomial.lift f b)
      (UniversalStarQuot R ι r) (gen r) := by
  refine ⟨fun a b hab ↦ ?_, fun f hf ↦ ?_⟩
  · simpa only [lift_gen] using mk_rel hab
  · exact ⟨liftEquiv ⟨f, hf⟩, liftEquiv_gen ⟨f, hf⟩, lift_unique ⟨f, hf⟩⟩

/-- If a representation predicate `P` on conjugate-linear unital `R`-linear star-algebras is
equivalent to annihilating a binary relation `r` on `TauCeti.StarPolynomial R ι`, then
`(UniversalStarQuot R ι r, gen r)` satisfies `StarAlgebra.IsUniversalStarAlgebra` for `P`. -/
theorem isUniversalStarAlgebra
    {P : ∀ {D : Type (max u v)} [Ring D] [StarRing D] [Algebra R D] [StarModule R D],
      (ι → D) → Prop}
    (r : TauCeti.StarPolynomial R ι → TauCeti.StarPolynomial R ι → Prop)
    (hP : ∀ {D : Type (max u v)} [Ring D] [StarRing D] [Algebra R D] [StarModule R D]
      (f : ι → D), P f ↔
        ∀ a b, r a b → TauCeti.StarPolynomial.lift f a = TauCeti.StarPolynomial.lift f b) :
    StarAlgebra.IsUniversalStarAlgebra R P (UniversalStarQuot R ι r) (gen r) := by
  have hmk := isUniversalStarAlgebra_mk (R := R) (ι := ι) r
  exact ⟨(hP (gen r)).mpr hmk.rep_mem, fun f hf ↦ hmk.existsUnique_lift f ((hP f).mp hf)⟩

end UniversalStarQuot

namespace StarAlgebra

private def twoProjRel :
    TauCeti.StarPolynomial ℂ (Fin 2) → TauCeti.StarPolynomial ℂ (Fin 2) → Prop :=
  fun a b ↦ ∃ i : Fin 2,
    (a = star (TauCeti.StarPolynomial.X i) ∧ b = TauCeti.StarPolynomial.X i) ∨
      (a = TauCeti.StarPolynomial.X i * TauCeti.StarPolynomial.X i ∧
        b = TauCeti.StarPolynomial.X i)

private lemma twoProjRel_iff {D : Type} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    (f : Fin 2 → D) :
    (∀ i : Fin 2, star (f i) = f i ∧ f i * f i = f i) ↔
      ∀ a b, twoProjRel a b →
        TauCeti.StarPolynomial.lift f a = TauCeti.StarPolynomial.lift f b := by
  refine ⟨fun hf a b hab ↦ ?_, fun hrel i ↦ ⟨?_, ?_⟩⟩
  · rcases hab with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp [(hf i).1]
    · simp [(hf i).2]
  · simpa using hrel _ _ ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  · simpa using hrel _ _ ⟨i, Or.inr ⟨rfl, rfl⟩⟩

private lemma twoProjWitness_spec :
    ∀ i : Fin 2,
      star ((fun j : Fin 2 ↦ if j = 0 then ((1, 0) : ℂ × ℂ) else (0, 1)) i) =
        (fun j : Fin 2 ↦ if j = 0 then ((1, 0) : ℂ × ℂ) else (0, 1)) i ∧
      (fun j : Fin 2 ↦ if j = 0 then ((1, 0) : ℂ × ℂ) else (0, 1)) i *
        (fun j : Fin 2 ↦ if j = 0 then ((1, 0) : ℂ × ℂ) else (0, 1)) i =
        (fun j : Fin 2 ↦ if j = 0 then ((1, 0) : ℂ × ℂ) else (0, 1)) i := by
  intro i
  fin_cases i <;> constructor <;> ext <;> simp

/-- Nontrivial positive witness over `ℂ` for `StarAlgebra.IsUniversalStarAlgebra` on two
self-adjoint idempotent generators (`star (f i) = f i` and `f i * f i = f i`), realized in `ℂ × ℂ`.
-/
theorem exists_isUniversalStarAlgebra :
    ∃ (U : Type) (_ : Ring U) (_ : StarRing U) (_ : Algebra ℂ U) (_ : StarModule ℂ U)
      (_ : Nontrivial U) (g : Fin 2 → U),
      IsUniversalStarAlgebra ℂ
        (fun {D} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D] (f : Fin 2 → D) ↦
          ∀ i : Fin 2, star (f i) = f i ∧ f i * f i = f i)
        U g := by
  have hU : IsUniversalStarAlgebra ℂ
      (fun {D} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D] (f : Fin 2 → D) ↦
        ∀ i : Fin 2, star (f i) = f i ∧ f i * f i = f i)
      (UniversalStarQuot ℂ (Fin 2) twoProjRel) (UniversalStarQuot.gen twoProjRel) :=
    UniversalStarQuot.isUniversalStarAlgebra twoProjRel twoProjRel_iff
  have hnt : Nontrivial (UniversalStarQuot ℂ (Fin 2) twoProjRel) :=
    RingHom.domain_nontrivial (hU.lift (D := ℂ × ℂ) _ twoProjWitness_spec).toRingHom
  exact ⟨UniversalStarQuot ℂ (Fin 2) twoProjRel, inferInstance, inferInstance, inferInstance,
    inferInstance, hnt, UniversalStarQuot.gen twoProjRel, hU⟩

/-- On the nontrivial complex star-algebra `ℂ`, the constant unit generator map
`fun _ : Fin 2 ↦ (1 : ℂ)` is not universal for unconstrained pairs. -/
theorem not_isUniversalStarAlgebra_const_one :
    ¬ IsUniversalStarAlgebra ℂ
        (fun {D} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D] (_ : Fin 2 → D) ↦ True)
        ℂ (fun _ ↦ (1 : ℂ)) := by
  rw [isUniversalStarAlgebra_iff]
  rintro ⟨_, hlift⟩
  obtain ⟨Φ, hΦ, _⟩ := hlift (D := ℂ) (fun i ↦ if i = 0 then 1 else 2) trivial
  have h12 : (1 : ℂ) = 2 := (map_one Φ).symm.trans (hΦ 1)
  norm_num at h12

/-- Nontrivial negative witness over `ℂ` for `StarAlgebra.IsUniversalStarAlgebra`: there exists a
nontrivial complex star-algebra `(U, g)` on two generators that is not universal for unconstrained
pairs. -/
theorem exists_not_isUniversalStarAlgebra :
    ∃ (U : Type) (_ : Ring U) (_ : StarRing U) (_ : Algebra ℂ U) (_ : StarModule ℂ U)
      (_ : Nontrivial U) (g : Fin 2 → U),
      ¬ IsUniversalStarAlgebra ℂ
        (fun {D} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D] (_ : Fin 2 → D) ↦ True)
        U g :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ ↦ (1 : ℂ), not_isUniversalStarAlgebra_const_one⟩

end StarAlgebra
