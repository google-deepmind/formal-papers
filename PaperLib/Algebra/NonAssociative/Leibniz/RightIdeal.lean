module

public import PaperLib.Algebra.NonAssociative.Leibniz.Right

/-!
# Products, Subalgebras, Two-Sided Ideals, and Quotients of Right Leibniz Algebras

This module develops Lie algebra bridges, binary and indexed products, subalgebras, two-sided
ideals, complete lattice structures, ideal spans, kernels, and quotient algebras for right Leibniz
algebras over arbitrary commutative rings under standard Lean axioms.

## Main declarations

- `RightLeibnizAlgebra.toLieAlgebraOfLieSelf`, `RightLeibnizHom.toLieHom`,
  `LieHom.toRightLeibnizHom`, `RightLeibnizEquiv.toLieEquiv`, `LieEquiv.toRightLeibnizEquiv`:
  bridges between right Leibniz algebras with vanishing diagonal brackets and Lie algebras.
- `RightLeibnizRing.instProd`, `RightLeibnizAlgebra.instProd`, `RightLeibnizRing.instPi`,
  `RightLeibnizAlgebra.instPi`, `RightLeibnizHom.fst`, `RightLeibnizHom.snd`,
  `RightLeibnizHom.inl`, `RightLeibnizHom.inr`, `RightLeibnizHom.prod`,
  `RightLeibnizHom.piProj`, `RightLeibnizHom.piSingle`: binary and indexed products of right
  Leibniz algebras and canonical projections and inclusions.
- `RightLeibnizSubalgebra`, `RightLeibnizSubalgebra.incl`, `RightLeibnizSubalgebra.comap`,
  `RightLeibnizSubalgebra.map`, `RightLeibnizSubalgebra.toLieRingOfLieSelf`,
  `RightLeibnizSubalgebra.toLieAlgebraOfLieSelf`: right Leibniz subalgebras and their complete
  lattice and Lie specialization.
- `RightLeibnizIdeal`, `RightLeibnizIdeal.incl`, `RightLeibnizIdeal.idealSpan`,
  `RightLeibnizIdeal.comap`, `RightLeibnizIdeal.map`, `RightLeibnizHom.ker`: two-sided ideals,
  their complete lattice, ideal generation, pushforward/pullback Galois connection, and kernels.
- `RightLeibnizIdeal.instHasQuotient`, `RightLeibnizIdeal.Quotient`, `RightLeibnizIdeal.mkQ`,
  `RightLeibnizIdeal.liftQ`, `RightLeibnizIdeal.mapQ`: quotient right Leibniz algebras and their
  universal factorization properties.

## References

* Ivan Kaygorodov, Karimbergen Kudaybergenov, Inomjon Yuldashev, *Local derivations of
  semisimple Leibniz algebras*, arXiv:2202.00305 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

universe u v w w₁

/-! ### Lie bridges for right Leibniz algebras -/

namespace RightLeibnizAlgebra

/-- A right Leibniz `R`-algebra in which all diagonal brackets vanish is a Lie `R`-algebra. -/
@[instance_reducible]
def toLieAlgebraOfLieSelf {R : Type u} {A : Type v} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] (h : ∀ x : A, ⁅x, x⁆ = 0) :
    @LieAlgebra R A _ (RightLeibnizRing.toLieRingOfLieSelf h) :=
  @LieAlgebra.mk R A _ (RightLeibnizRing.toLieRingOfLieSelf h) _
    (fun r x y ↦ RightLeibnizAlgebra.lie_smul r x y)

end RightLeibnizAlgebra

namespace RightLeibnizHom

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} [CommRing R]
  [LieRing A₁] [LieAlgebra R A₁] [LieRing A₂] [LieAlgebra R A₂]

/-- Reinterprets a right Leibniz algebra homomorphism between Lie algebras as a `LieHom`. -/
def toLieHom (f : RightLeibnizHom R A₁ A₂) : A₁ →ₗ⁅R⁆ A₂ where
  toLinearMap := f.toLinearMap
  map_lie' := fun {x y} ↦ f.map_lie x y

@[simp] theorem toLieHom_apply (f : RightLeibnizHom R A₁ A₂) (x : A₁) :
    f.toLieHom x = f x := rfl

end RightLeibnizHom

namespace LieHom

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} [CommRing R]
  [LieRing A₁] [LieAlgebra R A₁] [LieRing A₂] [LieAlgebra R A₂]

/-- Reinterprets a Lie algebra homomorphism `f : A₁ →ₗ⁅R⁆ A₂` as a `RightLeibnizHom`. -/
def toRightLeibnizHom (f : A₁ →ₗ⁅R⁆ A₂) : RightLeibnizHom R A₁ A₂ where
  toLinearMap := f.toLinearMap
  map_lie' x y := f.map_lie x y

@[simp] theorem toRightLeibnizHom_apply (f : A₁ →ₗ⁅R⁆ A₂) (x : A₁) :
    f.toRightLeibnizHom x = f x := rfl

end LieHom

namespace RightLeibnizEquiv

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} [CommRing R]
  [LieRing A₁] [LieAlgebra R A₁] [LieRing A₂] [LieAlgebra R A₂]

/-- Reinterprets a right Leibniz algebra equivalence between Lie algebras as a `LieEquiv`. -/
def toLieEquiv (e : RightLeibnizEquiv R A₁ A₂) : A₁ ≃ₗ⁅R⁆ A₂ :=
  { e.toLinearEquiv with
    map_lie' := fun {x y} ↦ e.map_lie x y }

@[simp] theorem toLieEquiv_apply (e : RightLeibnizEquiv R A₁ A₂) (x : A₁) :
    e.toLieEquiv x = e x := rfl

@[simp] theorem toLieEquiv_symm_apply (e : RightLeibnizEquiv R A₁ A₂) (x : A₂) :
    e.toLieEquiv.symm x = e.symm x := rfl

end RightLeibnizEquiv

namespace LieEquiv

variable {R : Type u} {A₁ : Type v} {A₂ : Type w} [CommRing R]
  [LieRing A₁] [LieAlgebra R A₁] [LieRing A₂] [LieAlgebra R A₂]

/-- Reinterprets a Lie algebra equivalence `e : A₁ ≃ₗ⁅R⁆ A₂` as a `RightLeibnizEquiv`. -/
def toRightLeibnizEquiv (e : A₁ ≃ₗ⁅R⁆ A₂) : RightLeibnizEquiv R A₁ A₂ where
  toLinearEquiv := e.toLinearEquiv
  map_lie' x y := e.map_lie x y

@[simp] theorem toRightLeibnizEquiv_apply (e : A₁ ≃ₗ⁅R⁆ A₂) (x : A₁) :
    e.toRightLeibnizEquiv x = e x := rfl

@[simp] theorem toRightLeibnizEquiv_symm_apply (e : A₁ ≃ₗ⁅R⁆ A₂) (x : A₂) :
    e.toRightLeibnizEquiv.symm x = e.symm x := rfl

end LieEquiv

/-! ### Binary and indexed products of right Leibniz algebras -/

namespace RightLeibnizRing

section ProdPi

variable {A₁ : Type u} {A₂ : Type v} [RightLeibnizRing A₁] [RightLeibnizRing A₂]

/-- Binary product of right Leibniz rings with componentwise bracket. -/
instance instProd : RightLeibnizRing (A₁ × A₂) where
  toAddCommGroup := inferInstanceAs (AddCommGroup (A₁ × A₂))
  bracket x y := (⁅x.1, y.1⁆, ⁅x.2, y.2⁆)
  add_lie _ _ _ := Prod.ext (RightLeibnizRing.add_lie _ _ _) (RightLeibnizRing.add_lie _ _ _)
  lie_add _ _ _ := Prod.ext (RightLeibnizRing.lie_add _ _ _) (RightLeibnizRing.lie_add _ _ _)
  lie_leibniz _ _ _ :=
    Prod.ext (RightLeibnizRing.lie_leibniz _ _ _) (RightLeibnizRing.lie_leibniz _ _ _)

/-- Definitional componentwise formula for the product right Leibniz bracket. -/
theorem prod_bracket_def (x y : A₁ × A₂) : (⁅x, y⁆ : A₁ × A₂) = (⁅x.1, y.1⁆, ⁅x.2, y.2⁆) := rfl

@[simp] theorem fst_lie (x y : A₁ × A₂) : (⁅x, y⁆ : A₁ × A₂).1 = ⁅x.1, y.1⁆ := rfl

@[simp] theorem snd_lie (x y : A₁ × A₂) : (⁅x, y⁆ : A₁ × A₂).2 = ⁅x.2, y.2⁆ := rfl

variable {ι : Type w} {A : ι → Type v} [∀ i, RightLeibnizRing (A i)]

/-- Dependent product of right Leibniz rings with pointwise bracket. -/
instance instPi : RightLeibnizRing (∀ i : ι, A i) where
  toAddCommGroup := inferInstanceAs (AddCommGroup (∀ i : ι, A i))
  bracket x y i := ⁅x i, y i⁆
  add_lie x y z := funext fun i ↦ RightLeibnizRing.add_lie (x i) (y i) (z i)
  lie_add x y z := funext fun i ↦ RightLeibnizRing.lie_add (x i) (y i) (z i)
  lie_leibniz x y z := funext fun i ↦ RightLeibnizRing.lie_leibniz (x i) (y i) (z i)

@[simp] theorem pi_lie_apply (x y : ∀ i : ι, A i) (i : ι) : ⁅x, y⁆ i = ⁅x i, y i⁆ := rfl

end ProdPi

end RightLeibnizRing

namespace RightLeibnizAlgebra

/-- Binary product of right Leibniz `R`-algebras. -/
instance instProd {R : Type w} {A₁ : Type u} {A₂ : Type v} [CommRing R]
    [RightLeibnizRing A₁] [RightLeibnizAlgebra R A₁]
    [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂] :
    RightLeibnizAlgebra R (A₁ × A₂) where
  toModule := inferInstanceAs (Module R (A₁ × A₂))
  smul_lie r x y := Prod.ext (RightLeibnizAlgebra.smul_lie r x.1 y.1)
    (RightLeibnizAlgebra.smul_lie r x.2 y.2)
  lie_smul r x y := Prod.ext (RightLeibnizAlgebra.lie_smul r x.1 y.1)
    (RightLeibnizAlgebra.lie_smul r x.2 y.2)

/-- Dependent product of right Leibniz `R`-algebras. -/
instance instPi {R : Type w} {ι : Type w₁} {A : ι → Type v} [CommRing R]
    [∀ i, RightLeibnizRing (A i)] [∀ i, RightLeibnizAlgebra R (A i)] :
    RightLeibnizAlgebra R (∀ i : ι, A i) where
  toModule := inferInstanceAs (Module R (∀ i : ι, A i))
  smul_lie r x y := funext fun i ↦ RightLeibnizAlgebra.smul_lie r (x i) (y i)
  lie_smul r x y := funext fun i ↦ RightLeibnizAlgebra.lie_smul r (x i) (y i)

end RightLeibnizAlgebra

namespace RightLeibnizHom

section ProdPi

variable (R : Type w) (A₁ : Type u) (A₂ : Type v) [CommRing R]
  [RightLeibnizRing A₁] [RightLeibnizAlgebra R A₁]
  [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]

/-- First projection from a binary product of right Leibniz algebras. -/
def fst : RightLeibnizHom R (A₁ × A₂) A₁ where
  toLinearMap := LinearMap.fst R A₁ A₂
  map_lie' _ _ := rfl

/-- Second projection from a binary product of right Leibniz algebras. -/
def snd : RightLeibnizHom R (A₁ × A₂) A₂ where
  toLinearMap := LinearMap.snd R A₁ A₂
  map_lie' _ _ := rfl

/-- Left inclusion into a binary product of right Leibniz algebras. -/
def inl : RightLeibnizHom R A₁ (A₁ × A₂) where
  toLinearMap := LinearMap.inl R A₁ A₂
  map_lie' _ _ := by ext <;> simp

/-- Right inclusion into a binary product of right Leibniz algebras. -/
def inr : RightLeibnizHom R A₂ (A₁ × A₂) where
  toLinearMap := LinearMap.inr R A₁ A₂
  map_lie' _ _ := by ext <;> simp

variable {R A₁ A₂}

@[simp] theorem fst_apply (x : A₁ × A₂) : fst R A₁ A₂ x = x.1 := rfl

@[simp] theorem snd_apply (x : A₁ × A₂) : snd R A₁ A₂ x = x.2 := rfl

@[simp] theorem toLinearMap_fst : (fst R A₁ A₂ : A₁ × A₂ →ₗ[R] A₁) = LinearMap.fst R A₁ A₂ := rfl

@[simp] theorem toLinearMap_snd : (snd R A₁ A₂ : A₁ × A₂ →ₗ[R] A₂) = LinearMap.snd R A₁ A₂ := rfl

@[simp] theorem inl_apply (x : A₁) : inl R A₁ A₂ x = (x, 0) := rfl

@[simp] theorem inr_apply (x : A₂) : inr R A₁ A₂ x = (0, x) := rfl

@[simp] theorem toLinearMap_inl : (inl R A₁ A₂ : A₁ →ₗ[R] A₁ × A₂) = LinearMap.inl R A₁ A₂ := rfl

@[simp] theorem toLinearMap_inr : (inr R A₁ A₂ : A₂ →ₗ[R] A₁ × A₂) = LinearMap.inr R A₁ A₂ := rfl

/-- The first projection `RightLeibnizHom.fst` is surjective. -/
theorem fst_surjective : Function.Surjective (fst R A₁ A₂) := fun x ↦ ⟨(x, 0), rfl⟩

/-- The second projection `RightLeibnizHom.snd` is surjective. -/
theorem snd_surjective : Function.Surjective (snd R A₁ A₂) := fun x ↦ ⟨(0, x), rfl⟩

/-- The left inclusion `RightLeibnizHom.inl` is injective. -/
theorem inl_injective : Function.Injective (inl R A₁ A₂) := fun _ _ h ↦ (Prod.ext_iff.mp h).1

/-- The right inclusion `RightLeibnizHom.inr` is injective. -/
theorem inr_injective : Function.Injective (inr R A₁ A₂) := fun _ _ h ↦ (Prod.ext_iff.mp h).2

/-- Product of two right Leibniz algebra homomorphisms into `A₁` and `A₂`. -/
def prod {A : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    (f : RightLeibnizHom R A A₁) (g : RightLeibnizHom R A A₂) :
    RightLeibnizHom R A (A₁ × A₂) where
  toLinearMap := LinearMap.prod f.toLinearMap g.toLinearMap
  map_lie' x y := Prod.ext (f.map_lie x y) (g.map_lie x y)

@[simp] theorem prod_apply {A : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    (f : RightLeibnizHom R A A₁) (g : RightLeibnizHom R A A₂) (x : A) :
    prod f g x = (f x, g x) := rfl

@[simp] theorem fst_comp_prod {A : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    (f : RightLeibnizHom R A A₁) (g : RightLeibnizHom R A A₂) :
    (fst R A₁ A₂).comp (prod f g) = f := rfl

@[simp] theorem snd_comp_prod {A : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra R A]
    (f : RightLeibnizHom R A A₁) (g : RightLeibnizHom R A A₂) :
    (snd R A₁ A₂).comp (prod f g) = g := rfl

variable (R) {ι : Type w₁} (A : ι → Type v)
  [∀ i, RightLeibnizRing (A i)] [∀ i, RightLeibnizAlgebra R (A i)]

/-- Projection from an indexed product of right Leibniz algebras onto factor `i`. -/
def piProj (i : ι) : RightLeibnizHom R (∀ j, A j) (A i) where
  toLinearMap := LinearMap.proj i
  map_lie' _ _ := rfl

/-- Inclusion of factor `i` into an indexed product of right Leibniz algebras. -/
def piSingle [DecidableEq ι] (i : ι) : RightLeibnizHom R (A i) (∀ j, A j) where
  toLinearMap := LinearMap.single R A i
  map_lie' x y := funext fun j ↦ by
    by_cases h : j = i
    · subst h; simp
    · simp [h]

variable {R A}

@[simp] theorem piProj_apply (i : ι) (x : ∀ j, A j) : piProj R A i x = x i := rfl

@[simp] theorem toLinearMap_piProj (i : ι) :
    (piProj R A i : (∀ j, A j) →ₗ[R] A i) = LinearMap.proj i := rfl

@[simp] theorem piSingle_apply [DecidableEq ι] (i : ι) (x : A i) :
    piSingle R A i x = Pi.single i x := rfl

@[simp] theorem piSingle_apply_same [DecidableEq ι] (i : ι) (x : A i) :
    piSingle R A i x i = x := Pi.single_eq_same i x

@[simp] theorem piSingle_apply_ne [DecidableEq ι] {i j : ι} (h : j ≠ i) (x : A i) :
    piSingle R A i x j = 0 := Pi.single_eq_of_ne h x

/-- The projection `RightLeibnizHom.piProj R A i` is surjective. -/
theorem piProj_surjective (i : ι) : Function.Surjective (piProj R A i) := fun x ↦ by
  classical
  exact ⟨Pi.single i x, Pi.single_eq_same i x⟩

/-- The inclusion `RightLeibnizHom.piSingle R A i` is injective. -/
theorem piSingle_injective [DecidableEq ι] (i : ι) : Function.Injective (piSingle R A i) :=
  Pi.single_injective i

end ProdPi

end RightLeibnizHom

/-! ### Right Leibniz subalgebras, two-sided ideals, and quotients -/

/-- A right Leibniz subalgebra of a right Leibniz `R`-algebra `A` is an `R`-submodule closed under
the right Leibniz bracket. -/
structure RightLeibnizSubalgebra (R : Type u) (A : Type v) [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] extends Submodule R A where
  /-- A right Leibniz subalgebra is closed under the right Leibniz bracket. -/
  lie_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → ⁅x, y⁆ ∈ carrier

namespace RightLeibnizSubalgebra

section Basic

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- `SetLike` instance on `RightLeibnizSubalgebra`. -/
instance instSetLike : SetLike (RightLeibnizSubalgebra R A) A where
  coe K := K.carrier
  coe_injective K₁ K₂ h := by
    rcases K₁ with ⟨⟨⟩⟩; rcases K₂ with ⟨⟨⟩⟩; congr; exact SetLike.coe_injective h

/-- Coercion from a right Leibniz subalgebra to its underlying `R`-submodule. -/
instance (priority := mid) instCoeOutSubmodule :
    CoeOut (RightLeibnizSubalgebra R A) (Submodule R A) :=
  ⟨RightLeibnizSubalgebra.toSubmodule⟩

/-- `PartialOrder` instance on `RightLeibnizSubalgebra` induced by set inclusion. -/
instance instPartialOrder : PartialOrder (RightLeibnizSubalgebra R A) :=
  .ofSetLike (RightLeibnizSubalgebra R A)

/-- `AddSubgroupClass` instance on `RightLeibnizSubalgebra`. -/
instance instAddSubgroupClass : AddSubgroupClass (RightLeibnizSubalgebra R A) A where
  add_mem := Submodule.add_mem _
  zero_mem K := K.zero_mem'
  neg_mem {K} _ hx := show -_ ∈ K.toSubmodule from neg_mem hx

/-- `SMulMemClass` instance on `RightLeibnizSubalgebra`. -/
instance instSMulMemClass : SMulMemClass (RightLeibnizSubalgebra R A) R A where
  smul_mem {K} := SMulMemClass.smul_mem (s := K.toSubmodule)

/-- Every right Leibniz subalgebra is a right Leibniz ring under the restricted operations. -/
instance instRightLeibnizRing (K : RightLeibnizSubalgebra R A) : RightLeibnizRing ↥K where
  toAddCommGroup := inferInstanceAs (AddCommGroup ↥K)
  bracket x y := ⟨⁅x.val, y.val⁆, K.lie_mem' x.property y.property⟩
  add_lie _ _ _ := Subtype.ext (RightLeibnizRing.add_lie _ _ _)
  lie_add _ _ _ := Subtype.ext (RightLeibnizRing.lie_add _ _ _)
  lie_leibniz _ _ _ := Subtype.ext (RightLeibnizRing.lie_leibniz _ _ _)

/-- Every right Leibniz subalgebra is a right Leibniz `R`-algebra under restricted operations. -/
instance instRightLeibnizAlgebra (K : RightLeibnizSubalgebra R A) :
    RightLeibnizAlgebra R ↥K where
  toModule := inferInstanceAs (Module R ↥K)
  smul_lie _ _ _ := Subtype.ext (RightLeibnizAlgebra.smul_lie _ _ _)
  lie_smul _ _ _ := Subtype.ext (RightLeibnizAlgebra.lie_smul _ _ _)

@[simp, norm_cast] theorem coe_bracket (K : RightLeibnizSubalgebra R A) (x y : K) :
    ((⁅x, y⁆ : K) : A) = ⁅(x : A), (y : A)⁆ := rfl

@[simp] theorem mem_toSubmodule (K : RightLeibnizSubalgebra R A) {x : A} :
    x ∈ K.toSubmodule ↔ x ∈ K := Iff.rfl

@[simp] theorem mem_mk_iff (p : Submodule R A) (h) {x : A} :
    x ∈ (⟨p, h⟩ : RightLeibnizSubalgebra R A) ↔ x ∈ p := Iff.rfl

@[simp] theorem toSubmodule_mk (p : Submodule R A) (h) :
    (⟨p, h⟩ : RightLeibnizSubalgebra R A).toSubmodule = p := rfl

@[ext] theorem ext {K₁ K₂ : RightLeibnizSubalgebra R A} (h : ∀ x, x ∈ K₁ ↔ x ∈ K₂) : K₁ = K₂ :=
  SetLike.ext h

/-- Injectivity of the forgetful map `toSubmodule` on `RightLeibnizSubalgebra`. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : RightLeibnizSubalgebra R A → Submodule R A) :=
  fun _ _ h ↦ by ext x; rw [← mem_toSubmodule, ← mem_toSubmodule, h]

@[simp] theorem toSubmodule_inj {K₁ K₂ : RightLeibnizSubalgebra R A} :
    K₁.toSubmodule = K₂.toSubmodule ↔ K₁ = K₂ := toSubmodule_injective.eq_iff

/-- Ordering on right Leibniz subalgebras agrees with inclusion of sets. -/
theorem le_def {K₁ K₂ : RightLeibnizSubalgebra R A} : K₁ ≤ K₂ ↔ (K₁ : Set A) ⊆ K₂ := Iff.rfl

@[simp] theorem toSubmodule_le_toSubmodule {K₁ K₂ : RightLeibnizSubalgebra R A} :
    K₁.toSubmodule ≤ K₂.toSubmodule ↔ K₁ ≤ K₂ := Iff.rfl

/-- Closure of a right Leibniz subalgebra under the bracket. -/
theorem lie_mem (K : RightLeibnizSubalgebra R A) {x y : A} (hx : x ∈ K) (hy : y ∈ K) :
    ⁅x, y⁆ ∈ K := K.lie_mem' hx hy

/-- Bottom right Leibniz subalgebra `{0}`. -/
instance instBot : Bot (RightLeibnizSubalgebra R A) where
  bot :=
    { toSubmodule := ⊥
      lie_mem' := fun hx _ ↦ by
        rw [(Submodule.mem_bot R).mp hx, RightLeibnizRing.zero_lie]; exact Submodule.zero_mem _ }

/-- Zero element `⊥` of `RightLeibnizSubalgebra R A`. -/
instance instZero : Zero (RightLeibnizSubalgebra R A) := ⟨⊥⟩

/-- `RightLeibnizSubalgebra R A` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (RightLeibnizSubalgebra R A) := ⟨⊥⟩

/-- Top right Leibniz subalgebra `A`. -/
instance instTop : Top (RightLeibnizSubalgebra R A) where
  top := { toSubmodule := ⊤, lie_mem' := fun _ _ ↦ Set.mem_univ _ }

/-- Binary infimum `K₁ ⊓ K₂` of right Leibniz subalgebras. -/
instance instMin : Min (RightLeibnizSubalgebra R A) where
  min K₁ K₂ :=
    { K₁.toSubmodule ⊓ K₂.toSubmodule with
      lie_mem' := fun hx hy ↦ ⟨K₁.lie_mem hx.1 hy.1, K₂.lie_mem hx.2 hy.2⟩ }

/-- Arbitrary infimum `sInf S` of a set of right Leibniz subalgebras. -/
instance instInfSet : InfSet (RightLeibnizSubalgebra R A) where
  sInf S :=
    { sInf (toSubmodule '' S) with
      lie_mem' := fun {x y} hx hy ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx hy ⊢
        exact fun K hK ↦ K.lie_mem (hx K hK) (hy K hK) }

@[simp] theorem bot_toSubmodule : (⊥ : RightLeibnizSubalgebra R A).toSubmodule = ⊥ := rfl

@[simp] theorem mem_bot {x : A} : x ∈ (⊥ : RightLeibnizSubalgebra R A) ↔ x = 0 :=
  Submodule.mem_bot R

@[simp] theorem top_toSubmodule : (⊤ : RightLeibnizSubalgebra R A).toSubmodule = ⊤ := rfl

@[simp] theorem mem_top (x : A) : x ∈ (⊤ : RightLeibnizSubalgebra R A) := trivial

@[simp] theorem inf_toSubmodule (K₁ K₂ : RightLeibnizSubalgebra R A) :
    (K₁ ⊓ K₂).toSubmodule = K₁.toSubmodule ⊓ K₂.toSubmodule := rfl

@[simp] theorem mem_inf {K₁ K₂ : RightLeibnizSubalgebra R A} {x : A} :
    x ∈ K₁ ⊓ K₂ ↔ x ∈ K₁ ∧ x ∈ K₂ := Iff.rfl

@[simp] theorem sInf_toSubmodule (S : Set (RightLeibnizSubalgebra R A)) :
    (sInf S).toSubmodule = sInf (toSubmodule '' S) := rfl

@[simp] theorem coe_sInf (S : Set (RightLeibnizSubalgebra R A)) :
    ((sInf S : RightLeibnizSubalgebra R A) : Set A) = ⋂ K ∈ S, (K : Set A) := by
  ext x; simp only [SetLike.mem_coe, ← mem_toSubmodule, sInf_toSubmodule, Submodule.mem_sInf,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Set.mem_iInter]

/-- Complete lattice instance on `RightLeibnizSubalgebra R A`. -/
instance instCompleteLattice : CompleteLattice (RightLeibnizSubalgebra R A) :=
  { completeLatticeOfInf _ fun S ↦ by
      have h : ∀ K K' : RightLeibnizSubalgebra R A, (K : Set A) ≤ K' ↔ K ≤ K' := fun _ _ ↦ Iff.rfl
      apply IsGLB.of_image @h; simp only [coe_sInf]; exact isGLB_biInf with
    bot := ⊥, bot_le := fun K _ hx ↦ by rw [mem_bot.mp hx]; exact zero_mem K
    top := ⊤, le_top := fun _ _ _ ↦ trivial
    inf := (· ⊓ ·), le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }

/-- Canonical inclusion homomorphism `K → A` of a right Leibniz subalgebra. -/
def incl (K : RightLeibnizSubalgebra R A) : RightLeibnizHom R ↥K A where
  toLinearMap := K.toSubmodule.subtype
  map_lie' _ _ := rfl

@[simp] theorem toLinearMap_incl (K : RightLeibnizSubalgebra R A) :
    (K.incl : ↥K →ₗ[R] A) = K.toSubmodule.subtype := rfl

@[simp, grind =] theorem incl_apply (K : RightLeibnizSubalgebra R A) (x : K) : K.incl x = x := rfl

@[simp] theorem coe_incl (K : RightLeibnizSubalgebra R A) : ⇑K.incl = ((↑) : K → A) := rfl

/-- The inclusion homomorphism `K.incl` is injective. -/
theorem incl_injective (K : RightLeibnizSubalgebra R A) : Function.Injective K.incl :=
  Subtype.coe_injective

/-- A right Leibniz subalgebra on which all diagonal brackets vanish is a Lie ring. -/
@[instance_reducible]
def toLieRingOfLieSelf (K : RightLeibnizSubalgebra R A) (h : ∀ x ∈ K, ⁅x, x⁆ = 0) :
    LieRing ↥K :=
  RightLeibnizRing.toLieRingOfLieSelf fun x ↦ Subtype.ext (h x.val x.property)

/-- A right Leibniz subalgebra on which all diagonal brackets vanish is a Lie `R`-algebra. -/
@[instance_reducible]
def toLieAlgebraOfLieSelf (K : RightLeibnizSubalgebra R A) (h : ∀ x ∈ K, ⁅x, x⁆ = 0) :
    @LieAlgebra R ↥K _ (K.toLieRingOfLieSelf h) :=
  RightLeibnizAlgebra.toLieAlgebraOfLieSelf fun x ↦ Subtype.ext (h x.val x.property)

end Basic

section Hom

variable {R : Type u} {A : Type v} {A₂ : Type w} [CommRing R]
variable [RightLeibnizRing A] [RightLeibnizAlgebra R A]
variable [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]

/-- Preimage of a right Leibniz subalgebra under a `RightLeibnizHom`. -/
def comap (f : RightLeibnizHom R A A₂) (K₂ : RightLeibnizSubalgebra R A₂) :
    RightLeibnizSubalgebra R A where
  toSubmodule := K₂.toSubmodule.comap f.toLinearMap
  lie_mem' {x y} hx hy := by
    change f ⁅x, y⁆ ∈ K₂; rw [f.map_lie]; exact K₂.lie_mem hx hy

@[simp] theorem mem_comap (f : RightLeibnizHom R A A₂) (K₂ : RightLeibnizSubalgebra R A₂)
    {x : A} : x ∈ K₂.comap f ↔ f x ∈ K₂ := Iff.rfl

@[simp] theorem comap_toSubmodule (f : RightLeibnizHom R A A₂) (K₂ : RightLeibnizSubalgebra R A₂) :
    (K₂.comap f).toSubmodule = K₂.toSubmodule.comap f.toLinearMap := rfl

/-- Forward image of a right Leibniz subalgebra under a `RightLeibnizHom`. -/
def map (f : RightLeibnizHom R A A₂) (K : RightLeibnizSubalgebra R A) :
    RightLeibnizSubalgebra R A₂ where
  toSubmodule := K.toSubmodule.map f.toLinearMap
  lie_mem' {x y} hx hy := by
    obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨⁅x', y'⁆, K.lie_mem hx' hy', f.map_lie x' y'⟩

@[simp] theorem mem_map (f : RightLeibnizHom R A A₂) (K : RightLeibnizSubalgebra R A) {x : A₂} :
    x ∈ K.map f ↔ ∃ y ∈ K, f y = x := Submodule.mem_map

@[simp] theorem map_toSubmodule (f : RightLeibnizHom R A A₂) (K : RightLeibnizSubalgebra R A) :
    (K.map f).toSubmodule = K.toSubmodule.map f.toLinearMap := rfl

/-- The range of the inclusion map `K.incl` equals `K.toSubmodule`. -/
theorem incl_range (K : RightLeibnizSubalgebra R A) :
    LinearMap.range (K.incl : ↥K →ₗ[R] A) = K.toSubmodule := K.toSubmodule.range_subtype

end Hom

end RightLeibnizSubalgebra

/-- A two-sided ideal of a right Leibniz `R`-algebra `A` is an `R`-submodule closed under left and
right multiplication by arbitrary ambient elements of `A`. -/
structure RightLeibnizIdeal (R : Type u) (A : Type v) [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] extends Submodule R A where
  /-- Closure under right multiplication: if `x ∈ I`, then `⁅x, y⁆ ∈ I`. -/
  lie_mem_left' : ∀ {x y : A}, x ∈ carrier → ⁅x, y⁆ ∈ carrier
  /-- Closure under left multiplication: if `y ∈ I`, then `⁅x, y⁆ ∈ I`. -/
  lie_mem_right' : ∀ {x y : A}, y ∈ carrier → ⁅x, y⁆ ∈ carrier

namespace RightLeibnizIdeal

section Basic

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- `SetLike` instance on `RightLeibnizIdeal`. -/
instance instSetLike : SetLike (RightLeibnizIdeal R A) A where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by
    rcases I₁ with ⟨⟨⟩⟩; rcases I₂ with ⟨⟨⟩⟩; congr; exact SetLike.coe_injective h

/-- Coercion from a right Leibniz ideal to its underlying `R`-submodule. -/
instance (priority := mid) instCoeOutSubmodule : CoeOut (RightLeibnizIdeal R A) (Submodule R A) :=
  ⟨RightLeibnizIdeal.toSubmodule⟩

/-- Forgetful map viewing a two-sided right Leibniz ideal as a right Leibniz subalgebra. -/
@[coe]
def toRightLeibnizSubalgebra (I : RightLeibnizIdeal R A) : RightLeibnizSubalgebra R A :=
  { I.toSubmodule with lie_mem' := fun hx _ ↦ I.lie_mem_left' hx }

/-- Coercion from a right Leibniz ideal to a right Leibniz subalgebra. -/
instance (priority := mid) instCoeOutSubalgebra :
    CoeOut (RightLeibnizIdeal R A) (RightLeibnizSubalgebra R A) := ⟨toRightLeibnizSubalgebra⟩

/-- `PartialOrder` instance on `RightLeibnizIdeal`. -/
instance instPartialOrder : PartialOrder (RightLeibnizIdeal R A) :=
  .ofSetLike (RightLeibnizIdeal R A)

/-- `AddSubgroupClass` instance on `RightLeibnizIdeal`. -/
instance instAddSubgroupClass : AddSubgroupClass (RightLeibnizIdeal R A) A where
  add_mem := Submodule.add_mem _
  zero_mem I := I.zero_mem'
  neg_mem {I} _ hx := show -_ ∈ I.toSubmodule from neg_mem hx

/-- `SMulMemClass` instance on `RightLeibnizIdeal`. -/
instance instSMulMemClass : SMulMemClass (RightLeibnizIdeal R A) R A where
  smul_mem {I} := SMulMemClass.smul_mem (s := I.toSubmodule)

/-- Every right Leibniz ideal is a right Leibniz ring under the restricted operations. -/
instance instRightLeibnizRing (I : RightLeibnizIdeal R A) : RightLeibnizRing ↥I where
  toAddCommGroup := inferInstanceAs (AddCommGroup ↥I)
  bracket x y := ⟨⁅x.val, y.val⁆, I.lie_mem_left' x.property⟩
  add_lie _ _ _ := Subtype.ext (RightLeibnizRing.add_lie _ _ _)
  lie_add _ _ _ := Subtype.ext (RightLeibnizRing.lie_add _ _ _)
  lie_leibniz _ _ _ := Subtype.ext (RightLeibnizRing.lie_leibniz _ _ _)

/-- Every right Leibniz ideal is a right Leibniz `R`-algebra under the restricted operations. -/
instance instRightLeibnizAlgebra (I : RightLeibnizIdeal R A) : RightLeibnizAlgebra R ↥I where
  toModule := inferInstanceAs (Module R ↥I)
  smul_lie _ _ _ := Subtype.ext (RightLeibnizAlgebra.smul_lie _ _ _)
  lie_smul _ _ _ := Subtype.ext (RightLeibnizAlgebra.lie_smul _ _ _)

@[simp, norm_cast] theorem coe_bracket (I : RightLeibnizIdeal R A) (x y : I) :
    ((⁅x, y⁆ : I) : A) = ⁅(x : A), (y : A)⁆ := rfl

@[simp] theorem mem_toSubmodule (I : RightLeibnizIdeal R A) {x : A} :
    x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

@[simp] theorem mem_toRightLeibnizSubalgebra (I : RightLeibnizIdeal R A) {x : A} :
    x ∈ I.toRightLeibnizSubalgebra ↔ x ∈ I := Iff.rfl

@[simp] theorem toRightLeibnizSubalgebra_toSubmodule (I : RightLeibnizIdeal R A) :
    I.toRightLeibnizSubalgebra.toSubmodule = I.toSubmodule := rfl

@[simp] theorem mem_mk_iff (p : Submodule R A) (hl hr) {x : A} :
    x ∈ (⟨p, hl, hr⟩ : RightLeibnizIdeal R A) ↔ x ∈ p := Iff.rfl

@[simp] theorem toSubmodule_mk (p : Submodule R A) (hl hr) :
    (⟨p, hl, hr⟩ : RightLeibnizIdeal R A).toSubmodule = p := rfl

@[ext] theorem ext {I₁ I₂ : RightLeibnizIdeal R A} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- Injectivity of `toSubmodule` on `RightLeibnizIdeal`. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : RightLeibnizIdeal R A → Submodule R A) :=
  fun _ _ h ↦ by ext x; rw [← mem_toSubmodule, ← mem_toSubmodule, h]

@[simp] theorem toSubmodule_inj {I₁ I₂ : RightLeibnizIdeal R A} :
    I₁.toSubmodule = I₂.toSubmodule ↔ I₁ = I₂ := toSubmodule_injective.eq_iff

/-- Ordering on right Leibniz ideals agrees with inclusion of sets. -/
theorem le_def {I₁ I₂ : RightLeibnizIdeal R A} : I₁ ≤ I₂ ↔ (I₁ : Set A) ⊆ I₂ := Iff.rfl

@[simp] theorem toSubmodule_le_toSubmodule {I₁ I₂ : RightLeibnizIdeal R A} :
    I₁.toSubmodule ≤ I₂.toSubmodule ↔ I₁ ≤ I₂ := Iff.rfl

/-- Left ideal closure: if `x ∈ I`, then `⁅x, y⁆ ∈ I`. -/
theorem lie_mem_left (I : RightLeibnizIdeal R A) {x y : A} (hx : x ∈ I) : ⁅x, y⁆ ∈ I :=
  I.lie_mem_left' hx

/-- Right ideal closure: if `y ∈ I`, then `⁅x, y⁆ ∈ I`. -/
theorem lie_mem_right (I : RightLeibnizIdeal R A) {x y : A} (hy : y ∈ I) : ⁅x, y⁆ ∈ I :=
  I.lie_mem_right' hy

/-- Subalgebra closure for a right Leibniz ideal. -/
theorem lie_mem (I : RightLeibnizIdeal R A) {x y : A} (hx : x ∈ I) (_ : y ∈ I) : ⁅x, y⁆ ∈ I :=
  I.lie_mem_left' hx

/-- Bottom right Leibniz ideal `{0}`. -/
instance instBot : Bot (RightLeibnizIdeal R A) where
  bot :=
    { toSubmodule := ⊥
      lie_mem_left' := fun {x y} hx ↦ by
        rw [(Submodule.mem_bot R).mp hx, RightLeibnizRing.zero_lie]; exact Submodule.zero_mem _
      lie_mem_right' := fun {x y} hy ↦ by
        rw [(Submodule.mem_bot R).mp hy, RightLeibnizRing.lie_zero]; exact Submodule.zero_mem _ }

/-- Zero element `⊥` of `RightLeibnizIdeal R A`. -/
instance instZero : Zero (RightLeibnizIdeal R A) := ⟨⊥⟩

/-- `RightLeibnizIdeal R A` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (RightLeibnizIdeal R A) := ⟨⊥⟩

/-- Top right Leibniz ideal `A`. -/
instance instTop : Top (RightLeibnizIdeal R A) where
  top := { toSubmodule := ⊤, lie_mem_left' := fun _ ↦ Set.mem_univ _,
           lie_mem_right' := fun _ ↦ Set.mem_univ _ }

/-- Binary infimum `I ⊓ J` of right Leibniz ideals. -/
instance instMin : Min (RightLeibnizIdeal R A) where
  min I J :=
    { toSubmodule := I.toSubmodule ⊓ J.toSubmodule
      lie_mem_left' := fun hx ↦ ⟨I.lie_mem_left hx.1, J.lie_mem_left hx.2⟩
      lie_mem_right' := fun hy ↦ ⟨I.lie_mem_right hy.1, J.lie_mem_right hy.2⟩ }

/-- Binary supremum `I ⊔ J` of right Leibniz ideals. -/
instance instMax : Max (RightLeibnizIdeal R A) where
  max I J :=
    { toSubmodule := I.toSubmodule ⊔ J.toSubmodule
      lie_mem_left' := fun {x y} hx ↦ by
        change x ∈ I.toSubmodule ⊔ J.toSubmodule at hx
        change ⁅x, y⁆ ∈ I.toSubmodule ⊔ J.toSubmodule
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        rw [RightLeibnizRing.add_lie]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I.lie_mem_left ha))
          (Submodule.mem_sup_right (J.lie_mem_left hb))
      lie_mem_right' := fun {x y} hy ↦ by
        change y ∈ I.toSubmodule ⊔ J.toSubmodule at hy
        change ⁅x, y⁆ ∈ I.toSubmodule ⊔ J.toSubmodule
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
        rw [RightLeibnizRing.lie_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I.lie_mem_right ha))
          (Submodule.mem_sup_right (J.lie_mem_right hb)) }

/-- Arbitrary infimum `sInf S` of right Leibniz ideals. -/
instance instInfSet : InfSet (RightLeibnizIdeal R A) where
  sInf S :=
    { toSubmodule := sInf (toSubmodule '' S)
      lie_mem_left' := fun {x y} hx ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx ⊢
        exact fun I hI ↦ I.lie_mem_left (hx I hI)
      lie_mem_right' := fun {x y} hy ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hy ⊢
        exact fun I hI ↦ I.lie_mem_right (hy I hI) }

/-- Any additive self-map `f : A → A` preserving every ideal in `S` preserves the submodule
supremum `sSup (toSubmodule '' S)`. -/
theorem apply_mem_sSup_of_mem (S : Set (RightLeibnizIdeal R A)) {x : A}
    (hx : x ∈ sSup (toSubmodule '' S)) (f : A → A)
    (hf0 : f 0 = 0) (hfadd : ∀ a b, f (a + b) = f a + f b)
    (hmem : ∀ I ∈ S, ∀ a ∈ I, f a ∈ I) : f x ∈ sSup (toSubmodule '' S) := by
  obtain ⟨s, hs, hxs⟩ := Submodule.mem_sSup_iff_exists_finset.mp hx; clear hx
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have hx0 : x = 0 := by simpa using hxs
    rw [hx0, hf0]; exact Submodule.zero_mem _
  | insert q t _ ih =>
    rw [Finset.iSup_insert] at hxs
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hxs
    rw [hfadd]
    refine Submodule.add_mem _ ?_ (ih (Set.Subset.trans (by simp) hs) hb)
    obtain ⟨I, hI, rfl⟩ : ∃ I ∈ S, I.toSubmodule = q := hs (Finset.mem_insert_self q t)
    exact (le_sSup (Set.mem_image_of_mem toSubmodule hI) : I.toSubmodule ≤ _) (hmem I hI a ha)

/-- Arbitrary supremum `sSup S` of right Leibniz ideals. -/
instance instSupSet : SupSet (RightLeibnizIdeal R A) where
  sSup S :=
    { toSubmodule := sSup (toSubmodule '' S)
      lie_mem_left' := fun {_ y} hx ↦
        apply_mem_sSup_of_mem S hx (fun a ↦ ⁅a, y⁆) (RightLeibnizRing.zero_lie y)
          (fun a b ↦ RightLeibnizRing.add_lie a b y) (fun I _ _ ha ↦ I.lie_mem_left ha)
      lie_mem_right' := fun {x _} hy ↦
        apply_mem_sSup_of_mem S hy (fun b ↦ ⁅x, b⁆) (RightLeibnizRing.lie_zero x)
          (fun a b ↦ RightLeibnizRing.lie_add x a b) (fun I _ _ ha ↦ I.lie_mem_right ha) }

@[simp] theorem bot_toSubmodule : (⊥ : RightLeibnizIdeal R A).toSubmodule = ⊥ := rfl

@[simp] theorem mem_bot {x : A} : x ∈ (⊥ : RightLeibnizIdeal R A) ↔ x = 0 := Submodule.mem_bot R

@[simp] theorem top_toSubmodule : (⊤ : RightLeibnizIdeal R A).toSubmodule = ⊤ := rfl

@[simp] theorem mem_top (x : A) : x ∈ (⊤ : RightLeibnizIdeal R A) := trivial

@[simp] theorem inf_toSubmodule (I J : RightLeibnizIdeal R A) :
    (I ⊓ J).toSubmodule = I.toSubmodule ⊓ J.toSubmodule := rfl

@[simp] theorem mem_inf {I J : RightLeibnizIdeal R A} {x : A} :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp] theorem sup_toSubmodule (I J : RightLeibnizIdeal R A) :
    (I ⊔ J).toSubmodule = I.toSubmodule ⊔ J.toSubmodule := rfl

theorem mem_sup {I J : RightLeibnizIdeal R A} {x : A} :
    x ∈ I ⊔ J ↔ ∃ y ∈ I, ∃ z ∈ J, y + z = x := Submodule.mem_sup

@[simp] theorem sInf_toSubmodule (S : Set (RightLeibnizIdeal R A)) :
    (sInf S).toSubmodule = sInf (toSubmodule '' S) := rfl

@[simp] theorem sSup_toSubmodule (S : Set (RightLeibnizIdeal R A)) :
    (sSup S).toSubmodule = sSup (toSubmodule '' S) := rfl

/-- Full complete lattice instance on `RightLeibnizIdeal R A`. -/
instance instCompleteLattice : CompleteLattice (RightLeibnizIdeal R A) :=
  toSubmodule_injective.completeLattice toSubmodule .rfl .rfl sup_toSubmodule inf_toSubmodule
    (fun S ↦ by rw [sSup_toSubmodule, sSup_image])
    (fun S ↦ by rw [sInf_toSubmodule, sInf_image]) rfl rfl

@[simp] theorem iInf_toSubmodule {ι : Sort*} (p : ι → RightLeibnizIdeal R A) :
    (⨅ i, p i).toSubmodule = ⨅ i, (p i).toSubmodule := by rw [iInf, sInf_toSubmodule]; ext; simp

@[simp] theorem iSup_toSubmodule {ι : Sort*} (p : ι → RightLeibnizIdeal R A) :
    (⨆ i, p i).toSubmodule = ⨆ i, (p i).toSubmodule := by
  rw [iSup, sSup_toSubmodule]; ext; simp [Submodule.mem_sSup, Submodule.mem_iSup]

/-- Canonical inclusion homomorphism `I → A` of a right Leibniz ideal. -/
def incl (I : RightLeibnizIdeal R A) : RightLeibnizHom R ↥I A where
  toLinearMap := I.toSubmodule.subtype
  map_lie' _ _ := rfl

@[simp] theorem toLinearMap_incl (I : RightLeibnizIdeal R A) :
    (I.incl : ↥I →ₗ[R] A) = I.toSubmodule.subtype := rfl

@[simp, grind =] theorem incl_apply (I : RightLeibnizIdeal R A) (x : I) : I.incl x = x := rfl

@[simp] theorem coe_incl (I : RightLeibnizIdeal R A) : ⇑I.incl = ((↑) : I → A) := rfl

/-- The inclusion homomorphism `I.incl` is injective. -/
theorem incl_injective (I : RightLeibnizIdeal R A) : Function.Injective I.incl :=
  Subtype.coe_injective

variable (R A) in
/-- Smallest right Leibniz ideal of `A` containing a subset `s`. -/
def idealSpan (s : Set A) : RightLeibnizIdeal R A :=
  sInf {I : RightLeibnizIdeal R A | s ⊆ I}

/-- A subset `s` is contained in `idealSpan R A s`. -/
theorem subset_idealSpan {s : Set A} : s ⊆ idealSpan R A s := fun _ hx ↦ by
  rw [idealSpan, SetLike.mem_coe, ← mem_toSubmodule, sInf_toSubmodule, Submodule.mem_sInf]
  rintro _ ⟨I, hI, rfl⟩; exact hI hx

/-- `idealSpan R A s ≤ I` if and only if `s ⊆ I`. -/
theorem idealSpan_le {s : Set A} {I : RightLeibnizIdeal R A} : idealSpan R A s ≤ I ↔ s ⊆ I :=
  ⟨fun h ↦ Set.Subset.trans subset_idealSpan h, fun h ↦ by
    rw [idealSpan]; exact sInf_le (s := {J : RightLeibnizIdeal R A | s ⊆ J}) h⟩

end Basic

section Hom

variable {R : Type u} {A : Type v} {A₂ : Type w} [CommRing R]
variable [RightLeibnizRing A] [RightLeibnizAlgebra R A]
variable [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]

/-- Preimage of a right Leibniz ideal under a `RightLeibnizHom`. -/
def comap (f : RightLeibnizHom R A A₂) (J : RightLeibnizIdeal R A₂) : RightLeibnizIdeal R A where
  toSubmodule := J.toSubmodule.comap f.toLinearMap
  lie_mem_left' {x y} hx := by change f ⁅x, y⁆ ∈ J; rw [f.map_lie]; exact J.lie_mem_left hx
  lie_mem_right' {x y} hy := by change f ⁅x, y⁆ ∈ J; rw [f.map_lie]; exact J.lie_mem_right hy

@[simp] theorem mem_comap (f : RightLeibnizHom R A A₂) (J : RightLeibnizIdeal R A₂) {x : A} :
    x ∈ J.comap f ↔ f x ∈ J := Iff.rfl

@[simp] theorem comap_toSubmodule (f : RightLeibnizHom R A A₂) (J : RightLeibnizIdeal R A₂) :
    (J.comap f).toSubmodule = J.toSubmodule.comap f.toLinearMap := rfl

/-- Pushforward ideal generated by the image of `I` under `f : RightLeibnizHom R A A₂`. -/
def map (f : RightLeibnizHom R A A₂) (I : RightLeibnizIdeal R A) : RightLeibnizIdeal R A₂ :=
  idealSpan R A₂ (f '' I)

/-- Galois connection between `RightLeibnizIdeal.map f` and `RightLeibnizIdeal.comap f`. -/
theorem map_le_iff_le_comap {f : RightLeibnizHom R A A₂} {I : RightLeibnizIdeal R A}
    {J : RightLeibnizIdeal R A₂} : I.map f ≤ J ↔ I ≤ J.comap f := by
  rw [map, idealSpan_le, Set.image_subset_iff]; rfl

/-- Every element `f x` with `x ∈ I` lies in `I.map f`. -/
theorem mem_map (f : RightLeibnizHom R A A₂) {I : RightLeibnizIdeal R A} {x : A} (hx : x ∈ I) :
    f x ∈ I.map f := subset_idealSpan ⟨x, hx, rfl⟩

/-- When `f` is surjective, the underlying submodule of `I.map f` is `I.toSubmodule.map f`. -/
theorem map_toSubmodule_of_surjective {f : RightLeibnizHom R A A₂} (hf : Function.Surjective f)
    (I : RightLeibnizIdeal R A) : (I.map f).toSubmodule = I.toSubmodule.map f.toLinearMap := by
  let J : RightLeibnizIdeal R A₂ :=
    { toSubmodule := I.toSubmodule.map f.toLinearMap
      lie_mem_left' := fun {x y} hx ↦ by
        obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', rfl⟩ := hf y
        exact ⟨⁅x', y'⁆, I.lie_mem_left hx', f.map_lie x' y'⟩
      lie_mem_right' := fun {x y} hy ↦ by
        obtain ⟨y', hy', rfl⟩ := hy; obtain ⟨x', rfl⟩ := hf x
        exact ⟨⁅x', y'⁆, I.lie_mem_right hy', f.map_lie x' y'⟩ }
  refine le_antisymm (idealSpan_le (I := J) |>.mpr fun _ ⟨x, hx, hfx⟩ ↦ ⟨x, hx, hfx⟩) ?_
  rintro _ ⟨x, hx, rfl⟩; exact mem_map f hx

/-- Membership in `I.map f` when `f` is surjective. -/
theorem mem_map_of_surjective {f : RightLeibnizHom R A A₂} (hf : Function.Surjective f)
    {I : RightLeibnizIdeal R A} {y : A₂} : y ∈ I.map f ↔ ∃ x ∈ I, f x = y := by
  rw [← mem_toSubmodule, map_toSubmodule_of_surjective hf I, Submodule.mem_map]; rfl

end Hom

end RightLeibnizIdeal

namespace RightLeibnizHom

variable {R : Type u} {A : Type v} {A₂ : Type w} [CommRing R]
variable [RightLeibnizRing A] [RightLeibnizAlgebra R A]
variable [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]

/-- The kernel of a right Leibniz algebra homomorphism as a two-sided ideal of the domain. -/
def ker (f : RightLeibnizHom R A A₂) : RightLeibnizIdeal R A := RightLeibnizIdeal.comap f ⊥

@[simp] theorem ker_toSubmodule (f : RightLeibnizHom R A A₂) :
    f.ker.toSubmodule = LinearMap.ker f.toLinearMap := by simp [ker]

@[simp, grind =] theorem mem_ker (f : RightLeibnizHom R A A₂) {x : A} : x ∈ f.ker ↔ f x = 0 := by
  rw [← RightLeibnizIdeal.mem_toSubmodule, ker_toSubmodule, LinearMap.mem_ker]; rfl

/-- `f.ker = ⊥` if and only if `f` is injective. -/
theorem ker_eq_bot (f : RightLeibnizHom R A A₂) : f.ker = ⊥ ↔ Function.Injective f := by
  rw [← RightLeibnizIdeal.toSubmodule_inj, ker_toSubmodule, RightLeibnizIdeal.bot_toSubmodule,
    LinearMap.ker_eq_bot, RightLeibnizHom.coe_toLinearMap]

end RightLeibnizHom

namespace RightLeibnizIdeal

section QuotientInst

variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- Quotient of a right Leibniz algebra by a two-sided ideal. -/
instance instHasQuotient : HasQuotient A (RightLeibnizIdeal R A) := ⟨fun I ↦ A ⧸ I.toSubmodule⟩

namespace Quotient

variable (I : RightLeibnizIdeal R A)

/-- Additive commutative group structure on `A ⧸ I`. -/
instance addCommGroup : AddCommGroup (A ⧸ I) := Submodule.Quotient.addCommGroup I.toSubmodule

/-- `R`-module structure on `A ⧸ I`. -/
instance module : Module R (A ⧸ I) := Submodule.Quotient.module I.toSubmodule

/-- `A ⧸ I` is inhabited by `0`. -/
instance inhabited : Inhabited (A ⧸ I) := ⟨0⟩

/-- Module finiteness descends to quotients by two-sided ideals. -/
instance moduleFinite [Module.Finite R A] : Module.Finite R (A ⧸ I) :=
  inferInstanceAs (Module.Finite R (A ⧸ I.toSubmodule))

/-- Canonical quotient map `A → A ⧸ I`. -/
def mk {I : RightLeibnizIdeal R A} (x : A) : A ⧸ I := Submodule.Quotient.mk x

/-- Bracket operation on the quotient `A ⧸ I`. -/
instance bracket : Bracket (A ⧸ I) (A ⧸ I) where
  bracket x y :=
    Quotient.liftOn₂' x y (fun a b ↦ (mk ⁅a, b⁆ : A ⧸ I)) fun x₁ x₂ y₁ y₂ h₁ h₂ ↦ by
      apply (Submodule.Quotient.eq I.toSubmodule).mpr
      rw [Submodule.quotientRel_def] at h₁ h₂
      have hdiff : ⁅x₁, x₂⁆ - ⁅y₁, y₂⁆ = ⁅x₁, x₂ - y₂⁆ + ⁅x₁ - y₁, y₂⁆ := by
        simp only [RightLeibnizRing.lie_sub, RightLeibnizRing.sub_lie]; abel
      rw [hdiff]; exact Submodule.add_mem _ (I.lie_mem_right h₂) (I.lie_mem_left h₁)

@[simp] theorem mk_bracket {I : RightLeibnizIdeal R A} (x y : A) :
    (mk ⁅x, y⁆ : A ⧸ I) = ⁅(mk x : A ⧸ I), (mk y : A ⧸ I)⁆ := rfl

@[simp] theorem mk_add {I : RightLeibnizIdeal R A} (x y : A) :
    (mk (x + y) : A ⧸ I) = mk x + mk y := rfl

@[simp] theorem mk_smul {I : RightLeibnizIdeal R A} (r : R) (x : A) :
    (mk (r • x) : A ⧸ I) = r • mk x := rfl

/-- `RightLeibnizRing` instance on `A ⧸ I`. -/
instance rightLeibnizRing : RightLeibnizRing (A ⧸ I) where
  toAddCommGroup := addCommGroup I
  add_lie x y z := by
    induction x, y, z using Quotient.inductionOn₃ with | _ a b c =>
    have hm (u : A) : Quotient.mk'' u = (mk u : A ⧸ I) := rfl
    simp only [hm, ← mk_bracket]; exact congrArg mk (RightLeibnizRing.add_lie a b c)
  lie_add x y z := by
    induction x, y, z using Quotient.inductionOn₃ with | _ a b c =>
    have hm (u : A) : Quotient.mk'' u = (mk u : A ⧸ I) := rfl
    simp only [hm, ← mk_bracket]; exact congrArg mk (RightLeibnizRing.lie_add a b c)
  lie_leibniz x y z := by
    induction x, y, z using Quotient.inductionOn₃ with | _ a b c =>
    have hm (u : A) : Quotient.mk'' u = (mk u : A ⧸ I) := rfl
    simp only [hm, ← mk_bracket]
    exact congrArg mk (RightLeibnizRing.lie_leibniz a b c)

/-- `RightLeibnizAlgebra R` instance on `A ⧸ I`. -/
instance rightLeibnizAlgebra : RightLeibnizAlgebra R (A ⧸ I) where
  toModule := module I
  smul_lie r x y := by
    induction x, y using Quotient.inductionOn₂ with | _ a b =>
    have hm (u : A) : Quotient.mk'' u = (mk u : A ⧸ I) := rfl
    simp only [hm, ← mk_bracket]; exact congrArg mk (RightLeibnizAlgebra.smul_lie r a b)
  lie_smul r x y := by
    induction x, y using Quotient.inductionOn₂ with | _ a b =>
    have hm (u : A) : Quotient.mk'' u = (mk u : A ⧸ I) := rfl
    simp only [hm, ← mk_bracket]; exact congrArg mk (RightLeibnizAlgebra.lie_smul r a b)

@[simp, grind =] theorem mk_eq_zero {I : RightLeibnizIdeal R A} {x : A} :
    (mk x : A ⧸ I) = 0 ↔ x ∈ I :=
  Submodule.Quotient.mk_eq_zero I.toSubmodule

end Quotient

/-- Canonical quotient homomorphism `A → A ⧸ I` of right Leibniz `R`-algebras. -/
def mkQ (I : RightLeibnizIdeal R A) : RightLeibnizHom R A (A ⧸ I) where
  toLinearMap := I.toSubmodule.mkQ
  map_lie' _ _ := rfl

@[simp] theorem toLinearMap_mkQ (I : RightLeibnizIdeal R A) :
    (I.mkQ : A →ₗ[R] A ⧸ I) = I.toSubmodule.mkQ := rfl

/-- Evaluating `I.mkQ` at `x` yields the quotient coset `Quotient.mk x`. -/
theorem mkQ_apply (I : RightLeibnizIdeal R A) (x : A) :
    I.mkQ x = (Quotient.mk x : A ⧸ I) := rfl

/-- The quotient homomorphism `I.mkQ` is surjective. -/
theorem mkQ_surjective (I : RightLeibnizIdeal R A) : Function.Surjective I.mkQ :=
  Submodule.Quotient.mk_surjective I.toSubmodule

@[simp] theorem mkQ_eq_zero_iff (I : RightLeibnizIdeal R A) {x : A} : I.mkQ x = 0 ↔ x ∈ I := by
  rw [mkQ_apply, Quotient.mk_eq_zero]

@[simp] theorem ker_mkQ (I : RightLeibnizIdeal R A) : I.mkQ.ker = I := by ext x; simp

/-- Universal lift of a `RightLeibnizHom` vanishing on `I` to the quotient `A ⧸ I`. -/
def liftQ {A₂ : Type w} [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]
    (I : RightLeibnizIdeal R A) (f : RightLeibnizHom R A A₂) (h : I ≤ f.ker) :
    RightLeibnizHom R (A ⧸ I) A₂ where
  toLinearMap := I.toSubmodule.liftQ f.toLinearMap (by rwa [← RightLeibnizHom.ker_toSubmodule])
  map_lie' x y := by
    induction x, y using Quotient.inductionOn₂ with | _ a b =>
    change f ⁅a, b⁆ = ⁅f a, f b⁆; exact f.map_lie a b

@[simp, grind =] theorem liftQ_apply {A₂ : Type w} [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]
    (I : RightLeibnizIdeal R A) (f : RightLeibnizHom R A A₂) (h : I ≤ f.ker) (x : A) :
    I.liftQ f h (I.mkQ x) = f x := rfl

@[simp] theorem liftQ_mkQ {A₂ : Type w} [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]
    (I : RightLeibnizIdeal R A) (f : RightLeibnizHom R A A₂) (h : I ≤ f.ker) :
    (I.liftQ f h).comp I.mkQ = f := by ext; rfl

/-- Uniqueness characterization of `I.liftQ f h`. -/
theorem eq_liftQ {A₂ : Type w} [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]
    (I : RightLeibnizIdeal R A) (f : RightLeibnizHom R A A₂) (h : I ≤ f.ker)
    (g : RightLeibnizHom R (A ⧸ I) A₂) : g = I.liftQ f h ↔ g.comp I.mkQ = f := by
  refine ⟨fun hg ↦ hg ▸ liftQ_mkQ I f h, fun hg ↦ ?_⟩
  ext q; induction q using Submodule.Quotient.induction_on with | _ x =>
  change g (I.mkQ x) = I.liftQ f h (I.mkQ x); rw [liftQ_apply, ← RightLeibnizHom.comp_apply, hg]

/-- Induced homomorphism between quotients `A ⧸ I → A₂ ⧸ J` along `f` with `I ≤ J.comap f`. -/
def mapQ {A₂ : Type w} [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]
    (I : RightLeibnizIdeal R A) (J : RightLeibnizIdeal R A₂) (f : RightLeibnizHom R A A₂)
    (h : I ≤ J.comap f) : RightLeibnizHom R (A ⧸ I) (A₂ ⧸ J) :=
  I.liftQ (J.mkQ.comp f) fun x hx ↦ by
    rw [RightLeibnizHom.mem_ker, RightLeibnizHom.comp_apply, mkQ_eq_zero_iff]; exact h hx

@[simp, grind =] theorem mapQ_apply {A₂ : Type w} [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]
    (I : RightLeibnizIdeal R A) (J : RightLeibnizIdeal R A₂) (f : RightLeibnizHom R A A₂)
    (h : I ≤ J.comap f) (x : A) : I.mapQ J f h (I.mkQ x) = J.mkQ (f x) := rfl

/-- Compatibility of `mapQ` with quotient projections. -/
theorem mapQ_mkQ {A₂ : Type w} [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂]
    (I : RightLeibnizIdeal R A) (J : RightLeibnizIdeal R A₂) (f : RightLeibnizHom R A A₂)
    (h : I ≤ J.comap f) : (I.mapQ J f h).comp I.mkQ = J.mkQ.comp f := by ext; rfl

end QuotientInst

end RightLeibnizIdeal
