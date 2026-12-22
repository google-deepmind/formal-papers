module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# Locality Sets, Locality Modules, and Locality Algebras

Universe-polymorphic formalization of locality sets, polar subsets, locality additive commutative
monoids and modules, basis-induced locality modules, polarity-preserving linear maps, locality
tensor submodules, locality algebras, locality algebra homomorphisms and equivalences, locality
derivations, locality multi-differential algebras, and `ℕ`-graded locality algebras under standard
Lean axioms (Clavier, Guo, Paycha, and Zhang, *Eur. J. Math.* **5**, 2019, 356–394).

## Main declarations

* `Locality.LocalitySet`, `Locality.polar`, `Locality.fullLocalitySet`: symmetric binary locality
  relations `IsLocal x y` and polar subsets `U^⊤ = {x | ∀ u ∈ U, IsLocal x u}`.
* `Locality.LocalityAddCommMonoid`, `Locality.LocalityModule`, `Locality.polarSubmodule`,
  `Locality.fullLocalityModule`, `Locality.basisLocalityModule`, `Locality.PreservesPolar`:
  additive commutative monoids and modules whose polars are submodules, together with
  polarity-preserving linear endomorphisms.
* `Locality.localTensor`, `Locality.polarLocalTensor`, `Locality.submoduleLocalTensor`,
  `Locality.localTripleTensor`: tensor submodules spanned by pairwise local pure tensors.
* `Locality.LocalityAlgebra`, `Locality.LocalityCommAlgebra`, `Locality.ofInjective`,
  `Locality.fullLocalityAlgebra`, `Locality.fullLocalityCommAlgebra`, `Locality.ofField`:
  unital associative and commutative partial multiplication on local pairs and canonical
  constructions from injective algebra embeddings and vector-space complements.
* `Locality.LocalityAlgHom`, `Locality.LocalityAlgEquiv`, `Locality.IsLocalityDerivation`,
  `Locality.LocalityMultiDiffModule`, `Locality.LocalityMultiDiffAlgebra`,
  `Locality.LocalityGradedModule`, `Locality.LocalityGradedAlgebra`: structure-preserving
  morphisms, locality derivations, commuting derivation families, and internal `ℕ`-gradings.
* `Locality.finThreeRat_nonFull_localityModule_witness`,
  `Locality.disjointCoordLocalityCommAlgebra`,
  `Locality.disjointCoord_nonFull_localityCommAlgebra_witness`: genuinely non-full locality
  module and commutative locality algebra witnesses.

## References

* Li Guo, Wenchuan Hu, Hongyu Xiang, Bin Zhang, *Hopf algebras for the shuffle algebra and
  fractions from multiple zeta values*, arXiv:2401.01372 (2024) (source licensed under CC0 1.0).
-/

public section

namespace Locality

open scoped TensorProduct

/-! ### 1. Locality sets and polar subsets -/

/-- A carrier `X` equipped with a symmetric binary locality relation `IsLocal`. -/
class LocalitySet (X : Type*) where
  /-- The symmetric binary locality relation `x ⊤ y`. -/
  IsLocal : X → X → Prop
  /-- Symmetry of `IsLocal`. -/
  isLocal_symm : ∀ {x y : X}, IsLocal x y → IsLocal y x

export LocalitySet (IsLocal isLocal_symm)

/-- Dot-notation symmetry for `IsLocal`. -/
theorem LocalitySet.IsLocal.symm {X : Type*} [LocalitySet X] {x y : X} (h : IsLocal x y) :
    IsLocal y x := isLocal_symm h

/-- Symmetry equivalence for `IsLocal`. -/
theorem isLocal_comm {X : Type*} [LocalitySet X] (x y : X) : IsLocal x y ↔ IsLocal y x :=
  ⟨isLocal_symm, isLocal_symm⟩

/-- Polar subset `U^⊤ = {x | ∀ u ∈ U, IsLocal x u}` of `U ⊆ X`. -/
@[expose]
def polar {X : Type*} [LocalitySet X] (U : Set X) : Set X := {x | ∀ u ∈ U, IsLocal x u}

/-- Unapplied definition of `polar`. -/
theorem polar_def {X : Type*} [LocalitySet X] (U : Set X) :
    polar U = {x | ∀ u ∈ U, IsLocal x u} := rfl

/-- Pointwise membership characterization of `polar U`. -/
@[grind =]
theorem mem_polar_iff {X : Type*} [LocalitySet X] {U : Set X} {x : X} :
    x ∈ polar U ↔ ∀ u ∈ U, IsLocal x u := Iff.rfl

/-- Membership characterization of `polar {y}`. -/
@[simp, grind =]
theorem mem_polar_singleton_iff {X : Type*} [LocalitySet X] {x y : X} :
    x ∈ polar ({y} : Set X) ↔ IsLocal x y := by
  change (∀ u ∈ ({y} : Set X), IsLocal x u) ↔ IsLocal x y; simp

/-- Turn `IsLocal x y` into `x ∈ polar {y}`. -/
theorem LocalitySet.IsLocal.mem_polar_singleton {X : Type*} [LocalitySet X] {x y : X}
    (h : IsLocal x y) : x ∈ polar ({y} : Set X) := mem_polar_singleton_iff.mpr h

/-- The polar of `∅` is `Set.univ`. -/
@[simp]
theorem polar_empty {X : Type*} [LocalitySet X] : polar (∅ : Set X) = Set.univ :=
  Set.eq_univ_of_forall fun _ _ h ↦ h.elim

/-- Passing to polar subsets is antitone. -/
theorem polar_antitone {X : Type*} [LocalitySet X] : Antitone (polar : Set X → Set X) :=
  fun _ _ hUV _ hx u hu ↦ hx u (hUV hu)

/-- Every subset is contained in its double polar `U ⊆ (U^⊤)^⊤`. -/
theorem subset_polar_polar {X : Type*} [LocalitySet X] (U : Set X) : U ⊆ polar (polar U) :=
  fun _ hu _ hx ↦ isLocal_symm (hx _ hu)

/-- Triple polar equals polar: `((U^⊤)^⊤)^⊤ = U^⊤`. -/
@[simp]
theorem polar_polar_polar {X : Type*} [LocalitySet X] (U : Set X) :
    polar (polar (polar U)) = polar U :=
  le_antisymm (polar_antitone (subset_polar_polar U)) (subset_polar_polar (polar U))

/-- Polar of a union is the intersection of the polars. -/
theorem polar_union {X : Type*} [LocalitySet X] (U V : Set X) :
    polar (U ∪ V) = polar U ∩ polar V := by
  ext x; simp only [mem_polar_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun u hu ↦ h u (Or.inl hu), fun v hv ↦ h v (Or.inr hv)⟩,
    fun ⟨hU, hV⟩ u hu ↦ hu.elim (hU u) (hV u)⟩

/-- Full locality relation on `X` in which every pair is local. -/
@[expose, instance_reducible]
def fullLocalitySet (X : Type*) : LocalitySet X where
  IsLocal _ _ := True
  isLocal_symm _ := trivial

/-- In `fullLocalitySet X`, every pair is local. -/
@[simp, grind =]
theorem fullLocalitySet_isLocal_iff (X : Type*) (x y : X) :
    @IsLocal X (fullLocalitySet X) x y ↔ True := Iff.rfl

/-! ### 2. Locality additive monoids, modules, and polarity-preserving maps -/

/-- Additive commutative monoid whose polars contain `0` and are closed under `+`. -/
class LocalityAddCommMonoid (V : Type*) [AddCommMonoid V] extends LocalitySet V where
  /-- `0` lies in every polar subset. -/
  zero_mem_polar : ∀ (U : Set V), (0 : V) ∈ polar U
  /-- Polar subsets are closed under addition. -/
  add_mem_polar : ∀ {U : Set V} {x y : V}, x ∈ polar U → y ∈ polar U → x + y ∈ polar U

/-- Locality `R`-module: a locality additive monoid whose polars are closed under `•`. -/
class LocalityModule (R : Type*) (V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]
    extends LocalityAddCommMonoid V where
  /-- Polar subsets are closed under scalar multiplication. -/
  smul_mem_polar : ∀ (r : R) {U : Set V} {x : V}, x ∈ polar U → r • x ∈ polar U

section AddCommMonoid
variable {V : Type*} [AddCommMonoid V] [LocalityAddCommMonoid V]

/-- `0` is local on the left. -/
@[simp]
theorem LocalitySet.IsLocal.zero_left (w : V) : IsLocal (0 : V) w :=
  LocalityAddCommMonoid.zero_mem_polar ({w} : Set V) w rfl

/-- `0` is local on the right. -/
@[simp]
theorem LocalitySet.IsLocal.zero_right (w : V) : IsLocal w (0 : V) :=
  isLocal_symm (LocalitySet.IsLocal.zero_left w)

/-- Left addition preserves locality. -/
theorem LocalitySet.IsLocal.add_left {u v w : V} (huw : IsLocal u w) (hvw : IsLocal v w) :
    IsLocal (u + v) w :=
  LocalityAddCommMonoid.add_mem_polar (mem_polar_singleton_iff.mpr huw)
    (mem_polar_singleton_iff.mpr hvw) w rfl

/-- Right addition preserves locality. -/
theorem LocalitySet.IsLocal.add_right {u v w : V} (huv : IsLocal u v) (huw : IsLocal u w) :
    IsLocal u (v + w) :=
  isLocal_symm (LocalitySet.IsLocal.add_left (isLocal_symm huv) (isLocal_symm huw))

/-- Finite sums on the left preserve locality. -/
theorem LocalitySet.IsLocal.sum_left {ι : Type*} (s : Finset ι) {f : ι → V} {w : V}
    (hf : ∀ i ∈ s, IsLocal (f i) w) : IsLocal (∑ i ∈ s, f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact LocalitySet.IsLocal.add_left (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite sums on the right preserve locality. -/
theorem LocalitySet.IsLocal.sum_right {ι : Type*} (s : Finset ι) {f : ι → V} {w : V}
    (hf : ∀ i ∈ s, IsLocal w (f i)) : IsLocal w (∑ i ∈ s, f i) :=
  isLocal_symm (LocalitySet.IsLocal.sum_left s fun i hi ↦ isLocal_symm (hf i hi))

end AddCommMonoid

section Module
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [LocalityModule R V]

/-- Left scalar multiplication preserves locality. -/
theorem LocalitySet.IsLocal.smul_left (r : R) {u w : V} (huw : IsLocal u w) :
    IsLocal (r • u) w := LocalityModule.smul_mem_polar r (mem_polar_singleton_iff.mpr huw) w rfl

/-- Right scalar multiplication preserves locality. -/
theorem LocalitySet.IsLocal.smul_right (r : R) {u w : V} (huw : IsLocal u w) :
    IsLocal u (r • w) := isLocal_symm (LocalitySet.IsLocal.smul_left r (isLocal_symm huw))

end Module

section RingModule
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] [LocalityModule R V]

/-- Left negation preserves locality. -/
theorem LocalitySet.IsLocal.neg_left {u w : V} (huw : IsLocal u w) : IsLocal (-u) w := by
  rw [← neg_one_smul R u]; exact LocalitySet.IsLocal.smul_left (-1 : R) huw

/-- Right negation preserves locality. -/
theorem LocalitySet.IsLocal.neg_right {u w : V} (huw : IsLocal u w) : IsLocal u (-w) :=
  isLocal_symm (LocalitySet.IsLocal.neg_left (R := R) (isLocal_symm huw))

/-- Left subtraction preserves locality. -/
theorem LocalitySet.IsLocal.sub_left {u v w : V} (huw : IsLocal u w) (hvw : IsLocal v w) :
    IsLocal (u - v) w := by
  rw [sub_eq_add_neg]
  exact LocalitySet.IsLocal.add_left huw (LocalitySet.IsLocal.neg_left (R := R) hvw)

/-- Right subtraction preserves locality. -/
theorem LocalitySet.IsLocal.sub_right {u v w : V} (huv : IsLocal u v) (huw : IsLocal u w) :
    IsLocal u (v - w) :=
  isLocal_symm (LocalitySet.IsLocal.sub_left (R := R) (isLocal_symm huv) (isLocal_symm huw))

/-- Left `ℤ`-scalar multiplication preserves locality. -/
theorem LocalitySet.IsLocal.zsmul_left (n : ℤ) {u w : V} (huw : IsLocal u w) :
    IsLocal (n • u) w := by
  rw [← Int.cast_smul_eq_zsmul R n u]; exact LocalitySet.IsLocal.smul_left (n : R) huw

/-- Right `ℤ`-scalar multiplication preserves locality. -/
theorem LocalitySet.IsLocal.zsmul_right (n : ℤ) {u w : V} (huw : IsLocal u w) :
    IsLocal u (n • w) :=
  isLocal_symm (LocalitySet.IsLocal.zsmul_left (R := R) n (isLocal_symm huw))

end RingModule

/-- Polar submodule `U^⊤` of `U ⊆ V`. -/
@[expose]
def polarSubmodule (R : Type*) {V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [LocalityModule R V] (U : Set V) : Submodule R V where
  carrier := polar U
  zero_mem' := LocalityAddCommMonoid.zero_mem_polar U
  add_mem' := LocalityAddCommMonoid.add_mem_polar
  smul_mem' r _ hx := LocalityModule.smul_mem_polar r hx

/-- Pointwise membership in `polarSubmodule R U`. -/
@[simp, grind =]
theorem mem_polarSubmodule {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [LocalityModule R V] {U : Set V} {x : V} :
    x ∈ polarSubmodule R U ↔ ∀ u ∈ U, IsLocal x u := Iff.rfl

/-- Full locality module on `V` in which every pair of vectors is local. -/
@[expose, instance_reducible]
def fullLocalityModule (R : Type*) (V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] :
    LocalityModule R V where
  toLocalitySet := fullLocalitySet V
  zero_mem_polar _ _ _ := trivial
  add_mem_polar _ _ _ _ := trivial
  smul_mem_polar _ _ _ _ := fun _ _ ↦ trivial

/-- Locality module induced by a basis `b` and a symmetric relation `rel`. -/
@[instance_reducible]
def basisLocalityModule {ι R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (b : Module.Basis ι R V) {rel : ι → ι → Prop} (hrel : Std.Symm rel) :
    LocalityModule R V where
  IsLocal x y := ∀ i ∈ (b.repr x).support, ∀ j ∈ (b.repr y).support, rel i j
  isLocal_symm h j hj i hi := hrel.symm _ _ (h i hi j hj)
  zero_mem_polar _ _ _ i hi := by simp at hi
  add_mem_polar hx hy u hu i hi j hj := by
    classical
    rw [map_add] at hi
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi' | hi'
    · exact hx u hu i hi' j hj
    · exact hy u hu i hi' j hj
  smul_mem_polar := fun r {_ x} hx u hu i hi j hj ↦ by
    have hsm : (b.repr (r • x)).support ⊆ (b.repr x).support := by
      rw [map_smul]; exact Finsupp.support_smul
    exact hx u hu i (hsm hi) j hj

/-- Characterization of locality in `basisLocalityModule b hrel`. -/
theorem isLocal_basisLocalityModule_iff {ι R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (b : Module.Basis ι R V) {rel : ι → ι → Prop} (hrel : Std.Symm rel) (x y : V) :
    @IsLocal V (basisLocalityModule b hrel).toLocalitySet x y ↔
      ∀ i ∈ (b.repr x).support, ∀ j ∈ (b.repr y).support, rel i j := Iff.rfl

/-- Two basis vectors `b i` and `b j` are local in `basisLocalityModule b hrel` iff `rel i j`. -/
theorem isLocal_basis_iff {ι R V : Type*} [Semiring R] [Nontrivial R] [AddCommMonoid V]
    [Module R V] (b : Module.Basis ι R V) {rel : ι → ι → Prop} (hrel : Std.Symm rel) (i j : ι) :
    @IsLocal V (basisLocalityModule b hrel).toLocalitySet (b i) (b j) ↔ rel i j := by
  classical
  rw [isLocal_basisLocalityModule_iff, Module.Basis.repr_self, Module.Basis.repr_self]
  simp [Finsupp.support_single]

/-- An endomorphism `f : V →ₗ[R] V` preserves polars if `IsLocal a b → IsLocal (f a) b`. -/
@[expose]
def PreservesPolar {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [LocalityModule R V] (f : V →ₗ[R] V) : Prop :=
  ∀ ⦃a b : V⦄, IsLocal a b → IsLocal (f a) b

/-- Equivalence between `PreservesPolar f` and preserving every `polar U`. -/
theorem preservesPolar_iff_mapsTo_polar {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] [LocalityModule R V] (f : V →ₗ[R] V) :
    PreservesPolar f ↔ ∀ U : Set V, Set.MapsTo f (polar U) (polar U) :=
  ⟨fun hf _ _ ha u hu ↦ hf (ha u hu),
   fun h _ b hab ↦ h ({b} : Set V) (mem_polar_singleton_iff.mpr hab) b rfl⟩

section PreservesPolarAPI
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [LocalityModule R V]

/-- If `f` and `g` preserve polars and `IsLocal a b`, then `IsLocal (f a) (g b)`. -/
theorem PreservesPolar.isLocal_apply {f g : V →ₗ[R] V} (hf : PreservesPolar f)
    (hg : PreservesPolar g) {a b : V} (hab : IsLocal a b) : IsLocal (f a) (g b) :=
  isLocal_symm (hg (isLocal_symm (hf hab)))

/-- Zero map preserves polars. -/
theorem preservesPolar_zero : PreservesPolar (0 : V →ₗ[R] V) := fun _ _ _ ↦ by simp

/-- Identity map preserves polars. -/
theorem preservesPolar_id : PreservesPolar (LinearMap.id : V →ₗ[R] V) := fun _ _ hab ↦ hab

/-- Sum of polar-preserving maps preserves polars. -/
theorem PreservesPolar.add {f g : V →ₗ[R] V} (hf : PreservesPolar f) (hg : PreservesPolar g) :
    PreservesPolar (f + g) := fun _ _ hab ↦ LocalitySet.IsLocal.add_left (hf hab) (hg hab)

/-- Composition of polar-preserving maps preserves polars. -/
theorem PreservesPolar.comp {f g : V →ₗ[R] V} (hf : PreservesPolar f) (hg : PreservesPolar g) :
    PreservesPolar (f ∘ₗ g) := fun _ _ hab ↦ hf (hg hab)

/-- Finite sum of polar-preserving maps preserves polars. -/
theorem preservesPolar_sum {ι : Type*} (s : Finset ι) {f : ι → V →ₗ[R] V}
    (hf : ∀ i ∈ s, PreservesPolar (f i)) : PreservesPolar (∑ i ∈ s, f i) := fun _ _ hab ↦ by
  rw [LinearMap.sum_apply]; exact LocalitySet.IsLocal.sum_left s fun i hi ↦ hf i hi hab

end PreservesPolarAPI

/-- Scalar multiple of a polar-preserving map preserves polars. -/
theorem PreservesPolar.smul {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    [LocalityModule R V] (r : R) {f : V →ₗ[R] V} (hf : PreservesPolar f) :
    PreservesPolar (r • f) := fun _ _ hab ↦ LocalitySet.IsLocal.smul_left r (hf hab)

section PreservesPolarGroupAPI
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] [LocalityModule R V]

/-- Negation of a polar-preserving map preserves polars. -/
theorem PreservesPolar.neg {f : V →ₗ[R] V} (hf : PreservesPolar f) : PreservesPolar (-f) :=
  fun _ _ hab ↦ LocalitySet.IsLocal.neg_left (R := R) (hf hab)

/-- Difference of polar-preserving maps preserves polars. -/
theorem PreservesPolar.sub {f g : V →ₗ[R] V} (hf : PreservesPolar f) (hg : PreservesPolar g) :
    PreservesPolar (f - g) :=
  fun _ _ hab ↦ LocalitySet.IsLocal.sub_left (R := R) (hf hab) (hg hab)

/-- `ℤ`-scalar multiple of a polar-preserving map preserves polars. -/
theorem PreservesPolar.zsmul (n : ℤ) {f : V →ₗ[R] V} (hf : PreservesPolar f) :
    PreservesPolar (n • f) := fun _ _ hab ↦ LocalitySet.IsLocal.zsmul_left (R := R) n (hf hab)

end PreservesPolarGroupAPI

/-! ### 3. Locality tensor submodules -/

section Tensor
variable (R : Type*) {C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [LocalityModule R C]

variable (C) in
/-- Locality tensor submodule `C ⊗_⊤ C ⊆ C ⊗[R] C` spanned by local pure tensors. -/
@[expose]
def localTensor : Submodule R (C ⊗[R] C) :=
  Submodule.span R {t | ∃ a b : C, IsLocal a b ∧ t = a ⊗ₜ[R] b}

/-- Polar locality tensor submodule `U^⊤ ⊗_⊤ U^⊤ ⊆ C ⊗[R] C`. -/
@[expose]
def polarLocalTensor (U : Set C) : Submodule R (C ⊗[R] C) :=
  Submodule.span R {t | ∃ a b : C, a ∈ polar U ∧ b ∈ polar U ∧ IsLocal a b ∧ t = a ⊗ₜ[R] b}

/-- Submodule-restricted locality tensor submodule `M ⊗_⊤ N ⊆ C ⊗[R] C`. -/
@[expose]
def submoduleLocalTensor (M N : Submodule R C) : Submodule R (C ⊗[R] C) :=
  Submodule.span R {t | ∃ a ∈ M, ∃ b ∈ N, IsLocal a b ∧ t = a ⊗ₜ[R] b}

variable (C) in
/-- Triple locality tensor submodule `C ⊗_⊤ (C ⊗_⊤ C) ⊆ C ⊗[R] (C ⊗[R] C)`. -/
@[expose]
def localTripleTensor : Submodule R (C ⊗[R] (C ⊗[R] C)) :=
  Submodule.span R
    {t | ∃ a b c : C, IsLocal a b ∧ IsLocal a c ∧ IsLocal b c ∧ t = a ⊗ₜ[R] (b ⊗ₜ[R] c)}

variable {R}

/-- Pure tensor `a ⊗ₜ b` of a local pair lies in `localTensor R C`. -/
theorem tmul_mem_localTensor {a b : C} (hab : IsLocal a b) : a ⊗ₜ[R] b ∈ localTensor R C :=
  Submodule.subset_span ⟨a, b, hab, rfl⟩

/-- Pure tensor `a ⊗ₜ b` with `a, b ∈ polar U` and `IsLocal a b` lies in `polarLocalTensor`. -/
theorem tmul_mem_polarLocalTensor {U : Set C} {a b : C} (ha : a ∈ polar U) (hb : b ∈ polar U)
    (hab : IsLocal a b) : a ⊗ₜ[R] b ∈ polarLocalTensor R U :=
  Submodule.subset_span ⟨a, b, ha, hb, hab, rfl⟩

/-- Pure tensor `a ⊗ₜ b` with `a ∈ M`, `b ∈ N`, and `IsLocal a b` lies in
`submoduleLocalTensor R M N`. -/
theorem tmul_mem_submoduleLocalTensor {M N : Submodule R C} {a b : C} (ha : a ∈ M) (hb : b ∈ N)
    (hab : IsLocal a b) : a ⊗ₜ[R] b ∈ submoduleLocalTensor R M N :=
  Submodule.subset_span ⟨a, ha, b, hb, hab, rfl⟩

/-- Pure triple tensor `a ⊗ₜ (b ⊗ₜ c)` of pairwise local elements lies in `localTripleTensor`. -/
theorem tmul_mem_localTripleTensor {a b c : C} (hab : IsLocal a b) (hac : IsLocal a c)
    (hbc : IsLocal b c) : a ⊗ₜ[R] (b ⊗ₜ[R] c) ∈ localTripleTensor R C :=
  Submodule.subset_span ⟨a, b, c, hab, hac, hbc, rfl⟩

/-- `polarLocalTensor R U ≤ localTensor R C`. -/
theorem polarLocalTensor_le_localTensor (U : Set C) : polarLocalTensor R U ≤ localTensor R C :=
  Submodule.span_mono fun _ ⟨a, b, _, _, hab, ht⟩ ↦ ⟨a, b, hab, ht⟩

/-- `polarLocalTensor R ∅ = localTensor R C`. -/
@[simp]
theorem polarLocalTensor_empty : polarLocalTensor R (∅ : Set C) = localTensor R C :=
  le_antisymm (polarLocalTensor_le_localTensor ∅)
    (Submodule.span_mono fun _ ⟨a, b, hab, ht⟩ ↦
      ⟨a, b, fun _ h ↦ h.elim, fun _ h ↦ h.elim, hab, ht⟩)

/-- `submoduleLocalTensor R M N ≤ localTensor R C`. -/
theorem submoduleLocalTensor_le_localTensor (M N : Submodule R C) :
    submoduleLocalTensor R M N ≤ localTensor R C :=
  Submodule.span_mono fun _ ⟨a, _, b, _, hab, ht⟩ ↦ ⟨a, b, hab, ht⟩

/-- Restriction of `TensorProduct.map f g` to `localTensor R C`. -/
def localTensorMap {f g : C →ₗ[R] C} (hfg : ∀ ⦃a b : C⦄, IsLocal a b → IsLocal (f a) (g b)) :
    localTensor R C →ₗ[R] localTensor R C :=
  LinearMap.codRestrict (localTensor R C) ((TensorProduct.map f g).comp (localTensor R C).subtype)
    fun ⟨t, ht⟩ ↦ Submodule.span_induction
      (p := fun x _ ↦ TensorProduct.map f g x ∈ localTensor R C)
      (fun _ h ↦ by rcases h with ⟨a, b, hab, rfl⟩; exact tmul_mem_localTensor (hfg hab))
      (by simp) (fun _ _ _ _ ihx ihy ↦ by rw [map_add]; exact Submodule.add_mem _ ihx ihy)
      (fun r _ _ ihx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ihx) ht

/-- Coercion of `localTensorMap hfg t` to `C ⊗[R] C`. -/
@[simp, grind =]
theorem coe_localTensorMap {f g : C →ₗ[R] C}
    (hfg : ∀ ⦃a b : C⦄, IsLocal a b → IsLocal (f a) (g b)) (t : localTensor R C) :
    (localTensorMap hfg t : C ⊗[R] C) = TensorProduct.map f g (t : C ⊗[R] C) := by rfl

/-- Restriction of `TensorProduct.map f (TensorProduct.map g h)` to `localTripleTensor R C`. -/
def localTripleTensorMap {f g h : C →ₗ[R] C}
    (hfg : ∀ ⦃a b : C⦄, IsLocal a b → IsLocal (f a) (g b))
    (hfh : ∀ ⦃a c : C⦄, IsLocal a c → IsLocal (f a) (h c))
    (hgh : ∀ ⦃b c : C⦄, IsLocal b c → IsLocal (g b) (h c)) :
    localTripleTensor R C →ₗ[R] localTripleTensor R C :=
  LinearMap.codRestrict (localTripleTensor R C)
    ((TensorProduct.map f (TensorProduct.map g h)).comp (localTripleTensor R C).subtype)
    fun ⟨t, ht⟩ ↦ Submodule.span_induction
      (p := fun x _ ↦ TensorProduct.map f (TensorProduct.map g h) x ∈ localTripleTensor R C)
      (fun _ hm ↦ by
        rcases hm with ⟨a, b, c, hab, hac, hbc, rfl⟩
        exact tmul_mem_localTripleTensor (hfg hab) (hfh hac) (hgh hbc))
      (by simp) (fun _ _ _ _ ihx ihy ↦ by rw [map_add]; exact Submodule.add_mem _ ihx ihy)
      (fun r _ _ ihx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ihx) ht

/-- Coercion of `localTripleTensorMap hfg hfh hgh t` to `C ⊗[R] (C ⊗[R] C)`. -/
@[simp, grind =]
theorem coe_localTripleTensorMap {f g h : C →ₗ[R] C}
    (hfg : ∀ ⦃a b : C⦄, IsLocal a b → IsLocal (f a) (g b))
    (hfh : ∀ ⦃a c : C⦄, IsLocal a c → IsLocal (f a) (h c))
    (hgh : ∀ ⦃b c : C⦄, IsLocal b c → IsLocal (g b) (h c))
    (t : localTripleTensor R C) :
    (localTripleTensorMap hfg hfh hgh t : C ⊗[R] (C ⊗[R] C)) =
      TensorProduct.map f (TensorProduct.map g h) (t : C ⊗[R] (C ⊗[R] C)) := by rfl

/-- Finite pure-tensor expansion for elements of `polarLocalTensor R U`. -/
theorem exists_list_of_mem_polarLocalTensor {U : Set C} {t : C ⊗[R] C}
    (ht : t ∈ polarLocalTensor R U) :
    ∃ s : List (C × C), (∀ p ∈ s, p.1 ∈ polar U ∧ p.2 ∈ polar U ∧ IsLocal p.1 p.2) ∧
      t = (s.map fun p ↦ p.1 ⊗ₜ[R] p.2).sum := by
  refine Submodule.span_induction
    (p := fun x _ ↦ ∃ s : List (C × C),
      (∀ p ∈ s, p.1 ∈ polar U ∧ p.2 ∈ polar U ∧ IsLocal p.1 p.2) ∧
        x = (s.map fun p ↦ p.1 ⊗ₜ[R] p.2).sum)
    (fun _ h ↦ ?_) ⟨[], by simp, by simp⟩ (fun _ _ _ _ ihx ihy ↦ ?_) (fun r _ _ ihx ↦ ?_) ht
  · rcases h with ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨[(a, b)], fun p hp ↦ by rw [List.mem_singleton] at hp; subst hp; exact ⟨ha, hb, hab⟩,
      by simp⟩
  · rcases ihx with ⟨sx, hsx, hx_eq⟩
    rcases ihy with ⟨sy, hsy, hy_eq⟩
    exact ⟨sx ++ sy, fun p hp ↦ (List.mem_append.mp hp).elim (hsx p) (hsy p),
      by rw [hx_eq, hy_eq, List.map_append, List.sum_append]⟩
  · rcases ihx with ⟨sx, hsx, hx_eq⟩
    refine ⟨sx.map fun p ↦ (r • p.1, p.2), fun q hq ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      rcases hsx p hp with ⟨hp1, hp2, hloc⟩
      exact ⟨LocalityModule.smul_mem_polar r hp1, hp2, LocalitySet.IsLocal.smul_left r hloc⟩
    · rw [hx_eq]
      clear hsx hx_eq
      induction sx with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, smul_add, TensorProduct.smul_tmul', ih]

end Tensor

/-! ### 4. Locality algebras, homomorphisms, derivations, and gradings -/

/-- Unital associative locality algebra over a commutative semiring `R`. -/
class LocalityAlgebra (R : Type*) (A : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    extends LocalityModule R A, One A where
  /-- Partial multiplication defined on local pairs `(a, b)`. -/
  lmul : ∀ (a b : A), IsLocal a b → A
  /-- `R`-linear extension of `lmul` to `localTensor R A`. -/
  lmulTensor : localTensor R A →ₗ[R] A
  /-- Compatibility of `lmulTensor` with `lmul`. -/
  lmulTensor_tmul : ∀ {a b : A} (hab : IsLocal a b),
    lmulTensor ⟨a ⊗ₜ[R] b, tmul_mem_localTensor hab⟩ = lmul a b hab
  /-- Left product with a third mutually local element remains local. -/
  lmul_isLocal_left : ∀ {a b c : A} (hab : IsLocal a b), IsLocal a c → IsLocal b c →
    IsLocal (lmul a b hab) c
  /-- Right product with a third mutually local element remains local. -/
  lmul_isLocal_right : ∀ {a b c : A}, IsLocal a b → IsLocal a c → ∀ (hbc : IsLocal b c),
    IsLocal a (lmul b c hbc)
  /-- Associativity of partial multiplication on pairwise local triples. -/
  lmul_assoc : ∀ {a b c : A} (hab : IsLocal a b) (hac : IsLocal a c) (hbc : IsLocal b c),
    lmul (lmul a b hab) c (lmul_isLocal_left hab hac hbc) =
      lmul a (lmul b c hbc) (lmul_isLocal_right hab hac hbc)
  /-- `R`-linear ternary multiplication on `localTripleTensor R A`. -/
  lmulTripleTensor : localTripleTensor R A →ₗ[R] A
  /-- Compatibility of `lmulTripleTensor` with iterated `lmul`. -/
  lmulTripleTensor_tmul : ∀ {a b c : A} (hab : IsLocal a b) (hac : IsLocal a c)
    (hbc : IsLocal b c),
    lmulTripleTensor ⟨a ⊗ₜ[R] (b ⊗ₜ[R] c), tmul_mem_localTripleTensor hab hac hbc⟩ =
      lmul a (lmul b c hbc) (lmul_isLocal_right hab hac hbc)
  /-- `1` is local to every element. -/
  one_isLocal : ∀ a : A, IsLocal 1 a
  /-- Left unit law `1 · a = a`. -/
  lmul_one_left : ∀ a : A, lmul 1 a (one_isLocal a) = a
  /-- Right unit law `a · 1 = a`. -/
  lmul_one_right : ∀ a : A, lmul a 1 (isLocal_symm (one_isLocal a)) = a

export LocalityAlgebra (lmul lmulTensor lmulTensor_tmul lmul_isLocal_left lmul_isLocal_right
  lmul_assoc lmulTripleTensor lmulTripleTensor_tmul one_isLocal lmul_one_left lmul_one_right)

section LocalityAlgebraAPI
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [LocalityAlgebra R A]

/-- Left distributivity of `lmul`. -/
theorem lmul_add_left {a b c : A} (hac : IsLocal a c) (hbc : IsLocal b c) :
    lmul (a + b) c (LocalitySet.IsLocal.add_left hac hbc) = lmul a c hac + lmul b c hbc := by
  have h1 : (⟨(a + b) ⊗ₜ[R] c, tmul_mem_localTensor (LocalitySet.IsLocal.add_left hac hbc)⟩ :
      localTensor R A) =
      ⟨a ⊗ₜ[R] c, tmul_mem_localTensor hac⟩ + ⟨b ⊗ₜ[R] c, tmul_mem_localTensor hbc⟩ := by
    ext; simp [TensorProduct.add_tmul]
  rw [← lmulTensor_tmul (R := R), h1, map_add, lmulTensor_tmul, lmulTensor_tmul]

/-- Right distributivity of `lmul`. -/
theorem lmul_add_right {a b c : A} (hab : IsLocal a b) (hac : IsLocal a c) :
    lmul a (b + c) (LocalitySet.IsLocal.add_right hab hac) = lmul a b hab + lmul a c hac := by
  have h1 : (⟨a ⊗ₜ[R] (b + c), tmul_mem_localTensor (LocalitySet.IsLocal.add_right hab hac)⟩ :
      localTensor R A) =
      ⟨a ⊗ₜ[R] b, tmul_mem_localTensor hab⟩ + ⟨a ⊗ₜ[R] c, tmul_mem_localTensor hac⟩ := by
    ext; simp [TensorProduct.tmul_add]
  rw [← lmulTensor_tmul (R := R), h1, map_add, lmulTensor_tmul, lmulTensor_tmul]

/-- Left scalar compatibility of `lmul`. -/
theorem lmul_smul_left (r : R) {a b : A} (hab : IsLocal a b) :
    lmul (r • a) b (LocalitySet.IsLocal.smul_left r hab) = r • lmul a b hab := by
  have h1 : (⟨(r • a) ⊗ₜ[R] b, tmul_mem_localTensor (LocalitySet.IsLocal.smul_left r hab)⟩ :
      localTensor R A) = r • ⟨a ⊗ₜ[R] b, tmul_mem_localTensor hab⟩ := by
    ext; simp [TensorProduct.smul_tmul']
  rw [← lmulTensor_tmul (R := R), h1, map_smul, lmulTensor_tmul]

/-- Right scalar compatibility of `lmul`. -/
theorem lmul_smul_right (r : R) {a b : A} (hab : IsLocal a b) :
    lmul a (r • b) (LocalitySet.IsLocal.smul_right r hab) = r • lmul a b hab := by
  have h1 : (⟨a ⊗ₜ[R] (r • b), tmul_mem_localTensor (LocalitySet.IsLocal.smul_right r hab)⟩ :
      localTensor R A) = r • ⟨a ⊗ₜ[R] b, tmul_mem_localTensor hab⟩ := by
    ext; simp [TensorProduct.tmul_smul]
  rw [← lmulTensor_tmul (R := R), h1, map_smul, lmulTensor_tmul]

/-- Left zero annihilation `0 · b = 0`. -/
@[simp]
theorem lmul_zero_left (b : A) : lmul 0 b (LocalitySet.IsLocal.zero_left b) = 0 := by
  have h := lmul_smul_left (R := R) (0 : R) (LocalitySet.IsLocal.zero_left b)
  simpa only [zero_smul] using h

/-- Right zero annihilation `a · 0 = 0`. -/
@[simp]
theorem lmul_zero_right (a : A) : lmul a 0 (LocalitySet.IsLocal.zero_right a) = 0 := by
  have h := lmul_smul_right (R := R) (0 : R) (LocalitySet.IsLocal.zero_right a)
  simpa only [zero_smul] using h

/-- Left zero annihilation of `lmul` along an equality `a = 0`. -/
theorem lmul_eq_zero_of_left {a b : A} (hab : IsLocal a b) (ha : a = 0) :
    lmul a b hab = 0 := by
  subst ha; exact lmul_zero_left b

/-- Right zero annihilation of `lmul` along an equality `b = 0`. -/
theorem lmul_eq_zero_of_right {a b : A} (hab : IsLocal a b) (hb : b = 0) :
    lmul a b hab = 0 := by
  subst hb; exact lmul_zero_right a

/-- Left-associated form of `lmulTripleTensor_tmul`. -/
theorem lmulTripleTensor_tmul_left {a b c : A} (hab : IsLocal a b) (hac : IsLocal a c)
    (hbc : IsLocal b c) :
    lmulTripleTensor ⟨a ⊗ₜ[R] (b ⊗ₜ[R] c), tmul_mem_localTripleTensor hab hac hbc⟩ =
      lmul (lmul a b hab) c (lmul_isLocal_left hab hac hbc) :=
  (lmulTripleTensor_tmul hab hac hbc).trans (lmul_assoc hab hac hbc).symm

end LocalityAlgebraAPI

section LocalityAlgebraRingAPI
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [LocalityAlgebra R A]

/-- Left negation compatibility `(-a) · b = -(a · b)`. -/
theorem lmul_neg_left {a b : A} (hab : IsLocal a b) :
    lmul (-a) b (LocalitySet.IsLocal.neg_left (R := R) hab) = -lmul a b hab := by
  apply eq_neg_of_add_eq_zero_left; rw [← lmul_add_left (R := R)]; simp

/-- Right negation compatibility `a · (-b) = -(a · b)`. -/
theorem lmul_neg_right {a b : A} (hab : IsLocal a b) :
    lmul a (-b) (LocalitySet.IsLocal.neg_right (R := R) hab) = -lmul a b hab := by
  apply eq_neg_of_add_eq_zero_left; rw [← lmul_add_right (R := R)]; simp

/-- Right `ℤ`-scalar compatibility `a · (n • b) = n • (a · b)`. -/
theorem lmul_zsmul_right (n : ℤ) {a b : A} (hab : IsLocal a b) :
    lmul a (n • b) (LocalitySet.IsLocal.zsmul_right (R := R) n hab) = n • lmul a b hab := by
  have h := lmul_smul_right (R := R) (n : R) hab
  simpa only [Int.cast_smul_eq_zsmul] using h

end LocalityAlgebraRingAPI

/-- Commutative locality algebra over `R`. -/
class LocalityCommAlgebra (R : Type*) (A : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    extends LocalityAlgebra R A where
  /-- Commutativity of partial multiplication on local pairs. -/
  lmul_comm : ∀ {a b : A} (hab : IsLocal a b), lmul a b hab = lmul b a (isLocal_symm hab)

export LocalityCommAlgebra (lmul_comm)

/-- Construct a `LocalityAlgebra R A` from an injective `R`-linear embedding `ι : A →ₗ[R] E` into
an `R`-algebra `E`. -/
@[instance_reducible]
noncomputable def ofInjective {R A E : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [LocalityModule R A] [One A] [Semiring E] [Algebra R E]
    (ι : A →ₗ[R] E) (hι : Function.Injective ι)
    (lmul : ∀ a b : A, IsLocal a b → A)
    (hι_mul : ∀ {a b : A} (hab : IsLocal a b), ι (lmul a b hab) = ι a * ι b)
    (hι_one : ι 1 = 1)
    (hloc_left : ∀ {a b c : A} (hab : IsLocal a b), IsLocal a c → IsLocal b c →
      IsLocal (lmul a b hab) c)
    (hloc_right : ∀ {a b c : A}, IsLocal a b → IsLocal a c → ∀ (hbc : IsLocal b c),
      IsLocal a (lmul b c hbc))
    (hone_loc : ∀ a : A, IsLocal 1 a) : LocalityAlgebra R A :=
  let e : LinearMap.range ι ≃ₗ[R] A := (LinearEquiv.ofInjective ι hι).symm
  let mulE : A ⊗[R] A →ₗ[R] E :=
    TensorProduct.lift (LinearMap.mul R E |>.comp ι |>.flip.comp ι |>.flip)
  let mul3E : A ⊗[R] (A ⊗[R] A) →ₗ[R] E :=
    TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun t ↦ ι a * mulE t
            map_add' := fun x y ↦ by rw [map_add, mul_add]
            map_smul' := fun r x ↦ by rw [map_smul, Algebra.mul_smul_comm]; rfl }
        map_add' := fun a b ↦ by ext t; simp [map_add, add_mul]
        map_smul' := fun r a ↦ by ext t; simp [map_smul, Algebra.smul_mul_assoc] }
  have he : ∀ z : LinearMap.range ι, ι (e z) = z.val := fun z ↦
    congrArg Subtype.val ((LinearEquiv.ofInjective ι hι).apply_symm_apply z)
  { lmul := lmul
    lmulTensor := e.toLinearMap.comp <|
      LinearMap.codRestrict (LinearMap.range ι) (mulE.comp (localTensor R A).subtype)
        fun ⟨t, ht⟩ ↦ Submodule.span_induction (p := fun x _ ↦ mulE x ∈ LinearMap.range ι)
          (fun _ h ↦ by rcases h with ⟨a, b, hab, rfl⟩; exact ⟨lmul a b hab, hι_mul hab⟩)
          (by simp) (fun _ _ _ _ ihx ihy ↦ by rw [map_add]; exact Submodule.add_mem _ ihx ihy)
          (fun r _ _ ihx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ihx) ht
    lmulTensor_tmul := fun {a b} hab ↦ hι <| by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he]
      exact (hι_mul hab).symm
    lmul_isLocal_left := hloc_left, lmul_isLocal_right := hloc_right
    lmul_assoc := fun {a b c} hab hac hbc ↦ hι <| by simp [hι_mul, mul_assoc]
    lmulTripleTensor := e.toLinearMap.comp <|
      LinearMap.codRestrict (LinearMap.range ι) (mul3E.comp (localTripleTensor R A).subtype)
        fun ⟨t, ht⟩ ↦ Submodule.span_induction (p := fun x _ ↦ mul3E x ∈ LinearMap.range ι)
          (fun _ h ↦ by
            rcases h with ⟨a, b, c, hab, hac, hbc, rfl⟩
            exact ⟨lmul a (lmul b c hbc) (hloc_right hab hac hbc), by simp [mul3E, mulE, hι_mul]⟩)
          (by simp) (fun _ _ _ _ ihx ihy ↦ by rw [map_add]; exact Submodule.add_mem _ ihx ihy)
          (fun r _ _ ihx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ihx) ht
    lmulTripleTensor_tmul := fun {a b c} hab hac hbc ↦ hι <| by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he]
      simp [mul3E, mulE, hι_mul]
    one_isLocal := hone_loc
    lmul_one_left := fun a ↦ hι <| by rw [hι_mul, hι_one, one_mul]
    lmul_one_right := fun a ↦ hι <| by rw [hι_mul, hι_one, mul_one] }

/-- Turn any ordinary `R`-algebra `A` into a `LocalityAlgebra R A` with full locality. -/
@[expose, instance_reducible]
def fullLocalityAlgebra (R : Type*) (A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] : LocalityAlgebra R A :=
  let _ : LocalityModule R A := fullLocalityModule R A
  { toLocalityModule := fullLocalityModule R A
    lmul := fun a b _ ↦ a * b
    lmulTensor := (LinearMap.mul' R A).comp (localTensor R A).subtype
    lmulTensor_tmul := fun _ ↦ rfl
    lmul_isLocal_left := fun _ _ _ ↦ trivial
    lmul_isLocal_right := fun _ _ _ ↦ trivial
    lmul_assoc := fun _ _ _ ↦ mul_assoc _ _ _
    lmulTripleTensor :=
      ((LinearMap.mul' R A).comp (LinearMap.lTensor A (LinearMap.mul' R A))).comp
        (localTripleTensor R A).subtype
    lmulTripleTensor_tmul := fun _ _ _ ↦ rfl
    one_isLocal := fun _ ↦ trivial
    lmul_one_left := one_mul
    lmul_one_right := mul_one }

/-- Turn any ordinary commutative `R`-algebra `A` into a `LocalityCommAlgebra R A` with full
locality. -/
@[expose, instance_reducible]
def fullLocalityCommAlgebra (R : Type*) (A : Type*) [CommSemiring R]
    [CommSemiring A] [Algebra R A] : LocalityCommAlgebra R A where
  toLocalityAlgebra := fullLocalityAlgebra R A
  lmul_comm {a b} _ := mul_comm a b

/-- Over a field `K`, `lmulTripleTensor` is built automatically from `lmulTensor` via a linear
complement to `localTensor K A` in `A ⊗[K] A`. -/
@[instance_reducible]
noncomputable def ofField {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [LocalityModule K A] [One A]
    (lmul : ∀ (a b : A), IsLocal a b → A)
    (lmulTensor : localTensor K A →ₗ[K] A)
    (lmulTensor_tmul : ∀ {a b : A} (hab : IsLocal a b),
      lmulTensor ⟨a ⊗ₜ[K] b, tmul_mem_localTensor hab⟩ = lmul a b hab)
    (lmul_isLocal_left : ∀ {a b c : A} (hab : IsLocal a b), IsLocal a c → IsLocal b c →
      IsLocal (lmul a b hab) c)
    (lmul_isLocal_right : ∀ {a b c : A}, IsLocal a b → IsLocal a c → ∀ (hbc : IsLocal b c),
      IsLocal a (lmul b c hbc))
    (lmul_assoc : ∀ {a b c : A} (hab : IsLocal a b) (hac : IsLocal a c) (hbc : IsLocal b c),
      lmul (lmul a b hab) c (lmul_isLocal_left hab hac hbc) =
        lmul a (lmul b c hbc) (lmul_isLocal_right hab hac hbc))
    (one_isLocal : ∀ a : A, IsLocal 1 a)
    (lmul_one_left : ∀ a : A, lmul 1 a (one_isLocal a) = a)
    (lmul_one_right : ∀ a : A, lmul a 1 (isLocal_symm (one_isLocal a)) = a) :
    LocalityAlgebra K A :=
  let q : Submodule K (A ⊗[K] A) := (Submodule.exists_isCompl (localTensor K A)).choose
  let hq : IsCompl (localTensor K A) q := (Submodule.exists_isCompl (localTensor K A)).choose_spec
  let proj : A ⊗[K] A →ₗ[K] localTensor K A :=
    (Submodule.isComplEquivProj (p := localTensor K A) ⟨q, hq⟩).val
  let hproj : ∀ x : localTensor K A, proj (x : A ⊗[K] A) = x :=
    (Submodule.isComplEquivProj (p := localTensor K A) ⟨q, hq⟩).property
  let extendMul : A ⊗[K] A →ₗ[K] A := lmulTensor.comp proj
  let mul3 : A ⊗[K] (A ⊗[K] A) →ₗ[K] A :=
    TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun t ↦ extendMul (a ⊗ₜ[K] extendMul t)
            map_add' := fun x y ↦ by rw [map_add, TensorProduct.tmul_add, map_add]
            map_smul' := fun r x ↦ by rw [map_smul, TensorProduct.tmul_smul, map_smul]; rfl }
        map_add' := fun a b ↦ LinearMap.ext fun t ↦ by simp [TensorProduct.add_tmul]
        map_smul' := fun r a ↦ LinearMap.ext fun t ↦ by
          change extendMul ((r • a) ⊗ₜ[K] extendMul t) = r • extendMul (a ⊗ₜ[K] extendMul t)
          rw [← TensorProduct.smul_tmul', map_smul] }
  { lmul := lmul, lmulTensor := lmulTensor, lmulTensor_tmul := lmulTensor_tmul
    lmul_isLocal_left := lmul_isLocal_left, lmul_isLocal_right := lmul_isLocal_right
    lmul_assoc := lmul_assoc
    lmulTripleTensor := mul3.comp (localTripleTensor K A).subtype
    lmulTripleTensor_tmul := fun {a b c} hab hac hbc ↦ by
      have hbc_proj : extendMul (b ⊗ₜ[K] c) = lmul b c hbc := by
        change lmulTensor (proj (⟨b ⊗ₜ[K] c, tmul_mem_localTensor hbc⟩ : localTensor K A)) = _
        rw [hproj, lmulTensor_tmul]
      have habc := lmul_isLocal_right hab hac hbc
      have habc_proj : extendMul (a ⊗ₜ[K] lmul b c hbc) = lmul a (lmul b c hbc) habc := by
        change lmulTensor (proj (⟨a ⊗ₜ[K] lmul b c hbc, tmul_mem_localTensor habc⟩ :
          localTensor K A)) = _
        rw [hproj, lmulTensor_tmul]
      change extendMul (a ⊗ₜ[K] extendMul (b ⊗ₜ[K] c)) = _; rw [hbc_proj, habc_proj]
    one_isLocal := one_isLocal, lmul_one_left := lmul_one_left, lmul_one_right := lmul_one_right }

/-! #### Pairwise local submodules and list tensor multiplication -/

section SubmodulePair
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [LocalityAlgebra R A]

/-- Predicate asserting that every element of `M` is local to every element of `N`. -/
@[expose]
def IsLocalPairSubmodule (M N : Submodule R A) : Prop := ∀ a ∈ M, ∀ b ∈ N, IsLocal a b

/-- Equivalence characterizing `IsLocalPairSubmodule M N`. -/
@[grind =]
theorem isLocalPairSubmodule_iff (M N : Submodule R A) :
    IsLocalPairSubmodule M N ↔ ∀ a ∈ M, ∀ b ∈ N, IsLocal a b := Iff.rfl

/-- `R`-bilinear multiplication `M →ₗ[R] N →ₗ[R] A` for a local pair of submodules `(M, N)`. -/
def lmulSubmodule {M N : Submodule R A} (hMN : IsLocalPairSubmodule M N) :
    M →ₗ[R] N →ₗ[R] A where
  toFun a :=
    { toFun := fun b ↦ lmul a.val b.val (hMN a.val a.property b.val b.property)
      map_add' := fun _ _ ↦ lmul_add_right (R := R) _ _
      map_smul' := fun r _ ↦ lmul_smul_right r _ }
  map_add' _ _ := by ext _; exact lmul_add_left (R := R) _ _
  map_smul' r _ := by ext _; exact lmul_smul_left r _

/-- Evaluation of `lmulSubmodule hMN` at `(a, b) ∈ M × N`. -/
@[simp, grind =]
theorem lmulSubmodule_apply {M N : Submodule R A} (hMN : IsLocalPairSubmodule M N)
    (a : M) (b : N) : lmulSubmodule hMN a b =
      lmul a.val b.val (hMN a.val a.property b.val b.property) := by rfl

/-- Auxiliary row sum `∑ q ∈ t, (p.1 · q.1) ⊗ (p.2 · q.2)` for `listTensorLmul`. -/
def listTensorLmulRow (p : A × A) :
    ∀ (t : List (A × A)), (∀ q ∈ t, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2) → A ⊗[R] A
  | [], _ => 0
  | q :: qs, hp =>
    lmul p.1 q.1 (hp q List.mem_cons_self).1 ⊗ₜ[R]
      lmul p.2 q.2 (hp q List.mem_cons_self).2 +
      listTensorLmulRow p qs (fun q' hq' ↦ hp q' (List.mem_cons_of_mem q hq'))

/-- Componentwise tensor product of two finite pure-tensor lists `s, t : List (A × A)` whose
pairs are componentwise local. -/
def listTensorLmul :
    ∀ (s t : List (A × A)),
      (∀ p ∈ s, ∀ q ∈ t, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2) → A ⊗[R] A
  | [], _, _ => 0
  | p :: ps, t, hloc =>
    listTensorLmulRow p t (hloc p List.mem_cons_self) +
      listTensorLmul ps t (fun p' hp' ↦ hloc p' (List.mem_cons_of_mem p hp'))

/-- `listTensorLmul` with empty left list is `0`. -/
@[simp]
theorem listTensorLmul_nil_left (t : List (A × A))
    (hloc : ∀ p ∈ ([] : List (A × A)), ∀ q ∈ t, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2) :
    listTensorLmul [] t hloc = 0 := by rfl

end SubmodulePair

private lemma fullLocalityAlgebra_listTensorLmulRow {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (p : A × A) (t : List (A × A)) :
    let _ : LocalityAlgebra R A := fullLocalityAlgebra R A
    listTensorLmulRow p t (fun _ _ ↦ ⟨trivial, trivial⟩) =
      (p.1 ⊗ₜ[R] p.2) * (t.map fun q ↦ q.1 ⊗ₜ[R] q.2).sum := by
  let _ : LocalityAlgebra R A := fullLocalityAlgebra R A
  induction t with
  | nil => simp [listTensorLmulRow]
  | cons q qs iht =>
    simp only [listTensorLmulRow, List.map_cons, List.sum_cons, mul_add]
    rw [iht]
    congr 1
    exact (Algebra.TensorProduct.tmul_mul_tmul p.1 q.1 p.2 q.2).symm

/-- In `fullLocalityAlgebra R A`, `listTensorLmul` agrees with ordinary multiplication of sums of
pure tensors in `A ⊗[R] A`. -/
theorem fullLocalityAlgebra_listTensorLmul {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (s t : List (A × A)) :
    let _ : LocalityAlgebra R A := fullLocalityAlgebra R A
    listTensorLmul s t (fun _ _ _ _ ↦ ⟨trivial, trivial⟩) =
      (s.map fun p ↦ p.1 ⊗ₜ[R] p.2).sum * (t.map fun q ↦ q.1 ⊗ₜ[R] q.2).sum := by
  let _ : LocalityAlgebra R A := fullLocalityAlgebra R A
  induction s with
  | nil => simp
  | cons p ps ihs =>
    simp only [listTensorLmul, List.map_cons, List.sum_cons, add_mul]
    rw [fullLocalityAlgebra_listTensorLmulRow p t, ihs]

/-! #### Locality algebra homomorphisms and equivalences -/

/-- A locality algebra homomorphism `f : A → B` is an `R`-linear map preserving locality,
partial multiplication on local pairs, and `1`. -/
structure LocalityAlgHom (R : Type*) (A : Type*) (B : Type*) [CommSemiring R]
    [AddCommMonoid A] [Module R A] [LocalityAlgebra R A]
    [AddCommMonoid B] [Module R B] [LocalityAlgebra R B] extends A →ₗ[R] B where
  /-- Preservation of the locality relation. -/
  map_isLocal' : ∀ {a b : A}, IsLocal a b → IsLocal (toFun a) (toFun b)
  /-- Preservation of partial multiplication on local pairs. -/
  map_lmul' : ∀ {a b : A} (hab : IsLocal a b),
    toFun (lmul a b hab) = lmul (toFun a) (toFun b) (map_isLocal' hab)
  /-- Preservation of `1`. -/
  map_one' : toFun 1 = 1

namespace LocalityAlgHom

/-- Identity locality algebra homomorphism. -/
def id (R : Type*) (A : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [LocalityAlgebra R A] : LocalityAlgHom R A A where
  toLinearMap := LinearMap.id
  map_isLocal' hab := hab
  map_lmul' _ := rfl
  map_one' := rfl

section
variable {R A B C : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [LocalityAlgebra R A]
  [AddCommMonoid B] [Module R B] [LocalityAlgebra R B]
  [AddCommMonoid C] [Module R C] [LocalityAlgebra R C]

instance instFunLike : FunLike (LocalityAlgHom R A B) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Extensionality for `LocalityAlgHom`. -/
@[ext]
theorem ext {f g : LocalityAlgHom R A B} (h : ∀ a : A, f a = g a) : f = g := DFunLike.ext f g h

/-- Evaluation of `LocalityAlgHom.id R A` at `a : A`. -/
@[simp]
theorem id_apply (a : A) : id R A a = a := by rfl

/-- `LocalityAlgHom` preserves locality. -/
theorem map_isLocal (f : LocalityAlgHom R A B) {a b : A} (hab : IsLocal a b) :
    IsLocal (f a) (f b) := f.map_isLocal' hab

/-- `LocalityAlgHom` preserves partial multiplication on local pairs. -/
theorem map_lmul (f : LocalityAlgHom R A B) {a b : A} (hab : IsLocal a b) :
    f (lmul a b hab) = lmul (f a) (f b) (f.map_isLocal hab) := f.map_lmul' hab

/-- `LocalityAlgHom` preserves `1`. -/
@[simp]
theorem map_one (f : LocalityAlgHom R A B) : f 1 = 1 := f.map_one'

/-- Composition of two locality algebra homomorphisms. -/
def comp (g : LocalityAlgHom R B C) (f : LocalityAlgHom R A B) : LocalityAlgHom R A C where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_isLocal' hab := g.map_isLocal (f.map_isLocal hab)
  map_lmul' {a b} hab := by
    change g (f (lmul a b hab)) = lmul (g (f a)) (g (f b)) _; rw [f.map_lmul hab, g.map_lmul]
  map_one' := by change g (f 1) = 1; rw [f.map_one, g.map_one]

/-- Evaluation of `g.comp f` at `a : A`. -/
@[simp]
theorem comp_apply (g : LocalityAlgHom R B C) (f : LocalityAlgHom R A B) (a : A) :
    g.comp f a = g (f a) := by rfl

private lemma map_listTensorLmulRow (f : LocalityAlgHom R A B) (p : A × A) (t : List (A × A))
    (hp : ∀ q ∈ t, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2) :
    TensorProduct.map f.toLinearMap f.toLinearMap (listTensorLmulRow p t hp) =
      listTensorLmulRow (f p.1, f p.2) (t.map fun q ↦ (f q.1, f q.2))
        (fun q' hq' ↦ by
          rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
          exact ⟨f.map_isLocal (hp q hq).1, f.map_isLocal (hp q hq).2⟩) := by
  induction t with
  | nil => simp [listTensorLmulRow]
  | cons q qs iht =>
    simp only [listTensorLmulRow, List.map_cons, map_add, TensorProduct.map_tmul]
    congr 1
    · change f (lmul p.1 q.1 _) ⊗ₜ[R] f (lmul p.2 q.2 _) =
        lmul (f p.1) (f q.1) _ ⊗ₜ[R] lmul (f p.2) (f q.2) _
      rw [f.map_lmul, f.map_lmul]
    · exact iht fun q' hq' ↦ hp q' (List.mem_cons_of_mem _ hq')

/-- `TensorProduct.map f.toLinearMap f.toLinearMap` commutes with `listTensorLmul`. -/
theorem map_listTensorLmul (f : LocalityAlgHom R A B) (s t : List (A × A))
    (hloc : ∀ p ∈ s, ∀ q ∈ t, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2) :
    TensorProduct.map f.toLinearMap f.toLinearMap (listTensorLmul s t hloc) =
      listTensorLmul (s.map fun p ↦ (f p.1, f p.2)) (t.map fun q ↦ (f q.1, f q.2))
        (fun p' hp' q' hq' ↦ by
          rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
          rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
          exact ⟨f.map_isLocal (hloc _ hp _ hq).1, f.map_isLocal (hloc _ hp _ hq).2⟩) := by
  induction s with
  | nil => simp
  | cons p ps ihs =>
    simp only [listTensorLmul, List.map_cons, map_add]
    congr 1
    · exact map_listTensorLmulRow f p t (hloc p List.mem_cons_self)
    · exact ihs (fun p' hp' q' hq' ↦ hloc p' (List.mem_cons_of_mem _ hp') q' hq')

end
end LocalityAlgHom

/-- A locality algebra isomorphism `e : A ≃ₗ[R] B`. -/
structure LocalityAlgEquiv (R : Type*) (A : Type*) (B : Type*) [CommSemiring R]
    [AddCommMonoid A] [Module R A] [LocalityAlgebra R A]
    [AddCommMonoid B] [Module R B] [LocalityAlgebra R B] extends A ≃ₗ[R] B where
  /-- Preservation and reflection of the locality relation. -/
  map_isLocal_iff' : ∀ {a b : A}, IsLocal (toFun a) (toFun b) ↔ IsLocal a b
  /-- Preservation of partial multiplication on local pairs. -/
  map_lmul' : ∀ {a b : A} (hab : IsLocal a b),
    toFun (lmul a b hab) = lmul (toFun a) (toFun b) (map_isLocal_iff'.mpr hab)
  /-- Preservation of `1`. -/
  map_one' : toFun 1 = 1

namespace LocalityAlgEquiv
section
variable {R A B : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [LocalityAlgebra R A]
  [AddCommMonoid B] [Module R B] [LocalityAlgebra R B]

instance instEquivLike : EquivLike (LocalityAlgEquiv R A B) A B where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- Underlying `LocalityAlgHom` of a `LocalityAlgEquiv`. -/
def toLocalityAlgHom (e : LocalityAlgEquiv R A B) : LocalityAlgHom R A B where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_isLocal' hab := e.map_isLocal_iff'.mpr hab
  map_lmul' hab := e.map_lmul' hab
  map_one' := e.map_one'

/-- Coercion of `e.toLocalityAlgHom` agrees with `e`. -/
@[simp]
theorem coe_toLocalityAlgHom (e : LocalityAlgEquiv R A B) (a : A) :
    e.toLocalityAlgHom a = e a := by rfl

/-- Inverse `LocalityAlgEquiv`. -/
def symm (e : LocalityAlgEquiv R A B) : LocalityAlgEquiv R B A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_isLocal_iff' {x y} := by
    have h := e.map_isLocal_iff' (a := e.toLinearEquiv.symm x) (b := e.toLinearEquiv.symm y)
    simpa only [LinearEquiv.toFun_eq_coe, LinearEquiv.apply_symm_apply] using h.symm
  map_lmul' {x y} hxy := by
    apply e.toLinearEquiv.injective
    have hloc : IsLocal (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y) := by
      rw [← e.map_isLocal_iff']; simpa [LinearEquiv.toFun_eq_coe] using hxy
    have hmul := e.map_lmul' hloc
    simp only [LinearEquiv.toFun_eq_coe, LinearEquiv.apply_symm_apply] at hmul ⊢
    exact hmul.symm
  map_one' := by
    apply e.toLinearEquiv.injective
    simpa [LinearEquiv.toFun_eq_coe] using e.map_one'.symm

/-- Applying `e` after `e.symm` is the identity. -/
@[simp]
theorem apply_symm_apply (e : LocalityAlgEquiv R A B) (b : B) : e (e.symm b) = b :=
  e.toLinearEquiv.apply_symm_apply b

/-- Applying `e.symm` after `e` is the identity. -/
@[simp]
theorem symm_apply_apply (e : LocalityAlgEquiv R A B) (a : A) : e.symm (e a) = a :=
  e.toLinearEquiv.symm_apply_apply a

end
end LocalityAlgEquiv

/-! #### Locality derivations, multi-differential algebras, and graded algebras -/

/-- A locality derivation on `A` is a polar-preserving linear map `d` satisfying the Leibniz rule
on every local pair `(a, b)`. -/
@[expose]
def IsLocalityDerivation {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [LocalityAlgebra R A] (d : A →ₗ[R] A) : Prop :=
  PreservesPolar d ∧
    ∀ ⦃a b : A⦄ (hab : IsLocal a b) (h1 : IsLocal (d a) b) (h2 : IsLocal a (d b)),
      d (lmul a b hab) = lmul (d a) b h1 + lmul a (d b) h2

/-- Equivalence characterizing `IsLocalityDerivation d`. -/
@[grind =]
theorem isLocalityDerivation_iff {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [LocalityAlgebra R A] (d : A →ₗ[R] A) :
    IsLocalityDerivation d ↔
      PreservesPolar d ∧
        ∀ ⦃a b : A⦄ (hab : IsLocal a b) (h1 : IsLocal (d a) b) (h2 : IsLocal a (d b)),
          d (lmul a b hab) = lmul (d a) b h1 + lmul a (d b) h2 := Iff.rfl

/-- Leibniz rule for a locality derivation. -/
theorem IsLocalityDerivation.map_lmul {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [LocalityAlgebra R A] {d : A →ₗ[R] A} (hd : IsLocalityDerivation d)
    {a b : A} (hab : IsLocal a b) :
    d (lmul a b hab) =
      lmul (d a) b (hd.left hab) + lmul a (d b) (isLocal_symm (hd.left (isLocal_symm hab))) :=
  hd.right hab _ _

/-- Every locality derivation annihilates `1` when addition is cancellative. -/
@[simp]
theorem IsLocalityDerivation.map_one {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [IsCancelAdd A] [Module R A] [LocalityAlgebra R A] {d : A →ₗ[R] A}
    (hd : IsLocalityDerivation d) : d 1 = 0 := by
  have h1 := IsLocalityDerivation.map_lmul hd (one_isLocal 1)
  rw [lmul_one_left, lmul_one_right, lmul_one_left] at h1
  exact left_eq_add.mp h1

/-- Locality module with a family of pairwise commuting polar-preserving endomorphisms. -/
class LocalityMultiDiffModule (R : Type*) (V : Type*) (ι : Type*) [CommSemiring R]
    [AddCommMonoid V] [Module R V] [LocalityModule R V] where
  /-- Family of endomorphisms indexed by `ι`. -/
  deriv : ι → (V →ₗ[R] V)
  /-- Each operator preserves polars. -/
  deriv_preservesPolar : ∀ i : ι, PreservesPolar (deriv i)
  /-- Pairwise commutativity under composition. -/
  deriv_comm : ∀ i j : ι, deriv i ∘ₗ deriv j = deriv j ∘ₗ deriv i

/-- Locality algebra with a family of pairwise commuting locality derivations. -/
class LocalityMultiDiffAlgebra (R : Type*) (A : Type*) (ι : Type*) [CommSemiring R]
    [AddCommMonoid A] [Module R A] [LocalityAlgebra R A]
    extends LocalityMultiDiffModule R A ι where
  /-- Each operator is a locality derivation. -/
  deriv_isLocalityDerivation : ∀ i : ι, IsLocalityDerivation (deriv i)

/-- Locality module graded internally by `𝒱 : ℕ → Submodule R V`. -/
class LocalityGradedModule (R : Type*) (V : Type*) [CommSemiring R] [AddCommMonoid V]
    [Module R V] [LocalityModule R V] (𝒱 : ℕ → Submodule R V) : Prop where
  /-- Internal direct sum decomposition `V = ⨁_{n ∈ ℕ} 𝒱 n`. -/
  decompose' : DirectSum.IsInternal 𝒱

/-- Locality algebra graded by `𝒜 : ℕ → Submodule R A`. -/
class LocalityGradedAlgebra (R : Type*) (A : Type*) [CommSemiring R] [AddCommMonoid A]
    [Module R A] [LocalityAlgebra R A] (𝒜 : ℕ → Submodule R A) : Prop
    extends LocalityGradedModule R A 𝒜 where
  /-- `1` lies in degree `0`. -/
  one_mem_zero : (1 : A) ∈ 𝒜 0
  /-- Local product of homogeneous elements of degrees `m, n` has degree `m + n`. -/
  lmul_mem : ∀ ⦃m n : ℕ⦄ ⦃a b : A⦄, a ∈ 𝒜 m → b ∈ 𝒜 n → ∀ (hab : IsLocal a b),
    lmul a b hab ∈ 𝒜 (m + n)

/-! ### 5. Concrete non-full locality module and locality algebra witnesses -/

section Witnesses

/-- Positive witness of a genuinely non-full `LocalityModule ℚ (Fin 3 → ℚ)` induced by the
standard basis and disjoint-support relation `i ≠ j`. -/
theorem finThreeRat_nonFull_localityModule_witness :
    let hrel : Std.Symm (fun i j : Fin 3 ↦ i ≠ j) := ⟨fun _ _ h ↦ h.symm⟩
    let _ : LocalityModule ℚ (Fin 3 → ℚ) := basisLocalityModule (Pi.basisFun ℚ (Fin 3)) hrel
    ∃ x y z : Fin 3 → ℚ, ¬ IsLocal x y ∧ IsLocal x z ∧ x ≠ 0 ∧ z ≠ 0 := by
  let b := Pi.basisFun ℚ (Fin 3)
  let hrel : Std.Symm (fun i j : Fin 3 ↦ i ≠ j) := ⟨fun _ _ h ↦ h.symm⟩
  let _ : LocalityModule ℚ (Fin 3 → ℚ) := basisLocalityModule b hrel
  refine ⟨b 0, b 0, b 1, ?_, ?_, b.ne_zero 0, b.ne_zero 1⟩
  · rw [isLocal_basis_iff b hrel 0 0]; simp
  · rw [isLocal_basis_iff b hrel 0 1]; decide

/-- Locality module on `Bool × Bool → R` in which two functions are local if and only if at
least one is independent of the first coordinate and at least one is independent of the second
coordinate. -/
@[instance_reducible]
def disjointCoordLocalityModule (R : Type*) [CommSemiring R] :
    LocalityModule R (Bool × Bool → R) where
  IsLocal f g :=
    ((∀ v : Bool, f (true, v) = f (false, v)) ∨ (∀ v : Bool, g (true, v) = g (false, v))) ∧
      ((∀ u : Bool, f (u, true) = f (u, false)) ∨ (∀ u : Bool, g (u, true) = g (u, false)))
  isLocal_symm h := ⟨h.1.symm, h.2.symm⟩
  zero_mem_polar _ _ _ := ⟨Or.inl fun _ ↦ rfl, Or.inl fun _ ↦ rfl⟩
  add_mem_polar hx hy u hu :=
    ⟨by
      rcases (hx u hu).1 with h1 | h1
      · rcases (hy u hu).1 with h2 | h2
        · exact Or.inl fun v ↦ by simp [Pi.add_apply, h1 v, h2 v]
        · exact Or.inr h2
      · exact Or.inr h1,
     by
      rcases (hx u hu).2 with h1 | h1
      · rcases (hy u hu).2 with h2 | h2
        · exact Or.inl fun b ↦ by simp [Pi.add_apply, h1 b, h2 b]
        · exact Or.inr h2
      · exact Or.inr h1⟩
  smul_mem_polar r {_ f} hf u hu :=
    ⟨(hf u hu).1.imp (fun h v ↦ by simp [Pi.smul_apply, h v]) id,
     (hf u hu).2.imp (fun h b ↦ by simp [Pi.smul_apply, h b]) id⟩

/-- Commutative locality algebra on `Bool × Bool → R` under disjoint coordinate dependence and
pointwise multiplication. -/
@[instance_reducible]
noncomputable def disjointCoordLocalityCommAlgebra (R : Type*) [CommSemiring R] :
    LocalityCommAlgebra R (Bool × Bool → R) :=
  let _ : LocalityModule R (Bool × Bool → R) := disjointCoordLocalityModule R
  have hloc_left : ∀ {a b c : Bool × Bool → R},
      IsLocal a b → IsLocal a c → IsLocal b c → IsLocal (a * b) c := fun _ hac hbc ↦
    ⟨by
      rcases hac.1 with ha1 | hc1
      · rcases hbc.1 with hb1 | hc1
        · exact Or.inl fun v ↦ by simp [Pi.mul_apply, ha1 v, hb1 v]
        · exact Or.inr hc1
      · exact Or.inr hc1,
     by
      rcases hac.2 with ha2 | hc2
      · rcases hbc.2 with hb2 | hc2
        · exact Or.inl fun u ↦ by simp [Pi.mul_apply, ha2 u, hb2 u]
        · exact Or.inr hc2
      · exact Or.inr hc2⟩
  { toLocalityAlgebra := ofInjective (LinearMap.id : (Bool × Bool → R) →ₗ[R] (Bool × Bool → R))
      Function.injective_id (fun a b _ ↦ a * b) (fun _ ↦ rfl) rfl
      (fun hab hac hbc ↦ hloc_left hab hac hbc)
      (fun {a b c} hab hac hbc ↦ by
        rw [mul_comm b c]
        exact isLocal_symm (hloc_left (isLocal_symm hbc) (isLocal_symm hac) (isLocal_symm hab)))
      (fun _ ↦ ⟨Or.inl fun _ ↦ rfl, Or.inl fun _ ↦ rfl⟩)
    lmul_comm := fun {a b} _ ↦ mul_comm a b }

/-- Positive witness of a genuinely non-full `LocalityCommAlgebra ℚ (Bool × Bool → ℚ)` in which
coordinate indicators fail self-locality while having a nonzero local product. -/
theorem disjointCoord_nonFull_localityCommAlgebra_witness :
    let _ : LocalityCommAlgebra ℚ (Bool × Bool → ℚ) := disjointCoordLocalityCommAlgebra ℚ
    ∃ x y : Bool × Bool → ℚ, ¬ IsLocal x x ∧ ∃ hxy : IsLocal x y, lmul x y hxy ≠ 0 := by
  let _ : LocalityCommAlgebra ℚ (Bool × Bool → ℚ) := disjointCoordLocalityCommAlgebra ℚ
  let x : Bool × Bool → ℚ := fun p ↦ if p.1 then 1 else 0
  let y : Bool × Bool → ℚ := fun p ↦ if p.2 then 1 else 0
  have hnot : ¬ IsLocal x x := by
    rintro ⟨hx | hx, _⟩ <;>
      · have h01 : (1 : ℚ) = 0 := hx false
        exact one_ne_zero h01
  have hxy : IsLocal x y := ⟨Or.inr fun _ ↦ rfl, Or.inl fun _ ↦ rfl⟩
  refine ⟨x, y, hnot, hxy, ?_⟩
  intro hzero
  have heval : lmul x y hxy (true, true) = (0 : ℚ) := congrFun hzero (true, true)
  change (x * y) (true, true) = 0 at heval
  simp [x, y] at heval

end Witnesses

end Locality
