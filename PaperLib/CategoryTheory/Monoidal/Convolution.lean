module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_
public import Mathlib.CategoryTheory.Monoidal.Conv
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Internal Convolution Algebras, Antipodes, and Cartesian Group-Hopf Equivalence

Given a comonoid `M` and a monoid `N` in a monoidal category `C`, Mathlib's
`CategoryTheory.Conv M N` equips `M ⟶ N` with Sweedler's convolution product
`f * g = Δ[M] ≫ f ▷ M ≫ N ◁ g ≫ μ[N]` and identity `1 = ε[M] ≫ η[N]`. We establish:

1. **Carrier boundary, variance, commutativity, and linear promotions**: equivalence
   `(M ⟶ N) ≃ Conv M N` (`Conv.ofHom`, `Conv.asHom`), variance monoid homomorphisms (`Conv.mapLeft`,
   `Conv.mapRight`, `Conv.bimap`), braided commutativity (`Conv.instIsMulCommutative`), and
   diamond-free `Ring` and `Algebra R` promotions on `Conv M N`.
2. **Hopf antipodes, uniqueness, cocommutative involutivity, and braided functoriality**:
   `BimonObj.HasAntipode`, equivalence with `HopfObj` (`Conv.unitOfHopfObj`,
   `BimonObj.HasAntipode.hopfObj`, `BimonObj.nonempty_hopfObj_iff_hasAntipode`), uniqueness
   (`HopfObj.antipode_unique`, `HopfObj.ext_of_toBimonObj`), cocommutative involutivity
   `𝒮[A] ≫ 𝒮[A] = 𝟙 A`, and braided pushforward (`Functor.bimonObj`, `Functor.mapBimon`,
   `Functor.hopfObj`, `Functor.mapHopf`).
3. **Cartesian equivalences and `Type 0` separation**: `MonObj.cartesianBimonObj`,
   `BimonObj.eq_cartesianBimonObj`, `Bimon.cartesianEquivMon`, `GrpObj.cartesianHopfObj`,
   `HopfObj.cartesianGrpObj`, `Hopf.cartesianEquivGrp`, and `Multiplicative ℕ` vs
   `Multiplicative ℤ` separation witnesses.

## Main declarations

* `CategoryTheory.Conv.ofHom`, `CategoryTheory.Conv.asHom`,
  `CategoryTheory.Conv.mapLeft`, `CategoryTheory.Conv.mapRight`, `CategoryTheory.Conv.bimap`,
  `CategoryTheory.Conv.instIsMulCommutative`, `CategoryTheory.Conv.mul_comm`,
  `CategoryTheory.Conv.instAddCommGroup`, `CategoryTheory.Conv.asHomAddEquiv`,
  `CategoryTheory.Conv.instRing`, `CategoryTheory.Conv.mapLeftRingHom`,
  `CategoryTheory.Conv.mapRightRingHom`, `CategoryTheory.Conv.bimapRingHom`,
  `CategoryTheory.Conv.instModule`, `CategoryTheory.Conv.asHomLinearEquiv`,
  `CategoryTheory.Conv.instAlgebra`, `CategoryTheory.Conv.mapLeftAlgHom`,
  `CategoryTheory.Conv.mapRightAlgHom`, `CategoryTheory.Conv.bimapAlgHom`.
* `CategoryTheory.BimonObj.HasAntipode`, `CategoryTheory.BimonObj.hasAntipode_iff`,
  `CategoryTheory.Conv.unitOfHopfObj`, `CategoryTheory.HopfObj.isUnit_ofHom_id`,
  `CategoryTheory.HopfObj.hasAntipode`, `CategoryTheory.BimonObj.HasAntipode.hopfObj`,
  `CategoryTheory.BimonObj.nonempty_hopfObj_iff_hasAntipode`,
  `CategoryTheory.HopfObj.antipode_unique`, `CategoryTheory.HopfObj.ext_of_toBimonObj`,
  `CategoryTheory.HopfObj.antipode_antipode_of_cocomm`,
  `CategoryTheory.HopfObj.antipode_antipode_of_isCommComonObj`, `CategoryTheory.Functor.bimonObj`,
  `CategoryTheory.Functor.mapBimon`, `CategoryTheory.Functor.hopfObj`,
  `CategoryTheory.Functor.mapHopf`.
* `CategoryTheory.MonObj.cartesianBimonObj`, `CategoryTheory.BimonObj.eq_cartesianBimonObj`,
  `CategoryTheory.Bimon.cartesianEquivMon`, `CategoryTheory.BimonObj.hasAntipode_cartesian_iff`,
  `CategoryTheory.GrpObj.cartesianHopfObj`, `CategoryTheory.HopfObj.cartesianGrpObj`,
  `CategoryTheory.Hopf.toGrp`, `CategoryTheory.Grp.toHopf`, `CategoryTheory.Hopf.cartesianEquivGrp`,
  `CategoryTheory.instMonObjMultiplicativeNat`, `CategoryTheory.instBimonObjMultiplicativeNat`,
  `CategoryTheory.BimonObj.nontrivial_multiplicative_nat`,
  `CategoryTheory.BimonObj.not_hasAntipode_multiplicative_nat`,
  `CategoryTheory.instGrpObjMultiplicativeInt`, `CategoryTheory.instHopfObjMultiplicativeInt`,
  `CategoryTheory.HopfObj.nontrivial_multiplicative_int`,
  `CategoryTheory.HopfObj.hasAntipode_multiplicative_int`,
  `CategoryTheory.HopfObj.antipode_multiplicative_int_ne_id`.

## References

* José Manuel Fernández Vilaboa, Ramón González Rodríguez, Brais Ramos Pérez, Ana Belén
  Rodríguez Raposo, *Modules over invertible 1-cocycles*, arXiv:2311.05233 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory
open MonoidalCategory MonObj ComonObj HopfObj CartesianMonoidalCategory

/-! ### 1. Carrier Boundary, Variance, Commutativity, and Linear Promotions on `Conv` -/

namespace Conv
section Carrier
variable {C : Type u₁} [Category.{v₁} C]

/-- Canonical equivalence `(M ⟶ N) ≃ Conv M N` wrapping a morphism in `C` as an element of the
internal convolution carrier `Conv M N`. -/
def ofHom {M N : C} : (M ⟶ N) ≃ Conv M N := ⟨Conv.mk, Conv.hom, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical equivalence `Conv M N ≃ (M ⟶ N)` extracting the underlying morphism in `C`. -/
def asHom {M N : C} : Conv M N ≃ (M ⟶ N) := ofHom.symm

/-- Definitional unfolding of `Conv.ofHom`. -/
lemma ofHom_def {M N : C} :
    (ofHom : (M ⟶ N) ≃ Conv M N) = ⟨Conv.mk, Conv.hom, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Definitional unfolding of `Conv.asHom` as `Conv.ofHom.symm`. -/
lemma asHom_def {M N : C} : (asHom : Conv M N ≃ (M ⟶ N)) = ofHom.symm := rfl

/-- The underlying morphism of `Conv.ofHom f` is `f`. -/
@[simp, grind =] lemma ofHom_hom {M N : C} (f : M ⟶ N) : (ofHom f).hom = f := rfl

/-- `Conv.asHom x` coincides definitionally with Mathlib's projection `x.hom`. -/
lemma asHom_eq_hom {M N : C} (x : Conv M N) : asHom x = x.hom := rfl

/-- Extracting the morphism from `Conv.ofHom f` recovers `f`. -/
@[simp, grind =] lemma asHom_ofHom {M N : C} (f : M ⟶ N) : asHom (ofHom f) = f := rfl

/-- Wrapping `Conv.asHom x` back into `Conv M N` recovers `x`. -/
@[simp, grind =] lemma ofHom_asHom {M N : C} (x : Conv M N) : ofHom (asHom x) = x := rfl

section MonoidAPI
variable [MonoidalCategory C] {M N : C} [ComonObj M] [MonObj N]

/-- The convolution identity `1 : Conv M N` has underlying morphism `ε[M] ≫ η[N]`. -/
@[simp, grind =] lemma asHom_one : asHom (1 : Conv M N) = ε[M] ≫ η[N] := one_hom

/-- The convolution product `x * y` has underlying morphism
`Δ[M] ≫ asHom x ▷ M ≫ N ◁ asHom y ≫ μ[N]`. -/
@[simp, grind =]
lemma asHom_mul (x y : Conv M N) : asHom (x * y) = Δ[M] ≫ asHom x ▷ M ≫ N ◁ asHom y ≫ μ[N] :=
  mul_hom x y

/-- Tensor-product form of convolution multiplication:
`(x * y).hom = Δ[M] ≫ (x.hom ⊗ₘ y.hom) ≫ μ[N]`. -/
lemma mul_hom_eq_tensorHom (x y : Conv M N) :
    (x * y).hom = Δ[M] ≫ (x.hom ⊗ₘ y.hom) ≫ μ[N] := by rw [mul_hom, tensorHom_def_assoc]

/-- Tensor-product form of convolution multiplication:
`asHom (x * y) = Δ[M] ≫ (asHom x ⊗ₘ asHom y) ≫ μ[N]`. -/
lemma asHom_mul_eq_tensorHom (x y : Conv M N) :
    asHom (x * y) = Δ[M] ≫ (asHom x ⊗ₘ asHom y) ≫ μ[N] := mul_hom_eq_tensorHom x y
end MonoidAPI
end Carrier

section Variance
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Contravariant pullback on convolution monoids along a comonoid morphism `h : M₁ ⟶ M₂`. -/
def mapLeft {M₁ M₂ : C} [ComonObj M₁] [ComonObj M₂] (h : M₁ ⟶ M₂) [IsComonHom h]
    (N : C) [MonObj N] : Conv M₂ N →* Conv M₁ N where
  toFun x := ofHom (h ≫ asHom x)
  map_one' := by ext; simp [asHom_eq_hom]
  map_mul' x y := by
    ext
    rw [ofHom_hom, asHom_mul_eq_tensorHom, mul_hom_eq_tensorHom, ofHom_hom, ofHom_hom,
      asHom_eq_hom, asHom_eq_hom, IsComonHom.hom_comul_assoc, tensorHom_comp_tensorHom_assoc]

/-- Definitional unfolding of `Conv.mapLeft h N`. -/
lemma mapLeft_def {M₁ M₂ : C} [ComonObj M₁] [ComonObj M₂] (h : M₁ ⟶ M₂) [IsComonHom h]
    (N : C) [MonObj N] :
    mapLeft h N =
      ⟨⟨fun x ↦ ofHom (h ≫ asHom x), (mapLeft h N).map_one'⟩, (mapLeft h N).map_mul'⟩ := rfl

/-- Underlying morphism of `Conv.mapLeft h N x` is precomposition `h ≫ x.hom`. -/
@[simp, grind =]
lemma mapLeft_hom {M₁ M₂ : C} [ComonObj M₁] [ComonObj M₂] (h : M₁ ⟶ M₂) [IsComonHom h]
    (N : C) [MonObj N] (x : Conv M₂ N) : (mapLeft h N x).hom = h ≫ x.hom := rfl

/-- Underlying morphism of `Conv.mapLeft h N x` is precomposition `h ≫ asHom x`. -/
@[simp, grind =]
lemma asHom_mapLeft {M₁ M₂ : C} [ComonObj M₁] [ComonObj M₂] (h : M₁ ⟶ M₂) [IsComonHom h]
    (N : C) [MonObj N] (x : Conv M₂ N) : asHom (mapLeft h N x) = h ≫ asHom x := rfl

/-- Action of `Conv.mapLeft h N` on `Conv.ofHom f`. -/
@[simp, grind =]
lemma mapLeft_ofHom {M₁ M₂ : C} [ComonObj M₁] [ComonObj M₂] (h : M₁ ⟶ M₂) [IsComonHom h]
    (N : C) [MonObj N] (f : M₂ ⟶ N) : mapLeft h N (ofHom f) = ofHom (h ≫ f) := rfl

/-- Contravariant identity law `(𝟙 M)^* = id` on `Conv M N`. -/
@[simp, grind =] theorem mapLeft_id (M N : C) [ComonObj M] [MonObj N] :
    mapLeft (𝟙 M) N = MonoidHom.id (Conv M N) := by ext x : 2; exact Category.id_comp x.hom

/-- Contravariant composition law `(h₁ ≫ h₂)^* = h₁^* ∘ h₂^*` on `Conv`. -/
@[simp, grind =] theorem mapLeft_comp {M₁ M₂ M₃ : C} [ComonObj M₁] [ComonObj M₂] [ComonObj M₃]
    (h₁ : M₁ ⟶ M₂) (h₂ : M₂ ⟶ M₃) [IsComonHom h₁] [IsComonHom h₂] (N : C) [MonObj N] :
    mapLeft (h₁ ≫ h₂) N = (mapLeft h₁ N).comp (mapLeft h₂ N) := by
  ext x : 2; exact Category.assoc h₁ h₂ x.hom

/-- Covariant pushforward on convolution monoids along a monoid morphism `k : N₁ ⟶ N₂`. -/
def mapRight (M : C) [ComonObj M] {N₁ N₂ : C} [MonObj N₁] [MonObj N₂]
    (k : N₁ ⟶ N₂) [IsMonHom k] : Conv M N₁ →* Conv M N₂ where
  toFun x := ofHom (asHom x ≫ k)
  map_one' := by ext; simp [asHom_eq_hom]
  map_mul' x y := by
    ext
    rw [ofHom_hom, asHom_mul_eq_tensorHom, mul_hom_eq_tensorHom, ofHom_hom, ofHom_hom,
      asHom_eq_hom, asHom_eq_hom, Category.assoc, Category.assoc, IsMonHom.mul_hom,
      tensorHom_comp_tensorHom_assoc]

/-- Definitional unfolding of `Conv.mapRight M k`. -/
lemma mapRight_def (M : C) [ComonObj M] {N₁ N₂ : C} [MonObj N₁] [MonObj N₂]
    (k : N₁ ⟶ N₂) [IsMonHom k] :
    mapRight M k =
      ⟨⟨fun x ↦ ofHom (asHom x ≫ k), (mapRight M k).map_one'⟩, (mapRight M k).map_mul'⟩ := rfl

/-- Underlying morphism of `Conv.mapRight M k x` is postcomposition `x.hom ≫ k`. -/
@[simp, grind =] lemma mapRight_hom (M : C) [ComonObj M] {N₁ N₂ : C} [MonObj N₁] [MonObj N₂]
    (k : N₁ ⟶ N₂) [IsMonHom k] (x : Conv M N₁) : (mapRight M k x).hom = x.hom ≫ k := rfl

/-- Underlying morphism of `Conv.mapRight M k x` is postcomposition `asHom x ≫ k`. -/
@[simp, grind =] lemma asHom_mapRight (M : C) [ComonObj M] {N₁ N₂ : C} [MonObj N₁] [MonObj N₂]
    (k : N₁ ⟶ N₂) [IsMonHom k] (x : Conv M N₁) : asHom (mapRight M k x) = asHom x ≫ k := rfl

/-- Action of `Conv.mapRight M k` on `Conv.ofHom f`. -/
@[simp, grind =] lemma mapRight_ofHom (M : C) [ComonObj M] {N₁ N₂ : C} [MonObj N₁] [MonObj N₂]
    (k : N₁ ⟶ N₂) [IsMonHom k] (f : M ⟶ N₁) : mapRight M k (ofHom f) = ofHom (f ≫ k) := rfl

/-- Covariant identity law `(𝟙 N)_* = id` on `Conv M N`. -/
@[simp, grind =] theorem mapRight_id (M N : C) [ComonObj M] [MonObj N] :
    mapRight M (𝟙 N) = MonoidHom.id (Conv M N) := by ext x : 2; exact Category.comp_id x.hom

/-- Covariant composition law `(k₁ ≫ k₂)_* = (k₂)_* ∘ (k₁)_*` on `Conv`. -/
@[simp, grind =]
theorem mapRight_comp (M : C) [ComonObj M] {N₁ N₂ N₃ : C} [MonObj N₁] [MonObj N₂] [MonObj N₃]
    (k₁ : N₁ ⟶ N₂) (k₂ : N₂ ⟶ N₃) [IsMonHom k₁] [IsMonHom k₂] :
    mapRight M (k₁ ≫ k₂) = (mapRight M k₂).comp (mapRight M k₁) := by
  ext x : 2; exact (Category.assoc x.hom k₁ k₂).symm

/-- Bifunctorial convolution monoid homomorphism `Conv M₂ N₁ →* Conv M₁ N₂` induced by a comonoid
morphism `h : M₁ ⟶ M₂` and a monoid morphism `k : N₁ ⟶ N₂`. -/
def bimap {M₁ M₂ N₁ N₂ : C} [ComonObj M₁] [ComonObj M₂] [MonObj N₁] [MonObj N₂]
    (h : M₁ ⟶ M₂) [IsComonHom h] (k : N₁ ⟶ N₂) [IsMonHom k] : Conv M₂ N₁ →* Conv M₁ N₂ :=
  (mapRight M₁ k).comp (mapLeft h N₁)

/-- Definitional unfolding of `Conv.bimap h k` as `(mapRight M₁ k).comp (mapLeft h N₁)`. -/
lemma bimap_def {M₁ M₂ N₁ N₂ : C} [ComonObj M₁] [ComonObj M₂] [MonObj N₁] [MonObj N₂]
    (h : M₁ ⟶ M₂) [IsComonHom h] (k : N₁ ⟶ N₂) [IsMonHom k] :
    bimap h k = (mapRight M₁ k).comp (mapLeft h N₁) := rfl

/-- Underlying morphism of `Conv.bimap h k x` is `(h ≫ x.hom) ≫ k`. -/
@[simp, grind =]
lemma bimap_hom {M₁ M₂ N₁ N₂ : C} [ComonObj M₁] [ComonObj M₂] [MonObj N₁] [MonObj N₂]
    (h : M₁ ⟶ M₂) [IsComonHom h] (k : N₁ ⟶ N₂) [IsMonHom k] (x : Conv M₂ N₁) :
    (bimap h k x).hom = (h ≫ x.hom) ≫ k := rfl

/-- Underlying morphism of `Conv.bimap h k x` is `(h ≫ asHom x) ≫ k`. -/
@[simp, grind =]
lemma asHom_bimap {M₁ M₂ N₁ N₂ : C} [ComonObj M₁] [ComonObj M₂] [MonObj N₁] [MonObj N₂]
    (h : M₁ ⟶ M₂) [IsComonHom h] (k : N₁ ⟶ N₂) [IsMonHom k] (x : Conv M₂ N₁) :
    asHom (bimap h k x) = (h ≫ asHom x) ≫ k := rfl

/-- Action of `Conv.bimap h k` on `Conv.ofHom f`. -/
@[simp, grind =]
lemma bimap_ofHom {M₁ M₂ N₁ N₂ : C} [ComonObj M₁] [ComonObj M₂] [MonObj N₁] [MonObj N₂]
    (h : M₁ ⟶ M₂) [IsComonHom h] (k : N₁ ⟶ N₂) [IsMonHom k] (f : M₂ ⟶ N₁) :
    bimap h k (ofHom f) = ofHom ((h ≫ f) ≫ k) := rfl

/-- Bifunctorial identity law `Conv(𝟙 M, 𝟙 N) = id`. -/
@[simp, grind =] theorem bimap_id (M N : C) [ComonObj M] [MonObj N] :
    bimap (𝟙 M) (𝟙 N) = MonoidHom.id (Conv M N) := by
  rw [bimap_def, mapRight_id, mapLeft_id, MonoidHom.id_comp]

/-- Bifunctorial composition law `Conv(h₁ ≫ h₂, k₁ ≫ k₂) = Conv(h₁, k₂) ∘ Conv(h₂, k₁)`. -/
@[simp, grind =]
theorem bimap_comp {M₁ M₂ M₃ N₁ N₂ N₃ : C} [ComonObj M₁] [ComonObj M₂] [ComonObj M₃]
    [MonObj N₁] [MonObj N₂] [MonObj N₃]
    (h₁ : M₁ ⟶ M₂) (h₂ : M₂ ⟶ M₃) [IsComonHom h₁] [IsComonHom h₂]
    (k₁ : N₁ ⟶ N₂) (k₂ : N₂ ⟶ N₃) [IsMonHom k₁] [IsMonHom k₂] :
    bimap (h₁ ≫ h₂) (k₁ ≫ k₂) = (bimap h₁ k₂).comp (bimap h₂ k₁) := by ext x : 2; simp
end Variance

section Commutativity
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {M N : C} [ComonObj M] [IsCommComonObj M] [MonObj N] [IsCommMonObj N]

/-- When `C` is braided, `M` is cocommutative, and `N` is commutative, Sweedler's convolution on
`Conv M N` is commutative, stated via `IsMulCommutative` to avoid any `Monoid` diamond. -/
instance instIsMulCommutative : IsMulCommutative (Conv M N) where
  is_comm := ⟨fun x y ↦ by
    ext
    rw [mul_hom_eq_tensorHom, mul_hom_eq_tensorHom]
    nth_rw 1 [← IsCommComonObj.comul_comm M]
    rw [Category.assoc, ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]⟩

/-- Convolution on `Conv M N` is commutative when `M` is cocommutative and `N` is commutative. -/
theorem mul_comm (x y : Conv M N) : x * y = y * x :=
  (instIsMulCommutative (M := M) (N := N)).is_comm.comm x y
end Commutativity

section Preadditive
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]

/-- Morphism addition on `M ⟶ N` equips `Conv M N` with an `AddCommGroup` structure in any
preadditive category `C`. -/
instance instAddCommGroup {M N : C} : AddCommGroup (Conv M N) :=
  (asHom (M := M) (N := N)).addCommGroup

/-- Additive equivalence `Conv M N ≃+ (M ⟶ N)` in a preadditive category. -/
def asHomAddEquiv {M N : C} : Conv M N ≃+ (M ⟶ N) := (asHom (M := M) (N := N)).addEquiv

/-- Definitional unfolding of `Conv.asHomAddEquiv`. -/
lemma asHomAddEquiv_def {M N : C} :
    (asHomAddEquiv : Conv M N ≃+ (M ⟶ N)) = (asHom (M := M) (N := N)).addEquiv := rfl

/-- Forward application of `Conv.asHomAddEquiv` agrees with `Conv.asHom`. -/
@[simp, grind =] lemma asHomAddEquiv_apply {M N : C} (x : Conv M N) :
    asHomAddEquiv x = asHom x := rfl

/-- Inverse application of `Conv.asHomAddEquiv` agrees with `Conv.ofHom`. -/
@[simp, grind =] lemma asHomAddEquiv_symm_apply {M N : C} (f : M ⟶ N) :
    asHomAddEquiv.symm f = ofHom f := rfl

/-- The underlying morphism of `0 : Conv M N` is `0`. -/
@[simp, grind =] lemma zero_hom {M N : C} : (0 : Conv M N).hom = 0 := rfl

/-- `Conv.asHom` preserves zero. -/
@[simp, grind =] lemma asHom_zero {M N : C} : asHom (0 : Conv M N) = 0 := rfl

/-- `Conv.ofHom` preserves zero. -/
@[simp, grind =] lemma ofHom_zero {M N : C} : ofHom (0 : M ⟶ N) = 0 := rfl

/-- The underlying morphism of `x + y` is `x.hom + y.hom`. -/
@[simp, grind =] lemma add_hom {M N : C} (x y : Conv M N) :
    (x + y).hom = x.hom + y.hom := rfl

/-- `Conv.asHom` preserves addition. -/
@[simp, grind =] lemma asHom_add {M N : C} (x y : Conv M N) :
    asHom (x + y) = asHom x + asHom y := rfl

/-- `Conv.ofHom` preserves addition. -/
@[simp, grind =] lemma ofHom_add {M N : C} (f g : M ⟶ N) :
    ofHom (f + g) = ofHom f + ofHom g := rfl

/-- The underlying morphism of `-x` is `-x.hom`. -/
@[simp, grind =] lemma neg_hom {M N : C} (x : Conv M N) : (-x).hom = -x.hom := rfl

/-- `Conv.asHom` preserves negation. -/
@[simp, grind =] lemma asHom_neg {M N : C} (x : Conv M N) : asHom (-x) = -asHom x := rfl

/-- `Conv.ofHom` preserves negation. -/
@[simp, grind =] lemma ofHom_neg {M N : C} (f : M ⟶ N) : ofHom (-f) = -ofHom f := rfl

/-- The underlying morphism of `x - y` is `x.hom - y.hom`. -/
@[simp, grind =] lemma sub_hom {M N : C} (x y : Conv M N) :
    (x - y).hom = x.hom - y.hom := rfl

/-- `Conv.asHom` preserves subtraction. -/
@[simp, grind =] lemma asHom_sub {M N : C} (x y : Conv M N) :
    asHom (x - y) = asHom x - asHom y := rfl

/-- `Conv.ofHom` preserves subtraction. -/
@[simp, grind =] lemma ofHom_sub {M N : C} (f g : M ⟶ N) :
    ofHom (f - g) = ofHom f - ofHom g := rfl

/-- The underlying morphism of `n • x` is `n • x.hom`. -/
@[simp, grind =] lemma nsmul_hom {M N : C} (n : ℕ) (x : Conv M N) :
    (n • x).hom = n • x.hom := rfl

/-- `Conv.asHom` preserves natural-number scalar multiplication. -/
@[simp, grind =] lemma asHom_nsmul {M N : C} (n : ℕ) (x : Conv M N) :
    asHom (n • x) = n • asHom x := rfl

/-- The underlying morphism of `z • x` is `z • x.hom`. -/
@[simp, grind =] lemma zsmul_hom {M N : C} (z : ℤ) (x : Conv M N) :
    (z • x).hom = z • x.hom := rfl

/-- `Conv.asHom` preserves integer scalar multiplication. -/
@[simp, grind =] lemma asHom_zsmul {M N : C} (z : ℤ) (x : Conv M N) :
    asHom (z • x) = z • asHom x := rfl

section PreadditiveMonoidal
variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- In a preadditive monoidal category, morphism addition and Sweedler convolution equip `Conv M N`
with an associative unital ring structure sharing the exact `Monoid` and `AddCommGroup` instances
already on `Conv M N`. -/
instance instRing {M N : C} [ComonObj M] [MonObj N] : Ring (Conv M N) where
  __ := (inferInstance : AddCommGroup (Conv M N))
  __ := (inferInstance : Monoid (Conv M N))
  zero_mul x := by ext; simp
  mul_zero x := by ext; simp
  left_distrib x y z := by ext; simp
  right_distrib x y z := by ext; simp

/-- Underlying morphism of the natural-number cast `(n : Conv M N)` is `n • (ε[M] ≫ η[N])`. -/
@[simp, grind =] lemma asHom_natCast {M N : C} [ComonObj M] [MonObj N] (n : ℕ) :
    asHom (n : Conv M N) = n • (ε[M] ≫ η[N]) := by rw [← nsmul_one, asHom_nsmul, asHom_one]

/-- Underlying morphism of the integer cast `(z : Conv M N)` is `z • (ε[M] ≫ η[N])`. -/
@[simp, grind =] lemma asHom_intCast {M N : C} [ComonObj M] [MonObj N] (z : ℤ) :
    asHom (z : Conv M N) = z • (ε[M] ≫ η[N]) := by rw [← zsmul_one, asHom_zsmul, asHom_one]

/-- Contravariant pullback along `h : M₁ ⟶ M₂` promoted to a ring homomorphism. -/
def mapLeftRingHom {M₁ M₂ : C} [ComonObj M₁] [ComonObj M₂] (h : M₁ ⟶ M₂) [IsComonHom h]
    (N : C) [MonObj N] : Conv M₂ N →+* Conv M₁ N where
  __ := mapLeft h N
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- The underlying monoid homomorphism of `Conv.mapLeftRingHom h N` is `Conv.mapLeft h N`. -/
lemma mapLeftRingHom_def {M₁ M₂ : C} [ComonObj M₁] [ComonObj M₂] (h : M₁ ⟶ M₂) [IsComonHom h]
    (N : C) [MonObj N] : (mapLeftRingHom h N).toMonoidHom = mapLeft h N := rfl

/-- Applying `Conv.mapLeftRingHom h N` agrees with `Conv.mapLeft h N`. -/
@[simp, grind =]
lemma mapLeftRingHom_apply {M₁ M₂ : C} [ComonObj M₁] [ComonObj M₂] (h : M₁ ⟶ M₂) [IsComonHom h]
    (N : C) [MonObj N] (x : Conv M₂ N) : mapLeftRingHom h N x = mapLeft h N x := rfl

/-- Contravariant identity law for `Conv.mapLeftRingHom`. -/
@[simp, grind =] theorem mapLeftRingHom_id (M N : C) [ComonObj M] [MonObj N] :
    mapLeftRingHom (𝟙 M) N = RingHom.id (Conv M N) := by ext x : 2; exact Category.id_comp x.hom

/-- Contravariant composition law for `Conv.mapLeftRingHom`. -/
@[simp, grind =]
theorem mapLeftRingHom_comp {M₁ M₂ M₃ : C} [ComonObj M₁] [ComonObj M₂] [ComonObj M₃]
    (h₁ : M₁ ⟶ M₂) (h₂ : M₂ ⟶ M₃) [IsComonHom h₁] [IsComonHom h₂] (N : C) [MonObj N] :
    mapLeftRingHom (h₁ ≫ h₂) N = (mapLeftRingHom h₁ N).comp (mapLeftRingHom h₂ N) := by
  ext x : 2; exact Category.assoc h₁ h₂ x.hom

/-- Covariant pushforward along `k : N₁ ⟶ N₂` promoted to a ring homomorphism. -/
def mapRightRingHom (M : C) [ComonObj M] {N₁ N₂ : C} [MonObj N₁] [MonObj N₂]
    (k : N₁ ⟶ N₂) [IsMonHom k] : Conv M N₁ →+* Conv M N₂ where
  __ := mapRight M k
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- The underlying monoid homomorphism of `Conv.mapRightRingHom M k` is `Conv.mapRight M k`. -/
lemma mapRightRingHom_def (M : C) [ComonObj M] {N₁ N₂ : C} [MonObj N₁] [MonObj N₂]
    (k : N₁ ⟶ N₂) [IsMonHom k] : (mapRightRingHom M k).toMonoidHom = mapRight M k := rfl

/-- Applying `Conv.mapRightRingHom M k` agrees with `Conv.mapRight M k`. -/
@[simp, grind =]
lemma mapRightRingHom_apply (M : C) [ComonObj M] {N₁ N₂ : C} [MonObj N₁] [MonObj N₂]
    (k : N₁ ⟶ N₂) [IsMonHom k] (x : Conv M N₁) : mapRightRingHom M k x = mapRight M k x := rfl

/-- Covariant identity law for `Conv.mapRightRingHom`. -/
@[simp, grind =] theorem mapRightRingHom_id (M N : C) [ComonObj M] [MonObj N] :
    mapRightRingHom M (𝟙 N) = RingHom.id (Conv M N) := by
  ext x : 2; exact Category.comp_id x.hom

/-- Covariant composition law for `Conv.mapRightRingHom`. -/
@[simp, grind =] theorem mapRightRingHom_comp (M : C) [ComonObj M] {N₁ N₂ N₃ : C}
    [MonObj N₁] [MonObj N₂] [MonObj N₃]
    (k₁ : N₁ ⟶ N₂) (k₂ : N₂ ⟶ N₃) [IsMonHom k₁] [IsMonHom k₂] :
    mapRightRingHom M (k₁ ≫ k₂) = (mapRightRingHom M k₂).comp (mapRightRingHom M k₁) := by
  ext x : 2; exact (Category.assoc x.hom k₁ k₂).symm

/-- Bifunctorial convolution transport promoted to a ring homomorphism. -/
def bimapRingHom {M₁ M₂ N₁ N₂ : C} [ComonObj M₁] [ComonObj M₂] [MonObj N₁] [MonObj N₂]
    (h : M₁ ⟶ M₂) [IsComonHom h] (k : N₁ ⟶ N₂) [IsMonHom k] : Conv M₂ N₁ →+* Conv M₁ N₂ :=
  (mapRightRingHom M₁ k).comp (mapLeftRingHom h N₁)

/-- Definitional unfolding of `Conv.bimapRingHom h k`. -/
lemma bimapRingHom_def {M₁ M₂ N₁ N₂ : C} [ComonObj M₁] [ComonObj M₂] [MonObj N₁] [MonObj N₂]
    (h : M₁ ⟶ M₂) [IsComonHom h] (k : N₁ ⟶ N₂) [IsMonHom k] :
    bimapRingHom h k = (mapRightRingHom M₁ k).comp (mapLeftRingHom h N₁) := rfl

/-- Applying `Conv.bimapRingHom h k` agrees with `Conv.bimap h k`. -/
@[simp, grind =]
lemma bimapRingHom_apply {M₁ M₂ N₁ N₂ : C} [ComonObj M₁] [ComonObj M₂] [MonObj N₁] [MonObj N₂]
    (h : M₁ ⟶ M₂) [IsComonHom h] (k : N₁ ⟶ N₂) [IsMonHom k] (x : Conv M₂ N₁) :
    bimapRingHom h k x = bimap h k x := rfl

/-- Bifunctorial identity law for `Conv.bimapRingHom`. -/
@[simp, grind =] theorem bimapRingHom_id (M N : C) [ComonObj M] [MonObj N] :
    bimapRingHom (𝟙 M) (𝟙 N) = RingHom.id (Conv M N) := by ext x : 2; simp

/-- Bifunctorial composition law for `Conv.bimapRingHom`. -/
@[simp, grind =]
theorem bimapRingHom_comp {M₁ M₂ M₃ N₁ N₂ N₃ : C} [ComonObj M₁] [ComonObj M₂] [ComonObj M₃]
    [MonObj N₁] [MonObj N₂] [MonObj N₃]
    (h₁ : M₁ ⟶ M₂) (h₂ : M₂ ⟶ M₃) [IsComonHom h₁] [IsComonHom h₂]
    (k₁ : N₁ ⟶ N₂) (k₂ : N₂ ⟶ N₃) [IsMonHom k₁] [IsMonHom k₂] :
    bimapRingHom (h₁ ≫ h₂) (k₁ ≫ k₂) = (bimapRingHom h₁ k₂).comp (bimapRingHom h₂ k₁) := by
  ext x : 2; simp
end PreadditiveMonoidal
end Preadditive

section Linear
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]

section Module
variable {R : Type w} [Semiring R] [Linear R C]

/-- Scalar multiplication on `M ⟶ N` equips `Conv M N` with an `R`-module structure. -/
instance instModule {M N : C} : Module R (Conv M N) :=
  AddEquiv.module R (asHomAddEquiv (M := M) (N := N))

/-- The underlying morphism of `r • x` is `r • x.hom`. -/
@[simp, grind =] lemma smul_hom {M N : C} (r : R) (x : Conv M N) :
    (r • x).hom = r • x.hom := rfl

/-- `Conv.asHom` preserves scalar multiplication by `R`. -/
@[simp, grind =] lemma asHom_smul {M N : C} (r : R) (x : Conv M N) :
    asHom (r • x) = r • asHom x := rfl

/-- `Conv.ofHom` preserves scalar multiplication by `R`. -/
@[simp, grind =] lemma ofHom_smul {M N : C} (r : R) (f : M ⟶ N) :
    ofHom (r • f) = r • ofHom f := rfl

variable (R) in
/-- `R`-linear equivalence `Conv M N ≃ₗ[R] (M ⟶ N)` in an `R`-linear category. -/
def asHomLinearEquiv {M N : C} : Conv M N ≃ₗ[R] (M ⟶ N) :=
  AddEquiv.linearEquiv R (asHomAddEquiv (M := M) (N := N))

variable (R) in
/-- Definitional unfolding of `Conv.asHomLinearEquiv R`. -/
lemma asHomLinearEquiv_def {M N : C} :
    (asHomLinearEquiv R : Conv M N ≃ₗ[R] (M ⟶ N)) =
      AddEquiv.linearEquiv R (asHomAddEquiv (M := M) (N := N)) := rfl

/-- Forward application of `Conv.asHomLinearEquiv R` agrees with `Conv.asHom`. -/
@[simp, grind =] lemma asHomLinearEquiv_apply {M N : C} (x : Conv M N) :
    asHomLinearEquiv R x = asHom x := rfl

/-- Inverse application of `Conv.asHomLinearEquiv R` agrees with `Conv.ofHom`. -/
@[simp, grind =] lemma asHomLinearEquiv_symm_apply {M N : C} (f : M ⟶ N) :
    (asHomLinearEquiv R).symm f = ofHom f := rfl
end Module

section Algebra
variable {R : Type w} [CommSemiring R] [MonoidalCategory C] [MonoidalPreadditive C]
  [Linear R C] [MonoidalLinear R C]

/-- In an `R`-linear monoidal category over a commutative semiring `R`, `Conv M N` is an
`R`-algebra via `r ↦ r • (ε[M] ≫ η[N])`, constructed via `Algebra.ofModule` so its `Module R`
structure is definitionally `Conv.instModule`. -/
instance instAlgebra {M N : C} [ComonObj M] [MonObj N] : Algebra R (Conv M N) :=
  Algebra.ofModule (fun r x y ↦ by ext; simp) (fun r x y ↦ by ext; simp)

/-- Underlying morphism of `algebraMap R (Conv M N) r` is `r • (ε[M] ≫ η[N])`. -/
@[simp, grind =] lemma algebraMap_hom {M N : C} [ComonObj M] [MonObj N] (r : R) :
    (algebraMap R (Conv M N) r).hom = r • (ε[M] ≫ η[N]) := by
  rw [Algebra.algebraMap_eq_smul_one, smul_hom, one_hom]

/-- Underlying morphism of `algebraMap R (Conv M N) r` is `r • (ε[M] ≫ η[N])`. -/
@[simp, grind =] lemma asHom_algebraMap {M N : C} [ComonObj M] [MonObj N] (r : R) :
    asHom (algebraMap R (Conv M N) r) = r • (ε[M] ≫ η[N]) := algebraMap_hom r

variable (R)

/-- Contravariant pullback along `h : M₁ ⟶ M₂` promoted to an `R`-algebra homomorphism. -/
def mapLeftAlgHom {M₁ M₂ : C} [ComonObj M₁] [ComonObj M₂] (h : M₁ ⟶ M₂) [IsComonHom h]
    (N : C) [MonObj N] : Conv M₂ N →ₐ[R] Conv M₁ N where
  __ := mapLeftRingHom h N
  commutes' r := by ext; simp

/-- The underlying ring homomorphism of `Conv.mapLeftAlgHom R h N` is `Conv.mapLeftRingHom h N`. -/
lemma mapLeftAlgHom_def {M₁ M₂ : C} [ComonObj M₁] [ComonObj M₂] (h : M₁ ⟶ M₂) [IsComonHom h]
    (N : C) [MonObj N] : (mapLeftAlgHom R h N).toRingHom = mapLeftRingHom h N := rfl

/-- Applying `Conv.mapLeftAlgHom R h N` agrees with `Conv.mapLeft h N`. -/
@[simp, grind =]
lemma mapLeftAlgHom_apply {M₁ M₂ : C} [ComonObj M₁] [ComonObj M₂] (h : M₁ ⟶ M₂) [IsComonHom h]
    (N : C) [MonObj N] (x : Conv M₂ N) : mapLeftAlgHom R h N x = mapLeft h N x := rfl

/-- Covariant pushforward along `k : N₁ ⟶ N₂` promoted to an `R`-algebra homomorphism. -/
def mapRightAlgHom (M : C) [ComonObj M] {N₁ N₂ : C} [MonObj N₁] [MonObj N₂]
    (k : N₁ ⟶ N₂) [IsMonHom k] : Conv M N₁ →ₐ[R] Conv M N₂ where
  __ := mapRightRingHom M k
  commutes' r := by ext; simp

/-- The underlying ring homomorphism of `Conv.mapRightAlgHom R M k` is
`Conv.mapRightRingHom M k`. -/
lemma mapRightAlgHom_def (M : C) [ComonObj M] {N₁ N₂ : C} [MonObj N₁] [MonObj N₂]
    (k : N₁ ⟶ N₂) [IsMonHom k] : (mapRightAlgHom R M k).toRingHom = mapRightRingHom M k := rfl

/-- Applying `Conv.mapRightAlgHom R M k` agrees with `Conv.mapRight M k`. -/
@[simp, grind =] lemma mapRightAlgHom_apply (M : C) [ComonObj M] {N₁ N₂ : C} [MonObj N₁] [MonObj N₂]
    (k : N₁ ⟶ N₂) [IsMonHom k] (x : Conv M N₁) : mapRightAlgHom R M k x = mapRight M k x := rfl

/-- Bifunctorial convolution transport promoted to an `R`-algebra homomorphism. -/
def bimapAlgHom {M₁ M₂ N₁ N₂ : C} [ComonObj M₁] [ComonObj M₂] [MonObj N₁] [MonObj N₂]
    (h : M₁ ⟶ M₂) [IsComonHom h] (k : N₁ ⟶ N₂) [IsMonHom k] : Conv M₂ N₁ →ₐ[R] Conv M₁ N₂ :=
  (mapRightAlgHom R M₁ k).comp (mapLeftAlgHom R h N₁)

/-- Definitional unfolding of `Conv.bimapAlgHom R h k`. -/
lemma bimapAlgHom_def {M₁ M₂ N₁ N₂ : C} [ComonObj M₁] [ComonObj M₂] [MonObj N₁] [MonObj N₂]
    (h : M₁ ⟶ M₂) [IsComonHom h] (k : N₁ ⟶ N₂) [IsMonHom k] :
    bimapAlgHom R h k = (mapRightAlgHom R M₁ k).comp (mapLeftAlgHom R h N₁) := rfl

/-- Applying `Conv.bimapAlgHom R h k` agrees with `Conv.bimap h k`. -/
@[simp, grind =]
lemma bimapAlgHom_apply {M₁ M₂ N₁ N₂ : C} [ComonObj M₁] [ComonObj M₂] [MonObj N₁] [MonObj N₂]
    (h : M₁ ⟶ M₂) [IsComonHom h] (k : N₁ ⟶ N₂) [IsMonHom k] (x : Conv M₂ N₁) :
    bimapAlgHom R h k x = bimap h k x := rfl
end Algebra
end Linear
end Conv

/-! ### 2. Antipode Characterization, Uniqueness, Cocommutative Involutivity, and Functoriality -/

section Antipode
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

namespace BimonObj
/-- A bimonoid object `A` in a braided monoidal category `C` admits an antipode when the identity
morphism `Conv.ofHom (𝟙 A)` is a two-sided unit in the convolution monoid `Conv A A`. -/
def HasAntipode (A : C) [BimonObj A] : Prop := IsUnit (Conv.ofHom (𝟙 A) : Conv A A)

/-- Definitional unfolding of `BimonObj.HasAntipode A`. -/
lemma hasAntipode_def (A : C) [BimonObj A] :
    HasAntipode A = IsUnit (Conv.ofHom (𝟙 A) : Conv A A) := rfl

/-- Convolution invertibility of `𝟙 A` is equivalent to the existence of an endomorphism
`s : A ⟶ A` satisfying the left and right Hopf antipode equations. -/
@[simp, grind =] theorem hasAntipode_iff (A : C) [BimonObj A] :
    HasAntipode A ↔
      ∃ s : A ⟶ A,
        Δ[A] ≫ s ▷ A ≫ μ[A] = ε[A] ≫ η[A] ∧ Δ[A] ≫ A ◁ s ≫ μ[A] = ε[A] ≫ η[A] := by
  rw [hasAntipode_def, isUnit_iff_exists]
  refine ⟨fun ⟨u, hr, hl⟩ ↦ ⟨Conv.asHom u, ?_, ?_⟩, fun ⟨s, hl, hr⟩ ↦ ⟨Conv.ofHom s, ?_, ?_⟩⟩
  · simpa [Conv.asHom_mul, Conv.asHom_one] using congrArg Conv.asHom hl
  · simpa [Conv.asHom_mul, Conv.asHom_one] using congrArg Conv.asHom hr
  · ext; simpa [Conv.mul_hom, Conv.one_hom] using hr
  · ext; simpa [Conv.mul_hom, Conv.one_hom] using hl

/-- Extract a `HopfObj A` structure on a bimonoid `A` from a proof of `BimonObj.HasAntipode A`. -/
@[instance_reducible]
noncomputable def HasAntipode.hopfObj {A : C} [BimonObj A] (h : HasAntipode A) : HopfObj A where
  antipode := ((hasAntipode_iff A).mp h).choose
  antipode_left := ((hasAntipode_iff A).mp h).choose_spec.1
  antipode_right := ((hasAntipode_iff A).mp h).choose_spec.2

/-- The underlying `BimonObj A` of `h.hopfObj` is the given bimonoid structure. -/
lemma HasAntipode.hopfObj_toBimonObj {A : C} [BimonObj A] (h : HasAntipode A) :
    h.hopfObj.toBimonObj = ‹BimonObj A› := rfl
end BimonObj

namespace Conv
/-- Explicit convolution unit `(Conv A A)ˣ` with value `𝟙 A` and inverse `𝒮[A]` associated to a
Hopf object `A`. -/
def unitOfHopfObj (A : C) [HopfObj A] : (Conv A A)ˣ :=
  ⟨ofHom (𝟙 A), ofHom 𝒮[A], by ext; simp, by ext; simp⟩

/-- Definitional unfolding of `Conv.unitOfHopfObj A`. -/
lemma unitOfHopfObj_def (A : C) [HopfObj A] :
    unitOfHopfObj A =
      ⟨ofHom (𝟙 A), ofHom 𝒮[A], (unitOfHopfObj A).val_inv, (unitOfHopfObj A).inv_val⟩ := rfl

/-- The underlying element of `Conv.unitOfHopfObj A` is `Conv.ofHom (𝟙 A)`. -/
@[simp, grind =] lemma val_unitOfHopfObj (A : C) [HopfObj A] :
    ((unitOfHopfObj A : (Conv A A)ˣ) : Conv A A) = ofHom (𝟙 A) := rfl

/-- The inverse of `Conv.unitOfHopfObj A` in `Conv A A` is `Conv.ofHom 𝒮[A]`. -/
@[simp, grind =] lemma val_inv_unitOfHopfObj (A : C) [HopfObj A] :
    (((unitOfHopfObj A)⁻¹ : (Conv A A)ˣ) : Conv A A) = ofHom 𝒮[A] := rfl
end Conv

namespace HopfObj
/-- In any Hopf object `A`, `Conv.ofHom (𝟙 A)` is a unit in `Conv A A`. -/
theorem isUnit_ofHom_id (A : C) [HopfObj A] : IsUnit (Conv.ofHom (𝟙 A) : Conv A A) :=
  ⟨Conv.unitOfHopfObj A, rfl⟩

/-- Every Hopf object `A` satisfies `BimonObj.HasAntipode A`. -/
theorem hasAntipode (A : C) [HopfObj A] : BimonObj.HasAntipode A := isUnit_ofHom_id A

/-- Uniqueness of Hopf antipodes on a fixed underlying bimonoid structure: any two `HopfObj A`
instances sharing the same `toBimonObj` have equal antipode morphisms. -/
theorem antipode_unique {A : C} (h₁ h₂ : HopfObj A) (hb : h₁.toBimonObj = h₂.toBimonObj) :
    @HopfObj.antipode C _ _ _ A h₁ = @HopfObj.antipode C _ _ _ A h₂ := by
  let _ : BimonObj A := h₁.toBimonObj
  have hleft :
      Conv.ofHom (@HopfObj.antipode C _ _ _ A h₁) * Conv.ofHom (𝟙 A) = (1 : Conv A A) := by
    ext; simpa [Conv.mul_hom, Conv.one_hom] using @HopfObj.antipode_left C _ _ _ A h₁
  have hright :
      Conv.ofHom (𝟙 A) * Conv.ofHom (@HopfObj.antipode C _ _ _ A h₂) = (1 : Conv A A) := by
    ext; have hr := @HopfObj.antipode_right C _ _ _ A h₂; rw [← hb] at hr
    simpa [Conv.mul_hom, Conv.one_hom] using hr
  exact Conv.ofHom.injective (left_inv_eq_right_inv hleft hright)

/-- Extensionality of `HopfObj A` over its underlying `BimonObj A`: a bimonoid admits at most one
extending `HopfObj` structure. -/
theorem ext_of_toBimonObj {A : C} (h₁ h₂ : HopfObj A) (hb : h₁.toBimonObj = h₂.toBimonObj) :
    h₁ = h₂ := by
  have hs := antipode_unique h₁ h₂ hb
  cases h₁; cases h₂; cases hb; cases hs; rfl

/-- Dual to `HopfObj.antipode_antipode`: if a Hopf object `A` in a braided monoidal category has
cocommutative comultiplication (`Δ[A] ≫ (β_ A A).hom = Δ[A]`), then its antipode is involutive
(`𝒮[A] ≫ 𝒮[A] = 𝟙 A`). -/
theorem antipode_antipode_of_cocomm (A : C) [HopfObj A]
    (cocomm : Δ[A] ≫ (β_ A A).hom = Δ[A]) : 𝒮[A] ≫ 𝒮[A] = 𝟙 A := by
  have hleft : Conv.ofHom (𝟙 A) * Conv.ofHom 𝒮[A] = (1 : Conv A A) :=
    (Conv.unitOfHopfObj A).val_inv
  have hright : Conv.ofHom 𝒮[A] * Conv.ofHom (𝒮[A] ≫ 𝒮[A]) = (1 : Conv A A) := by
    ext
    rw [Conv.mul_hom, Conv.ofHom_hom, Conv.ofHom_hom, Conv.one_hom]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← tensorHom_def_assoc]; nth_rw 1 [← cocomm]
    slice_lhs 1 3 => rw [← antipode_comul A]
    simp
  exact Conv.ofHom.injective (left_inv_eq_right_inv hleft hright).symm

/-- For any cocommutative Hopf object (`[IsCommComonObj A]`), the antipode squares to `𝟙 A`. -/
@[simp, grind =]
theorem antipode_antipode_of_isCommComonObj (A : C) [HopfObj A] [IsCommComonObj A] :
    𝒮[A] ≫ 𝒮[A] = 𝟙 A :=
  antipode_antipode_of_cocomm A (IsCommComonObj.comul_comm A)
end HopfObj

namespace BimonObj
/-- A bimonoid `A` admits a `HopfObj` structure extending its given `BimonObj` structure if and
only if `BimonObj.HasAntipode A` holds. -/
theorem nonempty_hopfObj_iff_hasAntipode (A : C) [BimonObj A] :
    (∃ h : HopfObj A, h.toBimonObj = ‹BimonObj A›) ↔ HasAntipode A :=
  ⟨fun ⟨h, hb⟩ ↦ hb ▸ @HopfObj.hasAntipode C _ _ _ A h,
    fun h ↦ ⟨h.hopfObj, h.hopfObj_toBimonObj⟩⟩
end BimonObj
end Antipode

/-! ### 3. Braided Strong Monoidal Functoriality on `Bimon` and `Hopf` -/

namespace Functor
section BraidedFunctoriality
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided]

/-- A braided strong monoidal functor `F : C ⥤ D` induces a functor `Bimon C ⥤ Bimon D` via its
monoidal lift `F.mapMon : Mon C ⥤ Mon D` followed by `Functor.mapComon`. -/
noncomputable def mapBimon : Bimon C ⥤ Bimon D := F.mapMon.mapComon

/-- Definitional unfolding of `F.mapBimon` as `F.mapMon.mapComon`. -/
lemma mapBimon_def : F.mapBimon = F.mapMon.mapComon := rfl

/-- Underlying object of `F.mapBimon.obj M` is `F.obj M.X.X`. -/
@[simp, grind =] lemma mapBimon_obj_X_X (M : Bimon C) :
    ((F.mapBimon.obj M).X).X = F.obj M.X.X := rfl

/-- Underlying morphism of `F.mapBimon.map f` is `F.map f.hom.hom`. -/
@[simp, grind =] lemma mapBimon_map_hom_hom {M N : Bimon C} (f : M ⟶ N) :
    (F.mapBimon.map f).hom.hom = F.map f.hom.hom := rfl

/-- Pushforward of a `BimonObj A` structure along a braided strong monoidal functor `F : C ⥤ D`,
sharing the canonical `F.monObjObj A` and `Functor.obj.instComonObj A F` fields on `F.obj A`. -/
@[instance_reducible]
noncomputable def bimonObj (A : C) [BimonObj A] : BimonObj (F.obj A) where
  __ := F.monObjObj A
  __ := Functor.obj.instComonObj A F
  mul_comul := BimonObj.mul_comul ((F.mapBimon.obj (Bimon.mk' A)).X.X)
  one_comul := BimonObj.one_comul ((F.mapBimon.obj (Bimon.mk' A)).X.X)
  mul_counit := BimonObj.mul_counit ((F.mapBimon.obj (Bimon.mk' A)).X.X)
  one_counit := BimonObj.one_counit ((F.mapBimon.obj (Bimon.mk' A)).X.X)

/-- The unit of `F.bimonObj A` is `LaxMonoidal.ε F ≫ F.map η[A]`. -/
@[simp, grind =] lemma bimonObj_one (A : C) [BimonObj A] :
    (F.bimonObj A).one = LaxMonoidal.ε F ≫ F.map η[A] := rfl

/-- The multiplication of `F.bimonObj A` is `LaxMonoidal.μ F A A ≫ F.map μ[A]`. -/
@[simp, grind =] lemma bimonObj_mul (A : C) [BimonObj A] :
    (F.bimonObj A).mul = LaxMonoidal.μ F A A ≫ F.map μ[A] := rfl

/-- The counit of `F.bimonObj A` is `F.map ε[A] ≫ OplaxMonoidal.η F`. -/
@[simp, grind =] lemma bimonObj_counit (A : C) [BimonObj A] :
    (F.bimonObj A).counit = F.map ε[A] ≫ OplaxMonoidal.η F := rfl

/-- The comultiplication of `F.bimonObj A` is `F.map Δ[A] ≫ OplaxMonoidal.δ F A A`. -/
@[simp, grind =] lemma bimonObj_comul (A : C) [BimonObj A] :
    (F.bimonObj A).comul = F.map Δ[A] ≫ OplaxMonoidal.δ F A A := rfl

/-- Pushforward of a `HopfObj A` structure along a braided strong monoidal functor `F : C ⥤ D`,
with antipode `F.map 𝒮[A]`. -/
@[instance_reducible]
noncomputable def hopfObj (A : C) [HopfObj A] : HopfObj (F.obj A) :=
  let _ : BimonObj (F.obj A) := F.bimonObj A
  { antipode := F.map 𝒮[A]
    antipode_left := by
      change (F.map Δ[A] ≫ OplaxMonoidal.δ F A A) ≫ F.map 𝒮[A] ▷ F.obj A ≫
        LaxMonoidal.μ F A A ≫ F.map μ[A] =
        (F.map ε[A] ≫ OplaxMonoidal.η F) ≫ LaxMonoidal.ε F ≫ F.map η[A]
      rw [Category.assoc, Category.assoc, LaxMonoidal.μ_natural_left_assoc, Monoidal.δ_μ_assoc,
        ← F.map_comp_assoc, ← F.map_comp, Category.assoc, HopfObj.antipode_left, F.map_comp]
      simp
    antipode_right := by
      change (F.map Δ[A] ≫ OplaxMonoidal.δ F A A) ≫ F.obj A ◁ F.map 𝒮[A] ≫
        LaxMonoidal.μ F A A ≫ F.map μ[A] =
        (F.map ε[A] ≫ OplaxMonoidal.η F) ≫ LaxMonoidal.ε F ≫ F.map η[A]
      rw [Category.assoc, Category.assoc, LaxMonoidal.μ_natural_right_assoc, Monoidal.δ_μ_assoc,
        ← F.map_comp_assoc, ← F.map_comp, Category.assoc, HopfObj.antipode_right, F.map_comp]
      simp }

/-- The antipode of `F.hopfObj A` is `F.map 𝒮[A]`. -/
@[simp, grind =] lemma hopfObj_antipode (A : C) [HopfObj A] :
    (F.hopfObj A).antipode = F.map 𝒮[A] := rfl

/-- The underlying bimonoid structure of `F.hopfObj A` is `F.bimonObj A`. -/
lemma hopfObj_toBimonObj (A : C) [HopfObj A] : (F.hopfObj A).toBimonObj = F.bimonObj A := rfl

/-- A braided strong monoidal functor `F : C ⥤ D` induces a functor `Hopf C ⥤ Hopf D` carrying
each Hopf object `(A, 𝒮[A])` to `(F.obj A, F.map 𝒮[A])`. -/
noncomputable def mapHopf : Hopf C ⥤ Hopf D where
  obj A := let _ : HopfObj (F.obj A.X) := F.hopfObj A.X; { X := F.obj A.X }
  map {A B} f :=
    let _ : HopfObj (F.obj A.X) := F.hopfObj A.X
    let _ : HopfObj (F.obj B.X) := F.hopfObj B.X
    InducedCategory.homMk (F.mapBimon.map f.hom)
  map_id A :=
    let _ : HopfObj (F.obj A.X) := F.hopfObj A.X
    InducedCategory.hom_ext (F.mapBimon.map_id A.toBimon)
  map_comp {A B G} f g :=
    let _ : HopfObj (F.obj A.X) := F.hopfObj A.X
    let _ : HopfObj (F.obj B.X) := F.hopfObj B.X
    let _ : HopfObj (F.obj G.X) := F.hopfObj G.X
    InducedCategory.hom_ext (F.mapBimon.map_comp f.hom g.hom)

/-- Underlying object of `F.mapHopf.obj A` is `F.obj A.X`. -/
@[simp, grind =] lemma mapHopf_obj_X (A : Hopf C) : (F.mapHopf.obj A).X = F.obj A.X := rfl

/-- The antipode on `F.mapHopf.obj A` is `F.map 𝒮[A.X]`. -/
@[simp, grind =] lemma mapHopf_obj_antipode (A : Hopf C) :
    𝒮[(F.mapHopf.obj A).X] = F.map 𝒮[A.X] := rfl

/-- Underlying bimonoid morphism of `F.mapHopf.map f` is `F.mapBimon.map f.hom`. -/
@[simp, grind =] lemma mapHopf_map_hom {A B : Hopf C} (f : A ⟶ B) :
    (F.mapHopf.map f).hom = F.mapBimon.map f.hom := rfl
end BraidedFunctoriality
end Functor

/-! ### 4. Cartesian Bimonoid-Monoid and Hopf-Group Equivalences -/

section Cartesian
private lemma comonObj_ext {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {X : C} {h₁ h₂ : ComonObj X} (hcounit : h₁.counit = h₂.counit) (hcomul : h₁.comul = h₂.comul) :
    h₁ = h₂ := by cases h₁; cases h₂; cases hcounit; cases hcomul; rfl

private lemma bimonObj_ext {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
    {X : C} {h₁ h₂ : BimonObj X}
    (hmon : h₁.toMonObj = h₂.toMonObj) (hcomon : h₁.toComonObj = h₂.toComonObj) :
    h₁ = h₂ := by cases h₁; cases h₂; cases hmon; cases hcomon; rfl

section CartesianObj
variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- In a Cartesian braided monoidal category, every internal monoid `M` carries a canonical
compatible bimonoid structure with counit `toUnit M` and diagonal `lift (𝟙 M) (𝟙 M)`. -/
@[instance_reducible]
noncomputable def MonObj.cartesianBimonObj (M : C) [MonObj M] : BimonObj M where
  counit := toUnit M
  comul := lift (𝟙 M) (𝟙 M)
  counit_comul := by ext; simp
  comul_counit := by ext; simp
  comul_assoc := by ext <;> simp
  mul_comul := IsMonHom.mul_hom (lift (𝟙 M) (𝟙 M))
  one_comul := IsMonHom.one_hom (lift (𝟙 M) (𝟙 M))
  mul_counit := toUnit_unique _ _
  one_counit := toUnit_unique _ _

/-- The counit of `MonObj.cartesianBimonObj M` is `toUnit M`. -/
@[simp, grind =] lemma MonObj.cartesianBimonObj_counit (M : C) [MonObj M] :
    (MonObj.cartesianBimonObj M).counit = toUnit M := rfl

/-- The comultiplication of `MonObj.cartesianBimonObj M` is the diagonal `lift (𝟙 M) (𝟙 M)`. -/
@[simp, grind =] lemma MonObj.cartesianBimonObj_comul (M : C) [MonObj M] :
    (MonObj.cartesianBimonObj M).comul = lift (𝟙 M) (𝟙 M) := rfl

/-- The underlying `MonObj M` of `MonObj.cartesianBimonObj M` is the given monoid structure. -/
lemma MonObj.cartesianBimonObj_toMonObj (M : C) [MonObj M] :
    (MonObj.cartesianBimonObj M).toMonObj = ‹MonObj M› := rfl

/-- Uniqueness of compatible bimonoid structures in a Cartesian braided monoidal category: every
`BimonObj B` coincides with `MonObj.cartesianBimonObj B`. -/
theorem BimonObj.eq_cartesianBimonObj (B : C) [hb : BimonObj B] :
    hb = MonObj.cartesianBimonObj B :=
  bimonObj_ext rfl (comonObj_ext (counit_eq_toUnit B) (comul_eq_lift B))

/-- In a Cartesian braided monoidal category, a bimonoid `G` admits an antipode if and only if its
underlying monoid admits an internal group inversion `inv : G ⟶ G`. -/
theorem BimonObj.hasAntipode_cartesian_iff (G : C) [BimonObj G] :
    BimonObj.HasAntipode G ↔
      ∃ inv : G ⟶ G,
        lift inv (𝟙 G) ≫ μ[G] = toUnit G ≫ η[G] ∧ lift (𝟙 G) inv ≫ μ[G] = toUnit G ≫ η[G] := by
  rw [BimonObj.hasAntipode_iff]
  refine exists_congr fun inv ↦ ?_
  rw [comul_eq_lift, counit_eq_toUnit, lift_whiskerRight_assoc, lift_whiskerLeft_assoc,
    Category.id_comp]

/-- Every internal group object `G` in a Cartesian braided monoidal category is a Hopf object with
antipode `ι[G]` over `MonObj.cartesianBimonObj G`. -/
@[instance_reducible]
noncomputable def GrpObj.cartesianHopfObj (G : C) [GrpObj G] : HopfObj G :=
  let _ : BimonObj G := MonObj.cartesianBimonObj G
  { antipode := ι[G]
    antipode_left := by
      change lift (𝟙 G) (𝟙 G) ≫ ι[G] ▷ G ≫ μ[G] = toUnit G ≫ η[G]
      rw [lift_whiskerRight_assoc, Category.id_comp, GrpObj.left_inv]
    antipode_right := by
      change lift (𝟙 G) (𝟙 G) ≫ G ◁ ι[G] ≫ μ[G] = toUnit G ≫ η[G]
      rw [lift_whiskerLeft_assoc, Category.id_comp, GrpObj.right_inv] }

/-- The antipode of `GrpObj.cartesianHopfObj G` is the group inversion `ι[G]`. -/
@[simp, grind =] lemma GrpObj.cartesianHopfObj_antipode (G : C) [GrpObj G] :
    (GrpObj.cartesianHopfObj G).antipode = ι[G] := rfl

/-- The underlying bimonoid of `GrpObj.cartesianHopfObj G` is `MonObj.cartesianBimonObj G`. -/
lemma GrpObj.cartesianHopfObj_toBimonObj (G : C) [GrpObj G] :
    (GrpObj.cartesianHopfObj G).toBimonObj = MonObj.cartesianBimonObj G := rfl

/-- Every Hopf object `G` in a Cartesian braided monoidal category is an internal group object with
inversion `𝒮[G]`. -/
@[instance_reducible]
noncomputable def HopfObj.cartesianGrpObj (G : C) [HopfObj G] : GrpObj G where
  inv := 𝒮[G]
  left_inv := by
    have h := HopfObj.antipode_left G
    rwa [comul_eq_lift, counit_eq_toUnit, lift_whiskerRight_assoc, Category.id_comp] at h
  right_inv := by
    have h := HopfObj.antipode_right G
    rwa [comul_eq_lift, counit_eq_toUnit, lift_whiskerLeft_assoc, Category.id_comp] at h

/-- The inversion of `HopfObj.cartesianGrpObj G` is the Hopf antipode `𝒮[G]`. -/
@[simp, grind =] lemma HopfObj.cartesianGrpObj_inv (G : C) [HopfObj G] :
    (HopfObj.cartesianGrpObj G).inv = 𝒮[G] := rfl

/-- The underlying monoid of `HopfObj.cartesianGrpObj G` agrees with that of `G`. -/
lemma HopfObj.cartesianGrpObj_toMonObj (G : C) [HopfObj G] :
    (HopfObj.cartesianGrpObj G).toMonObj = (‹HopfObj G›.toBimonObj).toMonObj := rfl
end CartesianObj

section CartesianEquiv
variable (C : Type u₁) [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- Equivalence of categories `Bimon C ≌ Mon C` in any Cartesian braided monoidal category `C`. -/
noncomputable def Bimon.cartesianEquivMon : Bimon C ≌ Mon C := comonEquiv (C := Mon C)

/-- Definitional unfolding of `Bimon.cartesianEquivMon C`. -/
lemma Bimon.cartesianEquivMon_def : Bimon.cartesianEquivMon C = comonEquiv (C := Mon C) := rfl

/-- Forward functor of `Bimon.cartesianEquivMon C` is `Bimon.toMon C`. -/
@[simp, grind =]
lemma Bimon.cartesianEquivMon_functor : (Bimon.cartesianEquivMon C).functor = Bimon.toMon C := rfl

/-- Inverse functor of `Bimon.cartesianEquivMon C` is `cartesianComon (Mon C)`. -/
@[simp, grind =] lemma Bimon.cartesianEquivMon_inverse :
    (Bimon.cartesianEquivMon C).inverse = cartesianComon (Mon C) := rfl

/-- Functor `Hopf C ⥤ Grp C` equipping each Cartesian Hopf object `H` with `cartesianGrpObj`. -/
noncomputable def Hopf.toGrp : Hopf C ⥤ Grp C where
  obj H := let _ : GrpObj H.X := HopfObj.cartesianGrpObj H.X; { X := H.X }
  map {H₁ H₂} f :=
    let _ : GrpObj H₁.X := HopfObj.cartesianGrpObj H₁.X
    let _ : GrpObj H₂.X := HopfObj.cartesianGrpObj H₂.X
    Grp.homMk' ((Bimon.toMon C).map f.hom)

/-- Functor `Grp C ⥤ Hopf C` equipping each group object `G` with `cartesianHopfObj`. -/
noncomputable def Grp.toHopf : Grp C ⥤ Hopf C where
  obj G := let _ : HopfObj G.X := GrpObj.cartesianHopfObj G.X; { X := G.X }
  map {G₁ G₂} f :=
    let _ : HopfObj G₁.X := GrpObj.cartesianHopfObj G₁.X
    let _ : HopfObj G₂.X := GrpObj.cartesianHopfObj G₂.X
    InducedCategory.homMk ((cartesianComon (Mon C)).map f.hom)

/-- Equivalence of categories `Hopf C ≌ Grp C` in any Cartesian braided monoidal category `C`. -/
noncomputable def Hopf.cartesianEquivGrp : Hopf C ≌ Grp C where
  functor := Hopf.toGrp C
  inverse := Grp.toHopf C
  unitIso := NatIso.ofComponents
    (fun H ↦ (fullyFaithfulInducedFunctor Hopf.toBimon).preimageIso
      (isoCartesianComon (C := Mon C) H.toBimon))
    (fun f ↦ InducedCategory.hom_ext ((comonEquiv (C := Mon C)).unitIso.hom.naturality f.hom))
  counitIso := NatIso.ofComponents
    (fun G ↦
      { hom := Grp.homMk' (𝟙 G.toMon)
        inv := Grp.homMk' (𝟙 G.toMon)
        hom_inv_id := Grp.hom_ext _ _ (Category.id_comp _)
        inv_hom_id := Grp.hom_ext _ _ (Category.id_comp _) })
    (fun _ ↦ Grp.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp _ := Grp.hom_ext _ _ (Category.id_comp _)

/-- Forward functor of `Hopf.cartesianEquivGrp C` is `Hopf.toGrp C`. -/
@[simp, grind =]
lemma Hopf.cartesianEquivGrp_functor : (Hopf.cartesianEquivGrp C).functor = Hopf.toGrp C := rfl

/-- Inverse functor of `Hopf.cartesianEquivGrp C` is `Grp.toHopf C`. -/
@[simp, grind =]
lemma Hopf.cartesianEquivGrp_inverse : (Hopf.cartesianEquivGrp C).inverse = Grp.toHopf C := rfl

variable {C}

/-- Underlying object of `(Hopf.toGrp C).obj H` is `H.X`. -/
@[simp, grind =] lemma Hopf.toGrp_obj_X (H : Hopf C) : ((Hopf.toGrp C).obj H).X = H.X := rfl

/-- Underlying morphism of `(Hopf.toGrp C).map f` is `f.hom.hom.hom`. -/
@[simp, grind =] lemma Hopf.toGrp_map_hom_hom {H₁ H₂ : Hopf C} (f : H₁ ⟶ H₂) :
    ((Hopf.toGrp C).map f).hom.hom = f.hom.hom.hom := rfl

/-- Underlying object of `(Grp.toHopf C).obj G` is `G.X`. -/
@[simp, grind =] lemma Grp.toHopf_obj_X (G : Grp C) : ((Grp.toHopf C).obj G).X = G.X := rfl

/-- Underlying morphism of `(Grp.toHopf C).map f` is `f.hom.hom`. -/
@[simp, grind =] lemma Grp.toHopf_map_hom_hom_hom {G₁ G₂ : Grp C} (f : G₁ ⟶ G₂) :
    ((Grp.toHopf C).map f).hom.hom.hom = f.hom.hom := rfl
end CartesianEquiv
end Cartesian

/-! ### 5. `Type 0` Separation Witnesses: `(ℕ, +, 0)` vs `(ℤ, +, 0)` -/

section TypeSeparation
/-- Canonical `MonObj` structure on `Multiplicative ℕ` in `Type 0`, representing `(ℕ, +, 0)`. -/
instance instMonObjMultiplicativeNat : MonObj (Multiplicative ℕ) where
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  one_mul := by ext ⟨⟨⟩, x⟩; exact one_mul x
  mul_one := by ext ⟨x, ⟨⟩⟩; exact mul_one x
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact mul_assoc x y z

/-- Canonical Cartesian `BimonObj` structure on `Multiplicative ℕ` in `Type 0` (`(ℕ, +, 0)`). -/
noncomputable instance instBimonObjMultiplicativeNat : BimonObj (Multiplicative ℕ) :=
  MonObj.cartesianBimonObj (Multiplicative ℕ)

/-- Nontriviality witness for the Cartesian bimonoid carrier `Multiplicative ℕ` (`0 ≠ 1` in `ℕ`). -/
theorem BimonObj.nontrivial_multiplicative_nat : Nontrivial (Multiplicative ℕ) := inferInstance

/-- Negative separation witness in `Type 0`: the nontrivial Cartesian bimonoid `Multiplicative ℕ`
(`(ℕ, +, 0)`) does not admit an antipode. -/
theorem BimonObj.not_hasAntipode_multiplicative_nat :
    ¬ BimonObj.HasAntipode (Multiplicative ℕ) := by
  rw [BimonObj.hasAntipode_cartesian_iff]
  rintro ⟨s, hs, -⟩
  have h1 : (lift s (𝟙 (Multiplicative ℕ)) ≫ μ[Multiplicative ℕ]) (Multiplicative.ofAdd 1) =
      (toUnit (Multiplicative ℕ) ≫ η[Multiplicative ℕ]) (Multiplicative.ofAdd 1) :=
    ConcreteCategory.congr_hom hs (Multiplicative.ofAdd (1 : ℕ))
  have h2 : s (Multiplicative.ofAdd 1) * Multiplicative.ofAdd 1 = 1 := h1
  have h3 : Multiplicative.toAdd (s (Multiplicative.ofAdd 1)) + 1 = 0 := by
    simpa using congrArg Multiplicative.toAdd h2
  omega

/-- Canonical `GrpObj` structure on `Multiplicative ℤ` in `Type 0`, representing `(ℤ, +, 0)`. -/
instance instGrpObjMultiplicativeInt : GrpObj (Multiplicative ℤ) where
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  one_mul := by ext ⟨⟨⟩, x⟩; exact one_mul x
  mul_one := by ext ⟨x, ⟨⟩⟩; exact mul_one x
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact mul_assoc x y z
  inv := ↾fun x ↦ x⁻¹
  left_inv := by ext x; exact inv_mul_cancel x
  right_inv := by ext x; exact mul_inv_cancel x

/-- Canonical Cartesian `HopfObj` structure on `Multiplicative ℤ` in `Type 0` (`(ℤ, +, 0)`). -/
noncomputable instance instHopfObjMultiplicativeInt : HopfObj (Multiplicative ℤ) :=
  GrpObj.cartesianHopfObj (Multiplicative ℤ)

/-- Nontriviality witness for the Cartesian Hopf carrier `Multiplicative ℤ` (`0 ≠ 1` in `ℤ`). -/
theorem HopfObj.nontrivial_multiplicative_int : Nontrivial (Multiplicative ℤ) := inferInstance

/-- Positive witness in `Type 0`: `Multiplicative ℤ` (`(ℤ, +, 0)`) admits an antipode. -/
theorem HopfObj.hasAntipode_multiplicative_int : BimonObj.HasAntipode (Multiplicative ℤ) :=
  HopfObj.hasAntipode (Multiplicative ℤ)

/-- Non-degeneracy witness in `Type 0`: the antipode `n ↦ -n` of `Multiplicative ℤ` (`(ℤ, +, 0)`)
is distinct from the identity morphism (`-1 ≠ 1`). -/
theorem HopfObj.antipode_multiplicative_int_ne_id :
    𝒮[Multiplicative ℤ] ≠ 𝟙 (Multiplicative ℤ) := by
  intro h
  have h1 : 𝒮[Multiplicative ℤ] (Multiplicative.ofAdd 1) =
      (𝟙 (Multiplicative ℤ) : Multiplicative ℤ ⟶ Multiplicative ℤ) (Multiplicative.ofAdd 1) :=
    ConcreteCategory.congr_hom h (Multiplicative.ofAdd (1 : ℤ))
  have h2 : (Multiplicative.ofAdd (1 : ℤ))⁻¹ = Multiplicative.ofAdd (1 : ℤ) := h1
  have h3 : -(1 : ℤ) = 1 := by simpa using congrArg Multiplicative.toAdd h2
  omega
end TypeSeparation
end CategoryTheory
