module

public import Mathlib.Algebra.Polynomial.Derivation
public import TauCeti.Algebra.OreExtension.Triangular

/-!
# Algebraic Structure, Inner Skew Derivations, and Matrix Correspondence for `σ`-Derivations

This module develops the structural theory of skew derivations (`TauCeti.SigmaDerivation σ`) over
an algebra endomorphism `σ : R →ₐ[k] R`, extending `TauCeti.Algebra.OreExtension.Basic` and
`TauCeti.Algebra.OreExtension.Triangular`:

1. **Scalar, cast, power, and unit-inversion identities**: vanishing on `algebraMap k R`, natural
   and integer casts, the skew Leibniz square expansion `δ (a ^ 2) = σ a * δ a + δ a * a`, and the
   hypothesis-free unit-inversion formula
   `δ (↑u⁻¹ : R) = -(↑(Units.map (σ : R →* R) u)⁻¹ : R) * δ u * (↑u⁻¹ : R)`.
2. **Additive and `k`-module structure**: pointwise `AddCommMonoid` and `Module k` instances over
   semirings, compatible `AddCommGroup` structure over rings, and the injective `k`-linear
   embedding `TauCeti.SigmaDerivation.toLinearMapLinear` into `R →ₗ[k] R`.
3. **Subalgebra of constants (`TauCeti.SigmaDerivation.constants`)**: the kernel `{a : R | δ a = 0}`
   as a `k`-subalgebra of `R`, closed under unit inversion over rings.
4. **Inner `σ`-derivations (`TauCeti.SigmaDerivation.inner`)**: the `k`-linear construction
   `x ↦ (a ↦ x * a - σ a * x)`, the `Prop`-predicate `TauCeti.SigmaDerivation.IsInner`, the image
   submodule `TauCeti.SigmaDerivation.innerSubmodule`, and vanishing of inner identity-twist
   derivations over commutative rings.
5. **Triangular `2 × 2` matrix correspondence (`TauCeti.SigmaDerivation.toMatrixAlgHom`)**: the
   upper-triangular `k`-algebra homomorphism `r ↦ Matrix.of (σ r, δ r; 0, r)` inverse to
   `TauCeti.SigmaDerivation.ofMatrix`.
6. **Bridge with `Derivation`**: the `k`-linear equivalence `Derivation.sigmaDerivationLinearEquiv`
   between `Derivation k A A` and `TauCeti.SigmaDerivation (AlgHom.id k A)` over commutative
   `k`-algebras, together with concrete non-vacuity witnesses on `Matrix (Fin 2) (Fin 2) ℤ` and
   `Polynomial ℤ`.

## Main declarations

- `TauCeti.SigmaDerivation.map_algebraMap`, `TauCeti.SigmaDerivation.map_natCast`,
  `TauCeti.SigmaDerivation.map_intCast`, `TauCeti.SigmaDerivation.map_pow_two`,
  `TauCeti.SigmaDerivation.map_units_inv`, `TauCeti.SigmaDerivation.map_units_inv_eq_zero_iff`:
  vanishing on scalars/casts, square rule, and unit-inversion formulas.
- `TauCeti.SigmaDerivation.instAddCommMonoid`, `TauCeti.SigmaDerivation.instModule`,
  `TauCeti.SigmaDerivation.instAddCommGroup`, `TauCeti.SigmaDerivation.toLinearMapLinear`:
  pointwise additive group and `k`-module structures and linear embedding into `R →ₗ[k] R`.
- `TauCeti.SigmaDerivation.constants`, `TauCeti.SigmaDerivation.units_inv_mem_constants_iff`:
  subalgebra of constants `{a : R | δ a = 0}` and stability under unit inversion.
- `TauCeti.SigmaDerivation.inner`, `TauCeti.SigmaDerivation.innerLinear`,
  `TauCeti.SigmaDerivation.IsInner`, `TauCeti.SigmaDerivation.innerSubmodule`,
  `TauCeti.SigmaDerivation.eq_zero_of_isInner_id`: inner `σ`-derivations, submodule closure, and
  commutative identity-twist vanishing.
- `TauCeti.SigmaDerivation.toMatrixAlgHom`, `TauCeti.SigmaDerivation.ofMatrix_toMatrixAlgHom`,
  `TauCeti.SigmaDerivation.toMatrixAlgHom_ofMatrix`: two-sided correspondence between
  `σ`-derivations and upper-triangular `2 × 2` matrix `k`-algebra homomorphisms.
- `Derivation.toSigmaDerivation`, `Derivation.sigmaDerivationLinearEquiv`: `k`-linear equivalence
  between `Derivation k A A` and `TauCeti.SigmaDerivation (AlgHom.id k A)`.
- `TauCeti.SigmaDerivation.exists_isInner_and_ne_zero_matrix_int`,
  `TauCeti.SigmaDerivation.derivative_int_ne_zero_and_not_isInner`: nontrivial positive and
  negative innerness witnesses over `ℤ`.

## References

* Jooyoung Shin, *Jacobson radicals of Ore extensions*, arXiv:2405.16342 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti.SigmaDerivation

/-! ### 1. Basic scalar, cast, square, and unit-inversion identities -/

section SemiringIdentities

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- Evaluating the zero `σ`-derivation at any element gives `0`. -/
@[simp, grind =]
theorem zero_apply (a : R) : (0 : SigmaDerivation σ) a = 0 := by
  simp

/-- Every `σ`-derivation vanishes on the scalar image of `algebraMap k R`. -/
@[simp, grind =]
theorem map_algebraMap (δ : SigmaDerivation σ) (c : k) : δ (algebraMap k R c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_zero]

/-- Every `σ`-derivation vanishes on natural-number casts. -/
@[simp, grind =]
theorem map_natCast (δ : SigmaDerivation σ) (n : ℕ) : δ (n : R) = 0 := by
  rw [← nsmul_one, map_nsmul, map_one, nsmul_zero]

/-- Skew Leibniz expansion of a square: `δ (a ^ 2) = σ a * δ a + δ a * a`. -/
theorem map_pow_two (δ : SigmaDerivation σ) (a : R) :
    δ (a ^ 2) = σ a * δ a + δ a * a := by
  rw [sq, leibniz]

end SemiringIdentities

section RingIdentities

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- Every `σ`-derivation on a ring vanishes on integer casts. -/
@[simp, grind =]
theorem map_intCast (δ : SigmaDerivation σ) (z : ℤ) : δ (z : R) = 0 := by
  rw [← zsmul_one, map_zsmul, map_one, zsmul_zero]

/-- Value of a `σ`-derivation at the inverse of a unit `u : Rˣ`, requiring no invertibility or
injectivity hypothesis on `σ` since `σ` maps units of `R` to units of `R`. -/
theorem map_units_inv (δ : SigmaDerivation σ) (u : Rˣ) :
    δ (↑u⁻¹ : R) = -(↑(Units.map (σ : R →* R) u)⁻¹ : R) * δ u * (↑u⁻¹ : R) := by
  let v : Rˣ := Units.map (σ : R →* R) u
  have hv : (v : R) = σ u := rfl
  have h1 : σ u * δ (↑u⁻¹ : R) + δ u * (↑u⁻¹ : R) = 0 := by
    rw [← leibniz, Units.mul_inv, map_one]
  have h2 : σ u * δ (↑u⁻¹ : R) = -(δ u * (↑u⁻¹ : R)) := eq_neg_of_add_eq_zero_left h1
  calc
    δ (↑u⁻¹ : R) = 1 * δ (↑u⁻¹ : R) := (one_mul _).symm
    _ = ((↑v⁻¹ : R) * (v : R)) * δ (↑u⁻¹ : R) := by rw [Units.inv_mul]
    _ = (↑v⁻¹ : R) * (σ u * δ (↑u⁻¹ : R)) := by rw [hv, mul_assoc]
    _ = (↑v⁻¹ : R) * -(δ u * (↑u⁻¹ : R)) := by rw [h2]
    _ = -(↑v⁻¹ : R) * δ u * (↑u⁻¹ : R) := by rw [mul_neg, ← neg_mul, mul_assoc]

/-- A `σ`-derivation vanishes at `u⁻¹` if and only if it vanishes at `u`. -/
@[simp, grind =]
theorem map_units_inv_eq_zero_iff (δ : SigmaDerivation σ) (u : Rˣ) :
    δ (↑u⁻¹ : R) = 0 ↔ δ (u : R) = 0 := by
  have aux : ∀ w : Rˣ, δ (w : R) = 0 → δ (↑w⁻¹ : R) = 0 := fun w hw ↦ by
    rw [map_units_inv, hw, mul_zero, zero_mul]
  exact ⟨fun h ↦ by simpa only [inv_inv] using aux u⁻¹ h, aux u⟩

end RingIdentities

/-! ### 2. Additive and `k`-module structure -/

section SemiringModule

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- The underlying `k`-linear map determines a `σ`-derivation uniquely. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : SigmaDerivation σ → (R →ₗ[k] R)) := by
  intro δ ε h
  ext a
  exact LinearMap.congr_fun h a

/-- Pointwise addition of `σ`-derivations. -/
instance instAdd : Add (SigmaDerivation σ) where
  add δ ε :=
    { toLinearMap := δ.toLinearMap + ε.toLinearMap
      leibniz' a b := by
        simp only [LinearMap.add_apply, coe_toLinearMap, leibniz, mul_add, add_mul,
          add_add_add_comm]
      map_one' := by simp }

/-- Pointwise natural-number scalar multiplication on `σ`-derivations. -/
instance instSMulNat : SMul ℕ (SigmaDerivation σ) where
  smul n δ :=
    { toLinearMap := n • δ.toLinearMap
      leibniz' a b := by
        simp only [LinearMap.smul_apply, coe_toLinearMap, leibniz, smul_add, mul_smul_comm,
          smul_mul_assoc]
      map_one' := by simp }

/-- Pointwise `k`-scalar multiplication on `σ`-derivations. -/
instance instSMul : SMul k (SigmaDerivation σ) where
  smul c δ :=
    { toLinearMap := c • δ.toLinearMap
      leibniz' a b := by
        simp only [LinearMap.smul_apply, coe_toLinearMap, leibniz, smul_add, mul_smul_comm,
          smul_mul_assoc]
      map_one' := by simp }

/-- Pointwise evaluation of a sum of `σ`-derivations. -/
@[simp, grind =]
theorem add_apply (δ ε : SigmaDerivation σ) (a : R) : (δ + ε) a = δ a + ε a :=
  rfl

/-- Pointwise evaluation of a natural-number multiple of a `σ`-derivation. -/
@[simp, grind =]
theorem nsmul_apply (n : ℕ) (δ : SigmaDerivation σ) (a : R) : (n • δ) a = n • δ a :=
  rfl

/-- Pointwise evaluation of a `k`-scalar multiple of a `σ`-derivation. -/
@[simp, grind =]
theorem smul_apply (c : k) (δ : SigmaDerivation σ) (a : R) : (c • δ) a = c • δ a :=
  rfl

/-- Coercion to functions commutes with addition of `σ`-derivations. -/
@[simp, grind =]
theorem coe_add (δ ε : SigmaDerivation σ) : ⇑(δ + ε) = ⇑δ + ⇑ε :=
  rfl

/-- Coercion to functions commutes with `k`-scalar multiplication on `σ`-derivations. -/
@[simp, grind =]
theorem coe_smul (c : k) (δ : SigmaDerivation σ) : ⇑(c • δ) = c • ⇑δ :=
  rfl

/-- The underlying `k`-linear map of the zero `σ`-derivation is `0`. -/
@[simp, grind =]
theorem toLinearMap_zero : (0 : SigmaDerivation σ).toLinearMap = 0 := by
  ext a
  simp

/-- Taking the underlying `k`-linear map preserves addition of `σ`-derivations. -/
@[simp, grind =]
theorem toLinearMap_add (δ ε : SigmaDerivation σ) :
    (δ + ε).toLinearMap = δ.toLinearMap + ε.toLinearMap :=
  rfl

/-- Taking the underlying `k`-linear map preserves natural-number scalar multiplication. -/
@[simp, grind =]
theorem toLinearMap_nsmul (n : ℕ) (δ : SigmaDerivation σ) :
    (n • δ).toLinearMap = n • δ.toLinearMap :=
  rfl

/-- Taking the underlying `k`-linear map preserves `k`-scalar multiplication. -/
@[simp, grind =]
theorem toLinearMap_smul (c : k) (δ : SigmaDerivation σ) :
    (c • δ).toLinearMap = c • δ.toLinearMap :=
  rfl

/-- Pointwise additive commutative monoid structure on `SigmaDerivation σ`, pulled back along
`SigmaDerivation.toLinearMap`. -/
instance instAddCommMonoid : AddCommMonoid (SigmaDerivation σ) :=
  toLinearMap_injective.addCommMonoid toLinearMap toLinearMap_zero toLinearMap_add
    fun δ n ↦ toLinearMap_nsmul n δ

/-- `SigmaDerivation σ` is inhabited by the zero `σ`-derivation. -/
instance instInhabited : Inhabited (SigmaDerivation σ) :=
  ⟨0⟩

/-- Pointwise `k`-module structure on `SigmaDerivation σ`. -/
instance instModule : Module k (SigmaDerivation σ) :=
  Function.Injective.module k
    { toFun := toLinearMap
      map_zero' := toLinearMap_zero
      map_add' := toLinearMap_add }
    toLinearMap_injective toLinearMap_smul

/-- Evaluating a finite sum of `σ`-derivations distributes pointwise. -/
@[simp, grind =]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → SigmaDerivation σ) (a : R) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- The `k`-linear embedding forgetting the skew Leibniz condition to the underlying `R →ₗ[k] R`. -/
def toLinearMapLinear : SigmaDerivation σ →ₗ[k] (R →ₗ[k] R) where
  toFun := toLinearMap
  map_add' := toLinearMap_add
  map_smul' := toLinearMap_smul

/-- Explicit underlying function of `SigmaDerivation.toLinearMapLinear`. -/
theorem toLinearMapLinear_def :
    (toLinearMapLinear (σ := σ) : SigmaDerivation σ → (R →ₗ[k] R)) = toLinearMap :=
  rfl

/-- Applying `toLinearMapLinear` returns `δ.toLinearMap`. -/
@[simp, grind =]
theorem toLinearMapLinear_apply (δ : SigmaDerivation σ) :
    toLinearMapLinear δ = δ.toLinearMap :=
  rfl

/-- `SigmaDerivation.toLinearMapLinear` is injective. -/
theorem toLinearMapLinear_injective :
    Function.Injective (toLinearMapLinear (σ := σ)) :=
  toLinearMap_injective

end SemiringModule

section RingAddCommGroup

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- Pointwise subtraction of `σ`-derivations. -/
instance instSub : Sub (SigmaDerivation σ) where
  sub δ ε :=
    { toLinearMap := δ.toLinearMap - ε.toLinearMap
      leibniz' a b := by
        simp only [LinearMap.sub_apply, coe_toLinearMap, leibniz, mul_sub, sub_mul,
          add_sub_add_comm]
      map_one' := by simp }

/-- Pointwise integer scalar multiplication on `σ`-derivations. -/
instance instSMulInt : SMul ℤ (SigmaDerivation σ) where
  smul z δ :=
    { toLinearMap := z • δ.toLinearMap
      leibniz' a b := by
        simp only [LinearMap.smul_apply, coe_toLinearMap, leibniz, smul_add, mul_smul_comm,
          smul_mul_assoc]
      map_one' := by simp }

/-- Pointwise evaluation of the negation of a `σ`-derivation. -/
@[simp, grind =]
theorem neg_apply (δ : SigmaDerivation σ) (a : R) : (-δ) a = -δ a :=
  rfl

/-- Pointwise evaluation of the difference of two `σ`-derivations. -/
@[simp, grind =]
theorem sub_apply (δ ε : SigmaDerivation σ) (a : R) : (δ - ε) a = δ a - ε a :=
  rfl

/-- Pointwise evaluation of an integer multiple of a `σ`-derivation. -/
@[simp, grind =]
theorem zsmul_apply (z : ℤ) (δ : SigmaDerivation σ) (a : R) : (z • δ) a = z • δ a :=
  rfl

/-- Coercion to functions commutes with subtraction of `σ`-derivations. -/
@[simp, grind =]
theorem coe_sub (δ ε : SigmaDerivation σ) : ⇑(δ - ε) = ⇑δ - ⇑ε :=
  rfl

/-- Taking the underlying `k`-linear map commutes with negation of `σ`-derivations. -/
@[simp, grind =]
theorem toLinearMap_neg (δ : SigmaDerivation σ) : (-δ).toLinearMap = -δ.toLinearMap :=
  rfl

/-- Taking the underlying `k`-linear map preserves subtraction of `σ`-derivations. -/
@[simp, grind =]
theorem toLinearMap_sub (δ ε : SigmaDerivation σ) :
    (δ - ε).toLinearMap = δ.toLinearMap - ε.toLinearMap :=
  rfl

/-- Taking the underlying `k`-linear map preserves integer scalar multiplication. -/
@[simp, grind =]
theorem toLinearMap_zsmul (z : ℤ) (δ : SigmaDerivation σ) :
    (z • δ).toLinearMap = z • δ.toLinearMap :=
  rfl

/-- Pointwise additive commutative group structure on `SigmaDerivation σ` over a ring, pulled back
along `SigmaDerivation.toLinearMap` so its underlying `AddCommMonoid` is definitionally equal to
`SigmaDerivation.instAddCommMonoid`. -/
instance instAddCommGroup : AddCommGroup (SigmaDerivation σ) :=
  toLinearMap_injective.addCommGroup toLinearMap toLinearMap_zero toLinearMap_add
    toLinearMap_neg toLinearMap_sub (fun δ n ↦ toLinearMap_nsmul n δ)
    fun δ z ↦ toLinearMap_zsmul z δ

end RingAddCommGroup

/-! ### 3. Subalgebra of constants -/

section ConstantsSemiring

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- The `k`-subalgebra `{a : R | δ a = 0}` of constants of a `σ`-derivation `δ`. -/
def constants (δ : SigmaDerivation σ) : Subalgebra k R where
  carrier := {a : R | δ a = 0}
  mul_mem' {a b} ha hb := by
    change δ (a * b) = 0
    rw [leibniz, ha, hb, mul_zero, zero_mul, add_zero]
  one_mem' := map_one δ
  add_mem' {a b} ha hb := by
    change δ (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero δ
  algebraMap_mem' := map_algebraMap δ

/-- Explicit carrier-set formula for `SigmaDerivation.constants`. -/
theorem constants_def (δ : SigmaDerivation σ) :
    (δ.constants : Set R) = {a : R | δ a = 0} :=
  rfl

/-- Membership characterization for `SigmaDerivation.constants`: `a ∈ δ.constants ↔ δ a = 0`. -/
@[simp, grind =]
theorem mem_constants_iff {δ : SigmaDerivation σ} {a : R} :
    a ∈ δ.constants ↔ δ a = 0 :=
  Iff.rfl

/-- The constants subalgebra of the zero `σ`-derivation is `⊤`. -/
@[simp]
theorem constants_zero : (0 : SigmaDerivation σ).constants = ⊤ := by
  ext a
  simp

end ConstantsSemiring

section ConstantsRing

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- The inverse of a unit belongs to `δ.constants` if and only if the unit itself does. -/
theorem units_inv_mem_constants_iff (δ : SigmaDerivation σ) (u : Rˣ) :
    (↑u⁻¹ : R) ∈ δ.constants ↔ (u : R) ∈ δ.constants := by
  simp

end ConstantsRing

/-! ### 4. Inner `σ`-derivations -/

section InnerRing

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- The inner `σ`-derivation determined by `x : R`, sending `a` to `x * a - σ a * x`. -/
def inner (σ : R →ₐ[k] R) (x : R) : SigmaDerivation σ where
  toLinearMap := LinearMap.mulLeft k x - (LinearMap.mulRight k x).comp σ.toLinearMap
  leibniz' a b := by
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, map_mul, mul_sub, sub_mul, mul_assoc]
    abel
  map_one' := by simp

/-- Explicit pointwise formula for `SigmaDerivation.inner`. -/
theorem inner_def (σ : R →ₐ[k] R) (x : R) :
    (inner σ x : R → R) = fun a ↦ x * a - σ a * x :=
  rfl

/-- Evaluation of the inner `σ`-derivation `inner σ x` at `a`. -/
@[simp, grind =]
theorem inner_apply (σ : R →ₐ[k] R) (x a : R) : inner σ x a = x * a - σ a * x :=
  rfl

/-- `SigmaDerivation.inner σ` bundled as a `k`-linear map `R →ₗ[k] SigmaDerivation σ`. -/
def innerLinear (σ : R →ₐ[k] R) : R →ₗ[k] SigmaDerivation σ where
  toFun := inner σ
  map_add' x y := by
    ext a
    simp only [inner_apply, add_apply, add_mul, mul_add]
    abel
  map_smul' c x := by
    ext a
    simp only [inner_apply, RingHom.id_apply, smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Explicit underlying function of `SigmaDerivation.innerLinear`. -/
theorem innerLinear_def (σ : R →ₐ[k] R) :
    (innerLinear σ : R → SigmaDerivation σ) = inner σ :=
  rfl

/-- Applying `innerLinear σ` returns `inner σ x`. -/
@[simp, grind =]
theorem innerLinear_apply (σ : R →ₐ[k] R) (x : R) : innerLinear σ x = inner σ x :=
  rfl

/-- The inner `σ`-derivation associated to `0` is `0`. -/
@[simp]
theorem inner_zero (σ : R →ₐ[k] R) : inner σ 0 = 0 :=
  map_zero (innerLinear σ)

/-- `SigmaDerivation.inner σ` preserves addition. -/
theorem inner_add (σ : R →ₐ[k] R) (x y : R) : inner σ (x + y) = inner σ x + inner σ y :=
  map_add (innerLinear σ) x y

/-- `SigmaDerivation.inner σ` commutes with negation. -/
theorem inner_neg (σ : R →ₐ[k] R) (x : R) : inner σ (-x) = -inner σ x :=
  map_neg (innerLinear σ) x

/-- `SigmaDerivation.inner σ` preserves subtraction. -/
theorem inner_sub (σ : R →ₐ[k] R) (x y : R) : inner σ (x - y) = inner σ x - inner σ y :=
  map_sub (innerLinear σ) x y

/-- `SigmaDerivation.inner σ` commutes with `k`-scalar multiplication. -/
theorem inner_smul (σ : R →ₐ[k] R) (c : k) (x : R) : inner σ (c • x) = c • inner σ x :=
  map_smul (innerLinear σ) c x

variable (k) in
/-- For the identity twist `AlgHom.id k R`, `SigmaDerivation.inner` is the commutator
`x * a - a * x`. -/
theorem inner_id_apply (x a : R) :
    inner (AlgHom.id k R) x a = x * a - a * x :=
  rfl

/-- A `σ`-derivation `δ` is *inner* if `δ = inner σ x` for some `x : R`. -/
def IsInner {σ : R →ₐ[k] R} (δ : SigmaDerivation σ) : Prop :=
  ∃ x : R, inner σ x = δ

/-- Definitional characterization of `SigmaDerivation.IsInner`. -/
@[simp, grind =]
theorem isInner_iff {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} :
    δ.IsInner ↔ ∃ x : R, inner σ x = δ :=
  Iff.rfl

/-- The zero `σ`-derivation is inner. -/
theorem isInner_zero {σ : R →ₐ[k] R} : (0 : SigmaDerivation σ).IsInner :=
  ⟨0, inner_zero σ⟩

/-- Every `inner σ x` satisfies `IsInner`. -/
theorem isInner_inner (σ : R →ₐ[k] R) (x : R) : (inner σ x).IsInner :=
  ⟨x, rfl⟩

/-- Inner `σ`-derivations are closed under addition. -/
theorem IsInner.add {σ : R →ₐ[k] R} {δ ε : SigmaDerivation σ}
    (hδ : δ.IsInner) (hε : ε.IsInner) : (δ + ε).IsInner := by
  rcases hδ with ⟨x, rfl⟩
  rcases hε with ⟨y, rfl⟩
  exact ⟨x + y, inner_add σ x y⟩

/-- Inner `σ`-derivations are closed under negation. -/
theorem IsInner.neg {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} (hδ : δ.IsInner) :
    (-δ).IsInner := by
  rcases hδ with ⟨x, rfl⟩
  exact ⟨-x, inner_neg σ x⟩

/-- Inner `σ`-derivations are closed under subtraction. -/
theorem IsInner.sub {σ : R →ₐ[k] R} {δ ε : SigmaDerivation σ}
    (hδ : δ.IsInner) (hε : ε.IsInner) : (δ - ε).IsInner := by
  rcases hδ with ⟨x, rfl⟩
  rcases hε with ⟨y, rfl⟩
  exact ⟨x - y, inner_sub σ x y⟩

/-- Inner `σ`-derivations are closed under `k`-scalar multiplication. -/
theorem IsInner.smul {σ : R →ₐ[k] R} (c : k) {δ : SigmaDerivation σ} (hδ : δ.IsInner) :
    (c • δ).IsInner := by
  rcases hδ with ⟨x, rfl⟩
  exact ⟨c • x, inner_smul σ c x⟩

/-- The `k`-submodule of inner `σ`-derivations inside `SigmaDerivation σ`. -/
def innerSubmodule (σ : R →ₐ[k] R) : Submodule k (SigmaDerivation σ) :=
  LinearMap.range (innerLinear σ)

/-- Explicit range definition of `SigmaDerivation.innerSubmodule`. -/
theorem innerSubmodule_def (σ : R →ₐ[k] R) :
    innerSubmodule σ = LinearMap.range (innerLinear σ) :=
  rfl

/-- A `σ`-derivation belongs to `innerSubmodule σ` if and only if it is inner. -/
@[simp, grind =]
theorem mem_innerSubmodule_iff {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} :
    δ ∈ innerSubmodule σ ↔ δ.IsInner :=
  LinearMap.mem_range

end InnerRing

section InnerCommRing

variable {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]

/-- Over a commutative `k`-algebra `R`, every inner `σ`-derivation for the identity twist
`AlgHom.id k R` vanishes identically. -/
theorem eq_zero_of_isInner_id {δ : SigmaDerivation (AlgHom.id k R)} (h : δ.IsInner) :
    δ = 0 := by
  rcases h with ⟨x, rfl⟩
  ext a
  simp [mul_comm]

end InnerCommRing

/-! ### 5. Triangular `2 × 2` matrix representation correspondence -/

section TriangularMatrix

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- The upper-triangular `2 × 2` matrix `k`-algebra homomorphism associated to a `σ`-derivation
`δ`, sending `r` to the matrix with entries `(σ r, δ r; 0, r)`. -/
def toMatrixAlgHom (δ : SigmaDerivation σ) : R →ₐ[k] Matrix (Fin 2) (Fin 2) R where
  toFun r := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then σ r else δ r) else (if j = 0 then 0 else r)
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, leibniz]
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  commutes' c := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Explicit matrix formula for `SigmaDerivation.toMatrixAlgHom`. -/
theorem toMatrixAlgHom_def (δ : SigmaDerivation σ) (r : R) :
    δ.toMatrixAlgHom r =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then σ r else δ r) else (if j = 0 then 0 else r) :=
  rfl

/-- The `(0, 0)` entry of `δ.toMatrixAlgHom r` is `σ r`. -/
@[simp, grind =]
theorem toMatrixAlgHom_apply_zero_zero (δ : SigmaDerivation σ) (r : R) :
    δ.toMatrixAlgHom r 0 0 = σ r :=
  rfl

/-- The `(0, 1)` entry of `δ.toMatrixAlgHom r` is `δ r`. -/
@[simp, grind =]
theorem toMatrixAlgHom_apply_zero_one (δ : SigmaDerivation σ) (r : R) :
    δ.toMatrixAlgHom r 0 1 = δ r :=
  rfl

/-- The `(1, 0)` entry of `δ.toMatrixAlgHom r` is `0`. -/
@[simp, grind =]
theorem toMatrixAlgHom_apply_one_zero (δ : SigmaDerivation σ) (r : R) :
    δ.toMatrixAlgHom r 1 0 = 0 :=
  rfl

/-- The `(1, 1)` entry of `δ.toMatrixAlgHom r` is `r`. -/
@[simp, grind =]
theorem toMatrixAlgHom_apply_one_one (δ : SigmaDerivation σ) (r : R) :
    δ.toMatrixAlgHom r 1 1 = r :=
  rfl

/-- Extracting the upper-right entry of `δ.toMatrixAlgHom` via `SigmaDerivation.ofMatrix` recovers
`δ`. -/
@[simp]
theorem ofMatrix_toMatrixAlgHom (δ : SigmaDerivation σ) :
    ofMatrix δ.toMatrixAlgHom (fun r ↦ toMatrixAlgHom_apply_zero_zero δ r)
      (fun r ↦ toMatrixAlgHom_apply_one_one δ r) = δ := by
  ext r
  simp

/-- Any `k`-algebra homomorphism `Φ : R →ₐ[k] Matrix (Fin 2) (Fin 2) R` that is upper-triangular
with diagonal `(σ r, r)` is reconstructed by `(ofMatrix Φ h₀₀ h₁₁).toMatrixAlgHom`. -/
theorem toMatrixAlgHom_ofMatrix {Φ : R →ₐ[k] Matrix (Fin 2) (Fin 2) R}
    (h₀₀ : ∀ r, Φ r 0 0 = σ r) (h₁₀ : ∀ r, Φ r 1 0 = 0) (h₁₁ : ∀ r, Φ r 1 1 = r) :
    (ofMatrix Φ h₀₀ h₁₁).toMatrixAlgHom = Φ := by
  ext r i j
  fin_cases i <;> fin_cases j <;> simp [h₀₀, h₁₀, h₁₁]

end TriangularMatrix

end TauCeti.SigmaDerivation

/-! ### 6. Bridge with Mathlib `Derivation` -/

namespace Derivation

variable {k A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]

/-- View an ordinary `k`-derivation `D : Derivation k A A` on a commutative `k`-algebra `A` as a
`σ`-derivation for the identity twist `AlgHom.id k A`. -/
def toSigmaDerivation (D : Derivation k A A) : TauCeti.SigmaDerivation (AlgHom.id k A) where
  toLinearMap := D.toLinearMap
  leibniz' a b := by
    simp only [Derivation.coeFn_coe, Derivation.leibniz, AlgHom.id_apply, smul_eq_mul,
      mul_comm b (D a)]
  map_one' := D.map_one_eq_zero

/-- Explicit underlying linear map of `Derivation.toSigmaDerivation`. -/
theorem toSigmaDerivation_def (D : Derivation k A A) :
    D.toSigmaDerivation.toLinearMap = D.toLinearMap :=
  rfl

/-- Evaluating `D.toSigmaDerivation` at `a` equals `D a`. -/
@[simp, grind =]
theorem toSigmaDerivation_apply (D : Derivation k A A) (a : A) :
    D.toSigmaDerivation a = D a :=
  rfl

/-- `k`-linear equivalence identifying `Derivation k A A` with
`TauCeti.SigmaDerivation (AlgHom.id k A)` over any commutative `k`-algebra `A`. -/
def sigmaDerivationLinearEquiv :
    Derivation k A A ≃ₗ[k] TauCeti.SigmaDerivation (AlgHom.id k A) where
  toFun := toSigmaDerivation
  map_add' D₁ D₂ := by
    ext a
    rfl
  map_smul' c D := by
    ext a
    rfl
  invFun δ :=
    { toLinearMap := δ.toLinearMap
      map_one_eq_zero' := δ.map_one
      leibniz' a b := by
        simp only [TauCeti.SigmaDerivation.coe_toLinearMap, TauCeti.SigmaDerivation.leibniz,
          AlgHom.id_apply, smul_eq_mul, mul_comm (δ a) b] }
  left_inv D := by
    ext a
    rfl
  right_inv δ := by
    ext a
    rfl

/-- The forward map of `sigmaDerivationLinearEquiv` is `Derivation.toSigmaDerivation`. -/
@[simp, grind =]
theorem sigmaDerivationLinearEquiv_apply (D : Derivation k A A) :
    sigmaDerivationLinearEquiv D = D.toSigmaDerivation :=
  rfl

/-- Evaluating the inverse of `sigmaDerivationLinearEquiv` on `δ` at `a` returns `δ a`. -/
@[simp, grind =]
theorem sigmaDerivationLinearEquiv_symm_apply
    (δ : TauCeti.SigmaDerivation (AlgHom.id k A)) (a : A) :
    sigmaDerivationLinearEquiv.symm δ a = δ a :=
  rfl

end Derivation

/-! ### 7. Concrete non-vacuity witnesses -/

namespace TauCeti.SigmaDerivation

/-- Over the noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ`, the inner `σ`-derivation for the
identity twist generated by the elementary matrix unit `E₀₁` is both inner and nonzero. -/
theorem exists_isInner_and_ne_zero_matrix_int :
    ∃ δ : SigmaDerivation (AlgHom.id ℤ (Matrix (Fin 2) (Fin 2) ℤ)), δ.IsInner ∧ δ ≠ 0 := by
  let e01 : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e11 : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨inner (AlgHom.id ℤ (Matrix (Fin 2) (Fin 2) ℤ)) e01, isInner_inner _ _, ?_⟩
  intro h
  have hval :
      (inner (AlgHom.id ℤ (Matrix (Fin 2) (Fin 2) ℤ)) e01 e11) 0 1 =
        ((0 : SigmaDerivation (AlgHom.id ℤ (Matrix (Fin 2) (Fin 2) ℤ))) e11) 0 1 := by
    rw [h]
  simp [e01, e11, Matrix.mul_apply] at hval

/-- Formal differentiation `Polynomial.derivative'` on `Polynomial ℤ`, viewed via
`Derivation.toSigmaDerivation` as an identity-twist `σ`-derivation, is nonzero and not inner. -/
theorem derivative_int_ne_zero_and_not_isInner :
    (Derivation.toSigmaDerivation (Polynomial.derivative' (R := ℤ))) ≠ 0 ∧
      ¬(Derivation.toSigmaDerivation (Polynomial.derivative' (R := ℤ))).IsInner := by
  have hne : (Derivation.toSigmaDerivation (Polynomial.derivative' (R := ℤ))) ≠ 0 := by
    intro h
    have hX :
        (Derivation.toSigmaDerivation (Polynomial.derivative' (R := ℤ))) Polynomial.X =
          (0 : SigmaDerivation (AlgHom.id ℤ (Polynomial ℤ))) Polynomial.X := by
      rw [h]
    simp at hX
  exact ⟨hne, fun hInner ↦ hne (eq_zero_of_isInner_id hInner)⟩

end TauCeti.SigmaDerivation
