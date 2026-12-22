module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Involutive Norms, Skew-Hermitian Sesquilinear Forms, Discriminants, and Subspace Radicals

This module develops Jordan--Lie symmetry identities on associative star rings, involutive traces
and multiplicative norms together with the Hilbert-90 unit cocycle `u ↦ star u * u⁻¹` on
commutative star monoids and star rings, skew-Hermitian sesquilinear forms, unitary isometry
subgroups, signed Gram discriminants `(-1) ^ (n * (n - 1) / 2) * M.det`, the three-step subspace
radical filtration `⊥ ≤ X ⊓ X⊥ ≤ X ⊔ X⊥ ≤ (X ⊓ X⊥)⊥ ≤ ⊤`, unitary equivariance, and standard
skew-Hermitian hyperbolic planes.

## Main declarations

* `sub_star_self_mem_skewAdjoint`, `IsSelfAdjoint.jordan_mul_add`,
  `IsSelfAdjoint.lie_mul_sub_mem_skewAdjoint`, `skewAdjoint.isSelfAdjoint_mul_of_commute`,
  `skewAdjoint.isSelfAdjoint_sq`, `skewAdjoint.isSelfAdjoint_mul`, `skewAdjoint.star_prod_eq`:
  Jordan--Lie closure and finite products of skew-adjoint elements.
* `StarAlgebra.starTrace`, `StarAlgebra.starNorm`, `Units.starRatio`: involutive trace `E →+ E`,
  involutive norm `E →* E`, and Hilbert-90 unit cocycle `Eˣ →* unitary E` (`u ↦ star u * u⁻¹`).
* `LinearMap.IsSkewHermitian`, `LinearMap.orthSumSesq`, `LinearMap.unitaryIsometrySubgroup`:
  skew-Hermitian sesquilinear forms, basis/Gram criteria, skew-adjoint scalar bridges, orthogonal
  direct sums on `V₁ × V₂`, and unitary isometry subgroups of `V ≃ₗ[E] V`.
* `Matrix.star_det_of_conjTranspose_eq_neg`, `Matrix.skewHermDisc`,
  `Matrix.star_skewHermDisc_of_conjTranspose_eq_neg`, `Nat.add_mul_pred_div_two`,
  `Matrix.skewHermDisc_fromBlocks_zero`: signed skew-Hermitian matrix discriminants, parity laws,
  triangular sign-exponent identity, and block-diagonal multiplicativity.
* `Submodule.orthogonalRadical`, `Submodule.IsIsotropic`, `Submodule.IsNondegenerate`,
  `Submodule.orthogonalRadical_le_sup_orthogonalBilin`,
  `Submodule.sup_orthogonalBilin_le_orthogonalBilin_orthogonalRadical`: subspace radicals,
  isotropic/nondegenerate submodules, three-step radical filtration, and unitary equivariance.
* `LinearMap.skewHyperbolicForm`, `LinearMap.skewHyperbolicSwap`: standard skew-Hermitian
  hyperbolic plane on `E × E`, complementary isotropic axes, nondegeneracy of `⊤`, symplectic swap,
  and nontrivial positive and negative witnesses.
-/

@[expose] public section

open scoped Matrix

/-! ### Jordan--Lie Symmetry, Involutive Trace/Norm, and the Hilbert-90 Unit Ratio -/

/-- In any star additive commutative group `R`, `x - star x` belongs to `skewAdjoint R`. -/
@[simp]
theorem sub_star_self_mem_skewAdjoint {R : Type*} [AddCommGroup R] [StarAddMonoid R] (x : R) :
    x - star x ∈ skewAdjoint R := by rw [skewAdjoint.mem_iff, star_sub, star_star, neg_sub]

namespace IsSelfAdjoint

/-- The Jordan sum `x * y + y * x` of two self-adjoint elements is self-adjoint. -/
theorem jordan_mul_add {R : Type*} [NonUnitalNonAssocSemiring R] [StarRing R] {x y : R}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) : IsSelfAdjoint (x * y + y * x) := by
  rw [isSelfAdjoint_iff, star_add, star_mul, star_mul, hx.star_eq, hy.star_eq, add_comm]

/-- The Lie commutator `x * y - y * x` of two self-adjoint elements lies in `skewAdjoint R`. -/
theorem lie_mul_sub_mem_skewAdjoint {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] {x y : R}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) : x * y - y * x ∈ skewAdjoint R := by
  rw [skewAdjoint.mem_iff, star_sub, star_mul, star_mul, hx.star_eq, hy.star_eq, neg_sub]

end IsSelfAdjoint

namespace skewAdjoint

/-- The product `x * y` of two commuting skew-adjoint elements is self-adjoint. -/
theorem isSelfAdjoint_mul_of_commute {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] {x y : R}
    (hx : x ∈ skewAdjoint R) (hy : y ∈ skewAdjoint R) (hxy : Commute x y) :
    IsSelfAdjoint (x * y) := by
  rw [isSelfAdjoint_iff, star_mul, mem_iff.mp hx, mem_iff.mp hy, neg_mul_neg, hxy.eq]

/-- In any associative star ring `R`, `x ^ 2` is self-adjoint whenever `x ∈ skewAdjoint R`. -/
theorem isSelfAdjoint_sq {R : Type*} [Ring R] [StarRing R] {x : R} (hx : x ∈ skewAdjoint R) :
    IsSelfAdjoint (x ^ 2) :=
  sq x ▸ isSelfAdjoint_mul_of_commute hx hx (Commute.refl x)

/-- In any commutative star ring `E`, the product of two skew-adjoint elements is self-adjoint. -/
theorem isSelfAdjoint_mul {E : Type*} [CommRing E] [StarRing E] {e₁ e₂ : E}
    (he₁ : e₁ ∈ skewAdjoint E) (he₂ : e₂ ∈ skewAdjoint E) : IsSelfAdjoint (e₁ * e₂) :=
  isSelfAdjoint_mul_of_commute he₁ he₂ (Commute.all e₁ e₂)

/-- In any commutative star ring `E`, the star of a finite product of skew-adjoint elements over
`s : Finset ι` equals `(-1) ^ s.card * ∏ i ∈ s, f i`. -/
theorem star_prod_eq {E ι : Type*} [CommRing E] [StarRing E] {s : Finset ι} {f : ι → E}
    (hf : ∀ i ∈ s, f i ∈ skewAdjoint E) :
    star (∏ i ∈ s, f i) = (-1 : E) ^ s.card * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, star_mul, mem_iff.mp (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.card_insert_of_notMem ha, pow_succ]
    ring

end skewAdjoint

namespace StarAlgebra

/-- The *involutive trace* `x ↦ x + star x` bundled as `E →+ E`. -/
def starTrace {E : Type*} [AddCommMonoid E] [StarAddMonoid E] : E →+ E :=
  AddMonoidHom.id E + starAddEquiv.toAddMonoidHom

/-- Explicit definitional formula for `StarAlgebra.starTrace`. -/
theorem starTrace_def (E : Type*) [AddCommMonoid E] [StarAddMonoid E] :
    starTrace (E := E) = AddMonoidHom.id E + starAddEquiv.toAddMonoidHom := rfl

/-- Evaluation formula for `StarAlgebra.starTrace`: `starTrace x = x + star x`. -/
@[simp, grind =]
theorem starTrace_apply {E : Type*} [AddCommMonoid E] [StarAddMonoid E] (x : E) :
    starTrace x = x + star x := rfl

/-- For every `x` in a star additive commutative monoid `E`, `starTrace x` is self-adjoint. -/
theorem isSelfAdjoint_starTrace {E : Type*} [AddCommMonoid E] [StarAddMonoid E] (x : E) :
    IsSelfAdjoint (starTrace x) := IsSelfAdjoint.add_star_self x

/-- Every skew-adjoint element `x ∈ skewAdjoint E` has involutive trace zero. -/
theorem starTrace_eq_zero_of_mem_skewAdjoint {E : Type*} [AddCommGroup E] [StarAddMonoid E]
    {x : E} (hx : x ∈ skewAdjoint E) : starTrace x = 0 := by
  rw [starTrace_apply, skewAdjoint.mem_iff.mp hx, add_neg_cancel]

/-- The *involutive norm* `x ↦ x * star x` on a commutative star monoid `E`, bundled as `E →* E`. -/
def starNorm {E : Type*} [CommMonoid E] [StarMul E] : E →* E where
  toFun x := x * star x
  map_one' := by rw [star_one, mul_one]
  map_mul' x y := by rw [star_mul, mul_comm (star y) (star x), mul_mul_mul_comm]

/-- Explicit definitional formula for the underlying function of `StarAlgebra.starNorm`. -/
theorem starNorm_def (E : Type*) [CommMonoid E] [StarMul E] :
    (starNorm (E := E) : E → E) = fun x ↦ x * star x := rfl

/-- Evaluation formula for `StarAlgebra.starNorm`: `starNorm x = x * star x`. -/
@[simp, grind =]
theorem starNorm_apply {E : Type*} [CommMonoid E] [StarMul E] (x : E) :
    starNorm x = x * star x := rfl

/-- For every `x` in a commutative star monoid `E`, `starNorm x` is self-adjoint. -/
theorem isSelfAdjoint_starNorm {E : Type*} [CommMonoid E] [StarMul E] (x : E) :
    IsSelfAdjoint (starNorm x) := IsSelfAdjoint.mul_star_self x

/-- In a commutative star ring `E`, `starNorm x = -(x ^ 2)` whenever `x ∈ skewAdjoint E`. -/
theorem starNorm_eq_neg_sq_of_mem_skewAdjoint {E : Type*} [CommRing E] [StarRing E] {x : E}
    (hx : x ∈ skewAdjoint E) : starNorm x = -(x ^ 2) := by
  rw [starNorm_apply, skewAdjoint.mem_iff.mp hx, mul_neg, sq]

/-- In a commutative star monoid `E`, `x ∈ unitary E` if and only if `starNorm x = 1`. -/
theorem mem_unitary_iff_starNorm_eq_one {E : Type*} [CommMonoid E] [StarMul E] {x : E} :
    x ∈ unitary E ↔ starNorm x = 1 := by
  rw [Unitary.mem_iff, starNorm_apply, mul_comm (star x) x, and_self]

end StarAlgebra

namespace Units

section Hilbert90

variable {E : Type*} [CommMonoid E] [StarMul E]

/-- For every unit `u : Eˣ` in a commutative star monoid `E`, `star u * u⁻¹ ∈ unitary E`. -/
theorem starRatio_mem_unitary (u : Eˣ) : star (u : E) * ↑u⁻¹ ∈ unitary E := by
  have h : (↑(star u * u⁻¹) : E) ∈ unitary E :=
    (Units.mul_inv_mem_unitary (star u) u).mpr (by simp [mul_comm])
  simpa using h

/-- The *Hilbert-90 unit ratio* `u ↦ star u * u⁻¹`, bundled as `Eˣ →* unitary E`. -/
def starRatio : Eˣ →* unitary E where
  toFun u := ⟨star (u : E) * ↑u⁻¹, starRatio_mem_unitary u⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext <| by
    simp only [Submonoid.coe_mul, val_mul, star_mul, mul_inv_rev]
    rw [mul_comm (star (v : E)) (star (u : E)), mul_comm (↑v⁻¹ : E) (↑u⁻¹ : E), mul_mul_mul_comm]

/-- Explicit subtype formula for `Units.starRatio`. -/
theorem starRatio_def (u : Eˣ) :
    starRatio u = ⟨star (u : E) * ↑u⁻¹, starRatio_mem_unitary u⟩ := rfl

/-- Coercion evaluation formula for `Units.starRatio`: `(starRatio u : E) = star u * u⁻¹`. -/
@[simp, grind =]
theorem coe_starRatio_apply (u : Eˣ) : (starRatio u : E) = star (u : E) * ↑u⁻¹ := rfl

/-- `Units.starRatio u = 1` if and only if `(u : E)` is self-adjoint. -/
@[simp]
theorem starRatio_eq_one_iff {u : Eˣ} : starRatio u = 1 ↔ IsSelfAdjoint (u : E) := by
  rw [Subtype.ext_iff, coe_starRatio_apply, OneMemClass.coe_one, isSelfAdjoint_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, u.mul_inv]⟩
  calc star (u : E) = star (u : E) * ↑u⁻¹ * u := by rw [mul_assoc, u.inv_mul, mul_one]
    _ = u := by rw [h, one_mul]

/-- For a skew-adjoint unit `u ∈ Eˣ` in a commutative star ring `E`, `(starRatio u : E) = -1`. -/
theorem coe_starRatio_eq_neg_one_of_mem_skewAdjoint {E : Type*} [CommRing E] [StarRing E]
    {u : Eˣ} (hu : (u : E) ∈ skewAdjoint E) : (starRatio u : E) = -1 := by
  rw [coe_starRatio_apply, skewAdjoint.mem_iff.mp hu, neg_mul, u.mul_inv]

end Hilbert90

end Units

namespace StarAlgebra

@[instance_reducible]
private def intProdSwapStarRing : StarRing (ℤ × ℤ) where
  star := Prod.swap
  star_involutive := Prod.swap_swap
  star_mul x y := Prod.ext (mul_comm x.2 y.2) (mul_comm x.1 y.1)
  star_add x y := by rfl

/-- On `ℤ × ℤ` equipped with coordinate swap `(a, b) ↦ (b, a)`, `(2, 2)` is nonzero self-adjoint,
`(1, -1)` is nonzero skew-adjoint, and `(1, 0)` is neither self-adjoint nor skew-adjoint. -/
theorem exists_int_prod_swap_selfAdjoint_skewAdjoint :
    ∃ (inst : StarRing (ℤ × ℤ)) (x y z : ℤ × ℤ),
      (∀ a b : ℤ, @star (ℤ × ℤ) inst.toStar (a, b) = (b, a)) ∧
        x ≠ 0 ∧ @IsSelfAdjoint (ℤ × ℤ) inst.toStar x ∧
        y ≠ 0 ∧ y ∈ @skewAdjoint (ℤ × ℤ) _ inst.toStarAddMonoid ∧
        ¬ @IsSelfAdjoint (ℤ × ℤ) inst.toStar z ∧
        z ∉ @skewAdjoint (ℤ × ℤ) _ inst.toStarAddMonoid :=
  ⟨intProdSwapStarRing, (2, 2), (1, -1), (1, 0), fun a b ↦ by rfl, by decide, rfl,
    by decide, rfl, by rw [@isSelfAdjoint_iff (ℤ × ℤ) intProdSwapStarRing.toStar]; decide,
    by rw [@skewAdjoint.mem_iff (ℤ × ℤ) _ intProdSwapStarRing.toStarAddMonoid]; decide⟩

/-- On `ℤ × ℤ` equipped with coordinate swap `(a, b) ↦ (b, a)`, the skew-adjoint unit `u = (1, -1)`
has norm `(-1, -1) ≠ 1` and ratio `(-1, -1) ≠ 1`, whereas `v = (-1, -1) ≠ 1` is unitary with
trivial Hilbert-90 ratio `1`. -/
theorem exists_int_prod_swap_starNorm_and_starRatio :
    ∃ (inst : StarRing (ℤ × ℤ)) (u v : (ℤ × ℤ)ˣ),
      (∀ a b : ℤ, @star (ℤ × ℤ) inst.toStar (a, b) = (b, a)) ∧
        (u : ℤ × ℤ) ∈ @skewAdjoint (ℤ × ℤ) _ inst.toStarAddMonoid ∧
        @starNorm (ℤ × ℤ) _ inst.toStarMul (u : ℤ × ℤ) ≠ 1 ∧
        (u : ℤ × ℤ) ∉ @unitary (ℤ × ℤ) _ inst.toStarMul ∧
        ((@Units.starRatio (ℤ × ℤ) _ inst.toStarMul u : @unitary (ℤ × ℤ) _ inst.toStarMul) :
          ℤ × ℤ) = (-1, -1) ∧
        @Units.starRatio (ℤ × ℤ) _ inst.toStarMul u ≠ 1 ∧
        v ≠ 1 ∧ (v : ℤ × ℤ) ∈ @unitary (ℤ × ℤ) _ inst.toStarMul ∧
        @Units.starRatio (ℤ × ℤ) _ inst.toStarMul v = 1 := by
  let u : (ℤ × ℤ)ˣ := ⟨(1, -1), (1, -1), by decide, by decide⟩
  let v : (ℤ × ℤ)ˣ := ⟨(-1, -1), (-1, -1), by decide, by decide⟩
  refine ⟨intProdSwapStarRing, u, v, fun a b ↦ by rfl, rfl, ?_, ?_, rfl, ?_, ?_,
    ⟨rfl, rfl⟩, ?_⟩
  · change ((1, -1) : ℤ × ℤ) * (-1, 1) ≠ (1, 1); decide
  · rw [@mem_unitary_iff_starNorm_eq_one (ℤ × ℤ) _ intProdSwapStarRing.toStarMul]
    change ((1, -1) : ℤ × ℤ) * (-1, 1) ≠ (1, 1); decide
  · rw [ne_eq, @Units.starRatio_eq_one_iff (ℤ × ℤ) _ intProdSwapStarRing.toStarMul,
      @isSelfAdjoint_iff (ℤ × ℤ) intProdSwapStarRing.toStar]
    change ((-1, 1) : ℤ × ℤ) ≠ (1, -1); decide
  · intro hv; have hval : ((-1, -1) : ℤ × ℤ) = (1, 1) := congrArg Units.val hv; revert hval; decide
  · rw [@Units.starRatio_eq_one_iff (ℤ × ℤ) _ intProdSwapStarRing.toStarMul]; rfl

end StarAlgebra

/-! ### Skew-Hermitian Sesquilinear Forms, Unitary Subgroups, and Discriminants -/

namespace LinearMap

section SkewHermitian

variable {E V : Type*} [CommRing E] [StarRing E] [AddCommMonoid V] [Module E V]

/-- A sesquilinear form `B : V →ₗ⋆[E] V →ₗ[E] E` is *skew-Hermitian* if `star (B x y) = -B y x` for
all `x, y : V`. -/
def IsSkewHermitian (B : V →ₗ⋆[E] V →ₗ[E] E) : Prop := ∀ x y : V, star (B x y) = -B y x

/-- Explicit definitional equality for `LinearMap.IsSkewHermitian`. -/
theorem isSkewHermitian_def (B : V →ₗ⋆[E] V →ₗ[E] E) :
    B.IsSkewHermitian = ∀ x y : V, star (B x y) = -B y x := rfl

/-- Characterization of `LinearMap.IsSkewHermitian` by `star (B x y) = -B y x` for all `x, y`. -/
@[simp, grind =]
theorem isSkewHermitian_iff {B : V →ₗ⋆[E] V →ₗ[E] E} :
    B.IsSkewHermitian ↔ ∀ x y : V, star (B x y) = -B y x := Iff.rfl

namespace IsSkewHermitian

/-- Pointwise skew-Hermitian symmetry `star (B x y) = -B y x`. -/
theorem eq {B : V →ₗ⋆[E] V →ₗ[E] E} (hB : B.IsSkewHermitian) (x y : V) :
    star (B x y) = -B y x := hB x y

/-- Every diagonal value `B x x` of a skew-Hermitian sesquilinear form lies in `skewAdjoint E`. -/
theorem diag_mem_skewAdjoint {B : V →ₗ⋆[E] V →ₗ[E] E} (hB : B.IsSkewHermitian) (x : V) :
    B x x ∈ skewAdjoint E := hB x x

/-- Every skew-Hermitian sesquilinear form is reflexive (`B x y = 0 → B y x = 0`). -/
theorem isRefl {B : V →ₗ⋆[E] V →ₗ[E] E} (hB : B.IsSkewHermitian) : B.IsRefl :=
  fun x y hxy ↦ neg_eq_zero.mp ((hB x y).symm.trans (by rw [hxy, star_zero]))

/-- Orthogonality symmetry `B x y = 0 ↔ B y x = 0` for a skew-Hermitian form. -/
theorem eq_iff {B : V →ₗ⋆[E] V →ₗ[E] E} (hB : B.IsSkewHermitian) {x y : V} :
    B x y = 0 ↔ B y x = 0 := hB.isRefl.eq_iff

/-- The sum of two skew-Hermitian sesquilinear forms is skew-Hermitian. -/
protected theorem add {B C : V →ₗ⋆[E] V →ₗ[E] E}
    (hB : B.IsSkewHermitian) (hC : C.IsSkewHermitian) : (B + C).IsSkewHermitian := fun x y ↦ by
  simp only [LinearMap.add_apply, star_add, hB.eq x y, hC.eq x y, neg_add]

/-- The negation of a skew-Hermitian sesquilinear form is skew-Hermitian. -/
protected theorem neg {B : V →ₗ⋆[E] V →ₗ[E] E} (hB : B.IsSkewHermitian) :
    (-B).IsSkewHermitian := fun x y ↦ by simp only [LinearMap.neg_apply, star_neg, hB.eq x y]

/-- The difference of two skew-Hermitian sesquilinear forms is skew-Hermitian. -/
protected theorem sub {B C : V →ₗ⋆[E] V →ₗ[E] E}
    (hB : B.IsSkewHermitian) (hC : C.IsSkewHermitian) : (B - C).IsSkewHermitian :=
  sub_eq_add_neg B C ▸ hB.add hC.neg

end IsSkewHermitian

/-- The zero sesquilinear form is skew-Hermitian. -/
theorem isSkewHermitian_zero : (0 : V →ₗ⋆[E] V →ₗ[E] E).IsSkewHermitian := fun x y ↦ by simp

/-- `B` is skew-Hermitian if and only if `star (B (b i) (b j)) = -B (b j) (b i)` on an `E`-basis
`b`. -/
theorem isSkewHermitian_iff_basis {ι : Type*} {B : V →ₗ⋆[E] V →ₗ[E] E} (b : Module.Basis ι E V) :
    B.IsSkewHermitian ↔ ∀ i j : ι, star (B (b i) (b j)) = -B (b j) (b i) where
  mp h i j := h (b i) (b j)
  mpr h x y := by
    obtain ⟨fx, tx, ix, -, hx⟩ := Submodule.mem_span_iff_exists_finset_subset.1
      (by simp : x ∈ Submodule.span E (Set.range b))
    obtain ⟨fy, ty, iy, -, hy⟩ := Submodule.mem_span_iff_exists_finset_subset.1
      (by simp : y ∈ Submodule.span E (Set.range b))
    rw [← hx, ← hy]
    simp only [map_sum, LinearMap.map_smulₛₗ, starRingEnd_apply, map_smul, coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, star_sum, star_mul,
      star_star, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ h₁ ↦ Finset.sum_congr rfl fun b₂ h₂ ↦ ?_
    obtain ⟨i, rfl⟩ := ix h₁
    obtain ⟨j, rfl⟩ := iy h₂
    rw [h i j]
    ring

/-- With respect to a finite `E`-basis `b`, `B` is skew-Hermitian if and only if its Gram matrix
`toMatrix₂ b b B` satisfies `Gᴴ = -G`. -/
theorem isSkewHermitian_iff_conjTranspose_toMatrix_eq_neg {n : Type*} [Fintype n] [DecidableEq n]
    {B : V →ₗ⋆[E] V →ₗ[E] E} (b : Module.Basis n E V) :
    B.IsSkewHermitian ↔ (toMatrix₂ b b B)ᴴ = -toMatrix₂ b b B := by
  rw [isSkewHermitian_iff_basis b, ← Matrix.ext_iff, forall_comm]
  simp [Matrix.conjTranspose_apply]

/-- Scaling a Hermitian (`IsSymm`) sesquilinear form `B` by `e ∈ skewAdjoint E` yields a
skew-Hermitian sesquilinear form `e • B`. -/
theorem IsSymm.isSkewHermitian_smul {B : V →ₗ⋆[E] V →ₗ[E] E} (hB : B.IsSymm) {e : E}
    (he : e ∈ skewAdjoint E) : (e • B).IsSkewHermitian := fun x y ↦ by
  have hxy : star (B x y) = B y x := hB.eq x y
  simp only [LinearMap.smul_apply, smul_eq_mul, star_mul, skewAdjoint.mem_iff.mp he, hxy]
  ring

/-- Scaling a skew-Hermitian sesquilinear form `B` by `e ∈ skewAdjoint E` yields a Hermitian
(`IsSymm`) sesquilinear form `e • B`. -/
theorem IsSkewHermitian.isSymm_smul {B : V →ₗ⋆[E] V →ₗ[E] E} (hB : B.IsSkewHermitian) {e : E}
    (he : e ∈ skewAdjoint E) : (e • B).IsSymm where
  eq x y := by
    simp only [LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, star_mul,
      skewAdjoint.mem_iff.mp he, hB.eq x y]
    ring

end SkewHermitian

section OrthSumAndUnitaryIsometry

variable {E V V₁ V₂ : Type*} [CommSemiring E] [StarRing E]
  [AddCommMonoid V] [Module E V] [AddCommMonoid V₁] [Module E V₁] [AddCommMonoid V₂] [Module E V₂]

/-- The *orthogonal direct sum* `B₁ ⊕⊥ B₂` of sesquilinear forms `B₁` on `V₁` and `B₂` on `V₂`. -/
def orthSumSesq (B₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (B₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) :
    (V₁ × V₂) →ₗ⋆[E] (V₁ × V₂) →ₗ[E] E :=
  (B₁.comp (fst E V₁ V₂)).compl₂ (fst E V₁ V₂) + (B₂.comp (snd E V₁ V₂)).compl₂ (snd E V₁ V₂)

/-- Explicit definitional formula for `LinearMap.orthSumSesq`. -/
theorem orthSumSesq_def (B₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (B₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) :
    orthSumSesq B₁ B₂ =
      (B₁.comp (fst E V₁ V₂)).compl₂ (fst E V₁ V₂) +
        (B₂.comp (snd E V₁ V₂)).compl₂ (snd E V₁ V₂) := rfl

/-- Evaluation formula for `LinearMap.orthSumSesq`:
`orthSumSesq B₁ B₂ x y = B₁ x.1 y.1 + B₂ x.2 y.2`. -/
@[simp, grind =]
theorem orthSumSesq_apply (B₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (B₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E)
    (x y : V₁ × V₂) : orthSumSesq B₁ B₂ x y = B₁ x.1 y.1 + B₂ x.2 y.2 := rfl

/-- The orthogonal direct sum of two Hermitian (`IsSymm`) sesquilinear forms is Hermitian. -/
theorem IsSymm.orthSumSesq {B₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {B₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) : (LinearMap.orthSumSesq B₁ B₂).IsSymm where
  eq x y := by simp only [orthSumSesq_apply, map_add, hB₁.eq x.1 y.1, hB₂.eq x.2 y.2]

/-- `orthSumSesq B₁ B₂` is Hermitian if and only if both `B₁` and `B₂` are Hermitian. -/
@[simp]
theorem isSymm_orthSumSesq_iff {B₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {B₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E} :
    (orthSumSesq B₁ B₂).IsSymm ↔ B₁.IsSymm ∧ B₂.IsSymm := by
  refine ⟨fun h ↦ ⟨⟨fun x y ↦ ?_⟩, ⟨fun x y ↦ ?_⟩⟩, fun ⟨h₁, h₂⟩ ↦ h₁.orthSumSesq h₂⟩
  · simpa using h.eq (x, 0) (y, 0)
  · simpa using h.eq (0, x) (0, y)

/-- The *unitary isometry subgroup* `U(V, B) ≤ (V ≃ₗ[E] V)` of `E`-linear automorphisms preserving
`B`. -/
def unitaryIsometrySubgroup (B : V →ₗ⋆[E] V →ₗ[E] E) : Subgroup (V ≃ₗ[E] V) where
  carrier := {g : V ≃ₗ[E] V | ∀ x y : V, B (g x) (g y) = B x y}
  one_mem' x y := by rfl
  mul_mem' {g₁ g₂} hg₁ hg₂ x y := (hg₁ (g₂ x) (g₂ y)).trans (hg₂ x y)
  inv_mem' {g} hg x y := by simpa using (hg (g.symm x) (g.symm y)).symm

/-- Explicit carrier description of `LinearMap.unitaryIsometrySubgroup`. -/
theorem unitaryIsometrySubgroup_def (B : V →ₗ⋆[E] V →ₗ[E] E) :
    (B.unitaryIsometrySubgroup : Set (V ≃ₗ[E] V)) =
      {g : V ≃ₗ[E] V | ∀ x y : V, B (g x) (g y) = B x y} := rfl

/-- Membership characterization for `LinearMap.unitaryIsometrySubgroup`: `g` belongs to
`B.unitaryIsometrySubgroup` if and only if `B (g x) (g y) = B x y` for all `x, y`. -/
@[simp, grind =]
theorem mem_unitaryIsometrySubgroup_iff {B : V →ₗ⋆[E] V →ₗ[E] E} {g : V ≃ₗ[E] V} :
    g ∈ B.unitaryIsometrySubgroup ↔ ∀ x y : V, B (g x) (g y) = B x y := Iff.rfl

/-- Product automorphisms `g₁.prodCongr g₂` preserve `orthSumSesq B₁ B₂` whenever `g₁` preserves
`B₁` and `g₂` preserves `B₂`. -/
theorem prodCongr_mem_unitaryIsometrySubgroup_orthSumSesq
    {B₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {B₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    {g₁ : V₁ ≃ₗ[E] V₁} {g₂ : V₂ ≃ₗ[E] V₂}
    (hg₁ : g₁ ∈ B₁.unitaryIsometrySubgroup) (hg₂ : g₂ ∈ B₂.unitaryIsometrySubgroup) :
    g₁.prodCongr g₂ ∈ (orthSumSesq B₁ B₂).unitaryIsometrySubgroup := fun x y ↦ by
  simp only [orthSumSesq_apply, LinearEquiv.prodCongr_apply, hg₁ x.1 y.1, hg₂ x.2 y.2]

end OrthSumAndUnitaryIsometry

section OrthSumSkewHermitian

variable {E V₁ V₂ : Type*} [CommRing E] [StarRing E]
  [AddCommMonoid V₁] [Module E V₁] [AddCommMonoid V₂] [Module E V₂]

/-- The orthogonal direct sum of two skew-Hermitian sesquilinear forms is skew-Hermitian. -/
theorem IsSkewHermitian.orthSumSesq {B₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {B₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    (hB₁ : B₁.IsSkewHermitian) (hB₂ : B₂.IsSkewHermitian) :
    (LinearMap.orthSumSesq B₁ B₂).IsSkewHermitian :=
  fun x y ↦ by simp only [orthSumSesq_apply, star_add, hB₁.eq x.1 y.1, hB₂.eq x.2 y.2, neg_add]

/-- `orthSumSesq B₁ B₂` is skew-Hermitian if and only if both `B₁` and `B₂` are skew-Hermitian. -/
theorem isSkewHermitian_orthSumSesq_iff {B₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E}
    {B₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E} :
    (orthSumSesq B₁ B₂).IsSkewHermitian ↔ B₁.IsSkewHermitian ∧ B₂.IsSkewHermitian := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ h₁.orthSumSesq h₂⟩
  · simpa using h (x, 0) (y, 0)
  · simpa using h (0, x) (0, y)

end OrthSumSkewHermitian

end LinearMap

/-- Triangular sign-exponent identity:
`((a + b) * (a + b - 1)) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b`. -/
theorem Nat.add_mul_pred_div_two (a b : ℕ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  have step (n : ℕ) : (n + 1) * n = n * (n - 1) + 2 * n := by
    cases n with
    | zero => rfl
    | succ n => simp only [Nat.add_sub_cancel]; ring
  induction b with
  | zero => simp
  | succ b ih =>
    have h₁ : (a + (b + 1)) * (a + (b + 1) - 1) = (a + b) * (a + b - 1) + 2 * (a + b) := by
      simpa [Nat.add_assoc] using step (a + b)
    have h₂ : (b + 1) * (b + 1 - 1) = b * (b - 1) + 2 * b := by simpa using step b
    have h₃ : a * (b + 1) = a * b + a := by ring
    omega

namespace Matrix

section SkewHermDisc

variable {E m n : Type*} [CommRing E] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- For any skew-Hermitian square matrix `M` (`Mᴴ = -M`),
`star M.det = (-1) ^ Fintype.card n * M.det`. -/
theorem star_det_of_conjTranspose_eq_neg [StarRing E] {M : Matrix n n E} (hM : Mᴴ = -M) :
    star M.det = (-1 : E) ^ Fintype.card n * M.det := by rw [← det_conjTranspose, hM, det_neg]

/-- The *signed skew-Hermitian discriminant* `(-1) ^ (|n| * (|n| - 1) / 2) * M.det` of `M`. -/
def skewHermDisc (M : Matrix n n E) : E :=
  (-1 : E) ^ (Fintype.card n * (Fintype.card n - 1) / 2) * M.det

/-- Explicit definitional formula for `Matrix.skewHermDisc`. -/
theorem skewHermDisc_def (M : Matrix n n E) :
    M.skewHermDisc = (-1 : E) ^ (Fintype.card n * (Fintype.card n - 1) / 2) * M.det := rfl

/-- The signed skew-Hermitian discriminant of the identity matrix `1 : Matrix n n E` is
`(-1) ^ (Fintype.card n * (Fintype.card n - 1) / 2)`. -/
@[simp, grind =]
theorem skewHermDisc_one :
    (1 : Matrix n n E).skewHermDisc = (-1 : E) ^ (Fintype.card n * (Fintype.card n - 1) / 2) := by
  rw [skewHermDisc_def, det_one, mul_one]

/-- For any skew-Hermitian square matrix `M` (`Mᴴ = -M`),
`star M.skewHermDisc = (-1) ^ Fintype.card n * M.skewHermDisc`. -/
theorem star_skewHermDisc_of_conjTranspose_eq_neg [StarRing E] {M : Matrix n n E} (hM : Mᴴ = -M) :
    star M.skewHermDisc = (-1 : E) ^ Fintype.card n * M.skewHermDisc := by
  rw [skewHermDisc_def, star_mul, star_pow, star_neg, star_one,
    star_det_of_conjTranspose_eq_neg hM]
  ring

/-- In even dimension, `M.skewHermDisc` is self-adjoint whenever `Mᴴ = -M`. -/
theorem isSelfAdjoint_skewHermDisc_of_conjTranspose_eq_neg_of_even [StarRing E] {M : Matrix n n E}
    (hM : Mᴴ = -M) (heven : Even (Fintype.card n)) : IsSelfAdjoint M.skewHermDisc := by
  rw [isSelfAdjoint_iff, star_skewHermDisc_of_conjTranspose_eq_neg hM, heven.neg_one_pow, one_mul]

/-- In odd dimension, `M.skewHermDisc` lies in `skewAdjoint E` whenever `Mᴴ = -M`. -/
theorem skewHermDisc_mem_skewAdjoint_of_conjTranspose_eq_neg_of_odd [StarRing E] {M : Matrix n n E}
    (hM : Mᴴ = -M) (hodd : Odd (Fintype.card n)) : M.skewHermDisc ∈ skewAdjoint E := by
  rw [skewAdjoint.mem_iff, star_skewHermDisc_of_conjTranspose_eq_neg hM, hodd.neg_one_pow,
    neg_one_mul]

/-- Block-diagonal multiplicativity: `(fromBlocks M₁ 0 0 M₂).skewHermDisc` equals
`(-1) ^ (|m| * |n|) * M₁.skewHermDisc * M₂.skewHermDisc`. -/
@[simp, grind =]
theorem skewHermDisc_fromBlocks_zero (M₁ : Matrix m m E) (M₂ : Matrix n n E) :
    (fromBlocks M₁ 0 0 M₂).skewHermDisc =
      (-1 : E) ^ (Fintype.card m * Fintype.card n) * M₁.skewHermDisc * M₂.skewHermDisc := by
  rw [skewHermDisc_def, skewHermDisc_def, skewHermDisc_def, det_fromBlocks_zero₂₁,
    Fintype.card_sum, Nat.add_mul_pred_div_two, pow_add, pow_add]
  ring

end SkewHermDisc

end Matrix

/-! ### Subspace Radicals, Three-Step Radical Filtration, and Hyperbolic Planes -/

namespace Submodule

section RadicalAndFiltration

variable {E R V M : Type*} [CommSemiring E] [CommSemiring R]
  [AddCommMonoid V] [Module E V] [AddCommMonoid M] [Module R M] {I₁ I₂ : E →+* R}

/-- The *orthogonal radical* `X ⊓ X.orthogonalBilin B` of a submodule `X : Submodule E V`. -/
def orthogonalRadical (B : V →ₛₗ[I₁] V →ₛₗ[I₂] M) (X : Submodule E V) : Submodule E V :=
  X ⊓ X.orthogonalBilin B

/-- Explicit definitional formula for `Submodule.orthogonalRadical`. -/
theorem orthogonalRadical_def (B : V →ₛₗ[I₁] V →ₛₗ[I₂] M) (X : Submodule E V) :
    X.orthogonalRadical B = X ⊓ X.orthogonalBilin B := rfl

/-- Membership characterization for `Submodule.orthogonalRadical`: `v` lies in
`X.orthogonalRadical B` if and only if `v ∈ X` and `B x v = 0` for all `x ∈ X`. -/
@[simp, grind =]
theorem mem_orthogonalRadical_iff {B : V →ₛₗ[I₁] V →ₛₗ[I₂] M} {X : Submodule E V} {v : V} :
    v ∈ X.orthogonalRadical B ↔ v ∈ X ∧ ∀ x ∈ X, B x v = 0 := Iff.rfl

/-- The orthogonal radical of `⊥` is `⊥`. -/
@[simp]
theorem orthogonalRadical_bot (B : V →ₛₗ[I₁] V →ₛₗ[I₂] M) :
    (⊥ : Submodule E V).orthogonalRadical B = ⊥ := bot_inf_eq _

/-- `X.orthogonalRadical B` is contained in `X`. -/
theorem orthogonalRadical_le_left (B : V →ₛₗ[I₁] V →ₛₗ[I₂] M) (X : Submodule E V) :
    X.orthogonalRadical B ≤ X := inf_le_left

/-- `X.orthogonalRadical B` is contained in `X.orthogonalBilin B`. -/
theorem orthogonalRadical_le_orthogonalBilin (B : V →ₛₗ[I₁] V →ₛₗ[I₂] M) (X : Submodule E V) :
    X.orthogonalRadical B ≤ X.orthogonalBilin B := inf_le_right

/-- A submodule `X ≤ V` is *isotropic* with respect to `B` if `X ≤ X.orthogonalBilin B`. -/
def IsIsotropic (B : V →ₛₗ[I₁] V →ₛₗ[I₂] M) (X : Submodule E V) : Prop := X ≤ X.orthogonalBilin B

/-- Explicit definitional equality for `Submodule.IsIsotropic`. -/
theorem isIsotropic_def (B : V →ₛₗ[I₁] V →ₛₗ[I₂] M) (X : Submodule E V) :
    X.IsIsotropic B = (X ≤ X.orthogonalBilin B) := rfl

/-- Characterization of `Submodule.IsIsotropic` by `X ≤ X.orthogonalBilin B`. -/
@[simp, grind =]
theorem isIsotropic_iff {B : V →ₛₗ[I₁] V →ₛₗ[I₂] M} {X : Submodule E V} :
    X.IsIsotropic B ↔ X ≤ X.orthogonalBilin B := Iff.rfl

/-- `X` is isotropic with respect to `B` if and only if `X.orthogonalRadical B = X`. -/
theorem isIsotropic_iff_orthogonalRadical_eq_self {B : V →ₛₗ[I₁] V →ₛₗ[I₂] M}
    {X : Submodule E V} : X.IsIsotropic B ↔ X.orthogonalRadical B = X := inf_eq_left.symm

/-- `⊥` is isotropic with respect to every sesquilinear pairing `B`. -/
theorem isIsotropic_bot (B : V →ₛₗ[I₁] V →ₛₗ[I₂] M) :
    (⊥ : Submodule E V).IsIsotropic B := bot_le

/-- A submodule `X ≤ V` is *nondegenerate* with respect to `B` if `X.orthogonalRadical B = ⊥`. -/
def IsNondegenerate (B : V →ₛₗ[I₁] V →ₛₗ[I₂] M) (X : Submodule E V) : Prop :=
  X.orthogonalRadical B = ⊥

/-- Explicit definitional equality for `Submodule.IsNondegenerate`. -/
theorem isNondegenerate_def (B : V →ₛₗ[I₁] V →ₛₗ[I₂] M) (X : Submodule E V) :
    X.IsNondegenerate B = (X.orthogonalRadical B = ⊥) := rfl

/-- Characterization of `Submodule.IsNondegenerate` by `X.orthogonalRadical B = ⊥`. -/
@[simp, grind =]
theorem isNondegenerate_iff {B : V →ₛₗ[I₁] V →ₛₗ[I₂] M} {X : Submodule E V} :
    X.IsNondegenerate B ↔ X.orthogonalRadical B = ⊥ := Iff.rfl

/-- `⊥` is nondegenerate with respect to every sesquilinear pairing `B`. -/
theorem isNondegenerate_bot (B : V →ₛₗ[I₁] V →ₛₗ[I₂] M) :
    (⊥ : Submodule E V).IsNondegenerate B := orthogonalRadical_bot B

/-- First inclusion `X.orthogonalRadical B ≤ X ⊔ X.orthogonalBilin B` of the three-step radical
filtration. -/
theorem orthogonalRadical_le_sup_orthogonalBilin (B : V →ₛₗ[I₁] V →ₛₗ[I₂] M) (X : Submodule E V) :
    X.orthogonalRadical B ≤ X ⊔ X.orthogonalBilin B := inf_le_left.trans le_sup_left

/-- Second inclusion `X ⊔ X.orthogonalBilin B ≤ (X.orthogonalRadical B).orthogonalBilin B` of the
three-step radical filtration for any reflexive pairing `B`. -/
theorem sup_orthogonalBilin_le_orthogonalBilin_orthogonalRadical
    {B : V →ₛₗ[I₁] V →ₛₗ[I₂] M} (hB : B.IsRefl) (X : Submodule E V) :
    X ⊔ X.orthogonalBilin B ≤ (X.orthogonalRadical B).orthogonalBilin B :=
  sup_le ((le_orthogonalBilin_orthogonalBilin hB).trans (orthogonalBilin_le inf_le_right))
    (orthogonalBilin_le inf_le_left)

end RadicalAndFiltration

section UnitaryEquivariance

variable {E V : Type*} [CommSemiring E] [StarRing E] [AddCommMonoid V] [Module E V]
  {B : V →ₗ⋆[E] V →ₗ[E] E} {g : V ≃ₗ[E] V}

/-- Every `g ∈ B.unitaryIsometrySubgroup` commutes with `Submodule.orthogonalBilin B`. -/
theorem map_orthogonalBilin_eq (hg : g ∈ B.unitaryIsometrySubgroup) (X : Submodule E V) :
    (X.orthogonalBilin B).map g.toLinearMap = (X.map g.toLinearMap).orthogonalBilin B := by
  ext w
  simp only [mem_map, mem_orthogonalBilin, LinearEquiv.coe_toLinearMap]
  refine ⟨fun ⟨v, hv, hw⟩ y ⟨x, hx, hy⟩ ↦ hw ▸ hy ▸ (hg x v).trans (hv x hx), fun hw ↦ ?_⟩
  refine ⟨g.symm w, fun x hx ↦ ?_, g.apply_symm_apply w⟩
  have h₁ := hw (g x) ⟨x, hx, rfl⟩
  have h₂ := hg x (g.symm w)
  rw [g.apply_symm_apply] at h₂
  exact h₂.symm.trans h₁

/-- Every `g ∈ B.unitaryIsometrySubgroup` commutes with `Submodule.orthogonalRadical B`. -/
theorem map_orthogonalRadical_eq (hg : g ∈ B.unitaryIsometrySubgroup) (X : Submodule E V) :
    (X.orthogonalRadical B).map g.toLinearMap = (X.map g.toLinearMap).orthogonalRadical B := by
  rw [orthogonalRadical_def, orthogonalRadical_def, map_inf g.toLinearMap g.injective,
    map_orthogonalBilin_eq hg X]

/-- Every `g ∈ B.unitaryIsometrySubgroup` commutes with forming `X ⊔ X.orthogonalBilin B`. -/
theorem map_sup_orthogonalBilin_eq (hg : g ∈ B.unitaryIsometrySubgroup) (X : Submodule E V) :
    (X ⊔ X.orthogonalBilin B).map g.toLinearMap =
      X.map g.toLinearMap ⊔ (X.map g.toLinearMap).orthogonalBilin B := by
  rw [map_sup, map_orthogonalBilin_eq hg X]

/-- If `g ∈ B.unitaryIsometrySubgroup` stabilizes `X`, it stabilizes `X.orthogonalBilin B`. -/
theorem map_orthogonalBilin_eq_self (hg : g ∈ B.unitaryIsometrySubgroup) {X : Submodule E V}
    (hX : X.map g.toLinearMap = X) :
    (X.orthogonalBilin B).map g.toLinearMap = X.orthogonalBilin B := by
  rw [map_orthogonalBilin_eq hg X, hX]

/-- If `g ∈ B.unitaryIsometrySubgroup` stabilizes `X`, it stabilizes `X.orthogonalRadical B`. -/
theorem map_orthogonalRadical_eq_self (hg : g ∈ B.unitaryIsometrySubgroup) {X : Submodule E V}
    (hX : X.map g.toLinearMap = X) :
    (X.orthogonalRadical B).map g.toLinearMap = X.orthogonalRadical B := by
  rw [map_orthogonalRadical_eq hg X, hX]

/-- If `g ∈ B.unitaryIsometrySubgroup` stabilizes `X`, it stabilizes `X ⊔ X.orthogonalBilin B`. -/
theorem map_sup_orthogonalBilin_eq_self (hg : g ∈ B.unitaryIsometrySubgroup) {X : Submodule E V}
    (hX : X.map g.toLinearMap = X) :
    (X ⊔ X.orthogonalBilin B).map g.toLinearMap = X ⊔ X.orthogonalBilin B := by
  rw [map_sup_orthogonalBilin_eq hg X, hX]

/-- If `g ∈ B.unitaryIsometrySubgroup` stabilizes `X`, it stabilizes
`(X.orthogonalRadical B).orthogonalBilin B`. -/
theorem map_orthogonalBilin_orthogonalRadical_eq_self (hg : g ∈ B.unitaryIsometrySubgroup)
    {X : Submodule E V} (hX : X.map g.toLinearMap = X) :
    ((X.orthogonalRadical B).orthogonalBilin B).map g.toLinearMap =
      (X.orthogonalRadical B).orthogonalBilin B :=
  map_orthogonalBilin_eq_self hg (map_orthogonalRadical_eq_self hg hX)

/-- Unitary isometries preserve isotropy of submodules. -/
theorem isIsotropic_map_iff (hg : g ∈ B.unitaryIsometrySubgroup) (X : Submodule E V) :
    (X.map g.toLinearMap).IsIsotropic B ↔ X.IsIsotropic B := by
  rw [isIsotropic_iff_orthogonalRadical_eq_self, isIsotropic_iff_orthogonalRadical_eq_self,
    ← map_orthogonalRadical_eq hg X]
  exact ⟨fun h ↦ map_injective_of_injective g.injective h, congrArg _⟩

/-- Unitary isometries preserve nondegeneracy of submodules. -/
theorem isNondegenerate_map_iff (hg : g ∈ B.unitaryIsometrySubgroup) (X : Submodule E V) :
    (X.map g.toLinearMap).IsNondegenerate B ↔ X.IsNondegenerate B := by
  rw [isNondegenerate_iff, isNondegenerate_iff, ← map_orthogonalRadical_eq hg X]
  exact ⟨fun h ↦ map_injective_of_injective g.injective (h.trans (map_bot g.toLinearMap).symm),
    fun h ↦ by rw [h, map_bot]⟩

end UnitaryEquivariance

end Submodule

namespace LinearMap

section SkewHyperbolicPlane

/-- The *standard skew-Hermitian hyperbolic plane form* on `E × E`, given by
`((x₁, y₁), (x₂, y₂)) ↦ star x₁ * y₂ - star y₁ * x₂`. -/
def skewHyperbolicForm (E : Type*) [CommRing E] [StarRing E] :
    (E × E) →ₗ⋆[E] (E × E) →ₗ[E] E :=
  mk₂'ₛₗ (starRingEnd E) (RingHom.id E)
    (fun u v ↦ star u.1 * v.2 - star u.2 * v.1)
    (fun u₁ u₂ v ↦ by simp only [Prod.fst_add, Prod.snd_add, star_add]; ring)
    (fun c u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul, starRingEnd_apply]; ring)
    (fun u v₁ v₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)

/-- Explicit pointwise formula for `LinearMap.skewHyperbolicForm`. -/
theorem skewHyperbolicForm_def (E : Type*) [CommRing E] [StarRing E] (u v : E × E) :
    skewHyperbolicForm E u v = star u.1 * v.2 - star u.2 * v.1 := rfl

/-- Evaluation formula for `LinearMap.skewHyperbolicForm`:
`skewHyperbolicForm E u v = star u.1 * v.2 - star u.2 * v.1`. -/
@[simp, grind =]
theorem skewHyperbolicForm_apply {E : Type*} [CommRing E] [StarRing E] (u v : E × E) :
    skewHyperbolicForm E u v = star u.1 * v.2 - star u.2 * v.1 := rfl

/-- For every commutative star ring `E`, `LinearMap.skewHyperbolicForm E` is skew-Hermitian. -/
theorem isSkewHermitian_skewHyperbolicForm (E : Type*) [CommRing E] [StarRing E] :
    (skewHyperbolicForm E).IsSkewHermitian := fun u v ↦ by
  simp only [skewHyperbolicForm_apply, star_sub, star_mul, star_star]; ring

/-- The first coordinate axis `range (inl E E E)` is isotropic for `skewHyperbolicForm E`. -/
theorem isIsotropic_range_inl_skewHyperbolicForm (E : Type*) [CommRing E] [StarRing E] :
    (range (inl E E E)).IsIsotropic (skewHyperbolicForm E) := by
  rintro u ⟨a, rfl⟩ v ⟨b, rfl⟩; simp

/-- The second coordinate axis `range (inr E E E)` is isotropic for `skewHyperbolicForm E`. -/
theorem isIsotropic_range_inr_skewHyperbolicForm (E : Type*) [CommRing E] [StarRing E] :
    (range (inr E E E)).IsIsotropic (skewHyperbolicForm E) := by
  rintro u ⟨a, rfl⟩ v ⟨b, rfl⟩; simp

/-- On `E × E`, `range (inl E E E)` and `range (inr E E E)` are complementary isotropic submodules
for `skewHyperbolicForm E`. -/
theorem isCompl_and_isIsotropic_axes_skewHyperbolicForm (E : Type*) [CommRing E] [StarRing E] :
    IsCompl (range (inl E E E)) (range (inr E E E)) ∧
      (range (inl E E E)).IsIsotropic (skewHyperbolicForm E) ∧
      (range (inr E E E)).IsIsotropic (skewHyperbolicForm E) :=
  ⟨isCompl_range_inl_inr, isIsotropic_range_inl_skewHyperbolicForm E,
    isIsotropic_range_inr_skewHyperbolicForm E⟩

/-- The orthogonal complement of `⊤` under `LinearMap.skewHyperbolicForm E` is `⊥`. -/
@[simp]
theorem orthogonalBilin_top_skewHyperbolicForm (E : Type*) [CommRing E] [StarRing E] :
    (⊤ : Submodule E (E × E)).orthogonalBilin (skewHyperbolicForm E) = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨x, y⟩ hxy
  have hy : skewHyperbolicForm E (1, 0) (x, y) = 0 := hxy (1, 0) Submodule.mem_top
  have hx : skewHyperbolicForm E (0, 1) (x, y) = 0 := hxy (0, 1) Submodule.mem_top
  simp only [skewHyperbolicForm_apply, star_one, star_zero, one_mul, zero_mul, sub_zero, zero_sub,
    neg_eq_zero] at hx hy
  exact (Submodule.mem_bot E).mpr (Prod.ext hx hy)

/-- The full module `⊤ ≤ E × E` is nondegenerate for `LinearMap.skewHyperbolicForm E`. -/
theorem isNondegenerate_top_skewHyperbolicForm (E : Type*) [CommRing E] [StarRing E] :
    (⊤ : Submodule E (E × E)).IsNondegenerate (skewHyperbolicForm E) := by
  rw [Submodule.isNondegenerate_iff, Submodule.orthogonalRadical_def,
    orthogonalBilin_top_skewHyperbolicForm, inf_bot_eq]

/-- The *symplectic swap* linear automorphism `(x, y) ↦ (-y, x)` on `E × E`. -/
def skewHyperbolicSwap (E : Type*) [CommRing E] : (E × E) ≃ₗ[E] (E × E) :=
  (LinearEquiv.prodComm E E E).trans ((LinearEquiv.neg E).prodCongr (LinearEquiv.refl E E))

/-- Explicit definitional formula for `LinearMap.skewHyperbolicSwap`. -/
theorem skewHyperbolicSwap_def (E : Type*) [CommRing E] :
    skewHyperbolicSwap E =
      (LinearEquiv.prodComm E E E).trans ((LinearEquiv.neg E).prodCongr (LinearEquiv.refl E E)) :=
  rfl

/-- Evaluation formula for `LinearMap.skewHyperbolicSwap`: `skewHyperbolicSwap E (x, y) = (-y, x)`.
-/
@[simp, grind =]
theorem skewHyperbolicSwap_apply {E : Type*} [CommRing E] (u : E × E) :
    skewHyperbolicSwap E u = (-u.2, u.1) := rfl

/-- Evaluation formula for the inverse of `LinearMap.skewHyperbolicSwap`:
`(skewHyperbolicSwap E).symm (x, y) = (y, -x)`. -/
@[simp, grind =]
theorem skewHyperbolicSwap_symm_apply {E : Type*} [CommRing E] (u : E × E) :
    (skewHyperbolicSwap E).symm u = (u.2, -u.1) := rfl

/-- `skewHyperbolicSwap E` belongs to `(skewHyperbolicForm E).unitaryIsometrySubgroup`. -/
theorem skewHyperbolicSwap_mem_unitaryIsometrySubgroup (E : Type*) [CommRing E] [StarRing E] :
    skewHyperbolicSwap E ∈ (skewHyperbolicForm E).unitaryIsometrySubgroup := fun u v ↦ by
  simp only [skewHyperbolicSwap_apply, skewHyperbolicForm_apply, star_neg]; ring

end SkewHyperbolicPlane

section NontrivialWitnesses

/-- Over any nontrivial commutative star ring `E`, `skewHyperbolicForm E` is a nonzero
skew-Hermitian sesquilinear form on `E × E`. -/
theorem exists_isSkewHermitian_ne_zero (E : Type*) [CommRing E] [StarRing E] [Nontrivial E] :
    ∃ B : (E × E) →ₗ⋆[E] (E × E) →ₗ[E] E, B ≠ 0 ∧ B.IsSkewHermitian := by
  refine ⟨skewHyperbolicForm E, fun h ↦ ?_, isSkewHermitian_skewHyperbolicForm E⟩
  have h01 : skewHyperbolicForm E (1, 0) (0, 1) = 0 := by rw [h]; rfl
  simp at h01

/-- On `ℤ`, standard multiplication `LinearMap.mul ℤ ℤ` is not skew-Hermitian. -/
theorem exists_not_isSkewHermitian : ∃ B : ℤ →ₗ⋆[ℤ] ℤ →ₗ[ℤ] ℤ, ¬ B.IsSkewHermitian := by
  refine ⟨LinearMap.mul ℤ ℤ, fun h ↦ ?_⟩
  have h11 : (1 : ℤ) * 1 = -((1 : ℤ) * 1) := h 1 1
  omega

/-- Over any nontrivial commutative star ring `E`, `skewHyperbolicSwap E` is a non-identity unitary
isometry of `skewHyperbolicForm E`. -/
theorem exists_mem_unitaryIsometrySubgroup_ne_one (E : Type*) [CommRing E] [StarRing E]
    [Nontrivial E] :
    ∃ g : (E × E) ≃ₗ[E] (E × E),
      g ≠ 1 ∧ g ∈ (skewHyperbolicForm E).unitaryIsometrySubgroup := by
  refine ⟨skewHyperbolicSwap E, fun h ↦ ?_, skewHyperbolicSwap_mem_unitaryIsometrySubgroup E⟩
  have h10 : (skewHyperbolicSwap E (1, 0)).2 = ((1 : (E × E) ≃ₗ[E] (E × E)) (1, 0)).2 :=
    congrArg Prod.snd (DFunLike.congr_fun h (1, 0))
  exact one_ne_zero h10

/-- On `ℤ × ℤ`, `(x, y) ↦ (-x, y)` does not belong to
`(skewHyperbolicForm ℤ).unitaryIsometrySubgroup`. -/
theorem exists_notMem_unitaryIsometrySubgroup :
    ∃ g : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ), g ∉ (skewHyperbolicForm ℤ).unitaryIsometrySubgroup := by
  refine ⟨(LinearEquiv.neg ℤ).prodCongr (LinearEquiv.refl ℤ ℤ), fun hg ↦ ?_⟩
  have h01 := hg (1, 0) (0, 1)
  simp at h01

end NontrivialWitnesses

end LinearMap

namespace Submodule

section NontrivialSubmoduleWitnesses

private lemma range_inl_ne_bot (E : Type*) [CommRing E] [Nontrivial E] :
    LinearMap.range (LinearMap.inl E E E) ≠ ⊥ := by
  intro hbot
  have hmem : ((1 : E), (0 : E)) ∈ LinearMap.range (LinearMap.inl E E E) := ⟨1, rfl⟩
  rw [hbot, mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)

variable (E : Type*) [CommRing E] [StarRing E] [Nontrivial E]

/-- Over any nontrivial commutative star ring `E`, `range (inl E E E)` is a nonzero isotropic
submodule for `skewHyperbolicForm E`. -/
theorem exists_isIsotropic_ne_bot :
    ∃ X : Submodule E (E × E), X ≠ ⊥ ∧ X.IsIsotropic (LinearMap.skewHyperbolicForm E) :=
  ⟨LinearMap.range (LinearMap.inl E E E), range_inl_ne_bot E,
    LinearMap.isIsotropic_range_inl_skewHyperbolicForm E⟩

/-- Over any nontrivial commutative star ring `E`, `⊤ ≤ E × E` is not isotropic for
`skewHyperbolicForm E`. -/
theorem exists_not_isIsotropic :
    ∃ X : Submodule E (E × E), ¬ X.IsIsotropic (LinearMap.skewHyperbolicForm E) := by
  refine ⟨⊤, fun h ↦ ?_⟩
  have h01 : LinearMap.skewHyperbolicForm E (1, 0) (0, 1) = 0 :=
    h (mem_top : ((0 : E), (1 : E)) ∈ ⊤) (1, 0) mem_top
  simp at h01

/-- Over any nontrivial commutative star ring `E`, `⊤ ≤ E × E` is a nonzero nondegenerate submodule
for `skewHyperbolicForm E`. -/
theorem exists_isNondegenerate_ne_bot :
    ∃ X : Submodule E (E × E), X ≠ ⊥ ∧ X.IsNondegenerate (LinearMap.skewHyperbolicForm E) :=
  ⟨⊤, top_ne_bot, LinearMap.isNondegenerate_top_skewHyperbolicForm E⟩

/-- Over any nontrivial commutative star ring `E`, `range (inl E E E)` is a nonzero submodule that
is not nondegenerate for `skewHyperbolicForm E`. -/
theorem exists_not_isNondegenerate_ne_bot :
    ∃ X : Submodule E (E × E), X ≠ ⊥ ∧ ¬ X.IsNondegenerate (LinearMap.skewHyperbolicForm E) := by
  refine ⟨LinearMap.range (LinearMap.inl E E E), range_inl_ne_bot E, fun h ↦ range_inl_ne_bot E ?_⟩
  have hiso := isIsotropic_iff_orthogonalRadical_eq_self.mp
    (LinearMap.isIsotropic_range_inl_skewHyperbolicForm E)
  exact hiso.symm.trans h

end NontrivialSubmoduleWitnesses

end Submodule

end
